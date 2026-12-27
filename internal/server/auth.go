// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"errors"
	"fmt"
	"net"
	"net/http"
	"net/url"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

const (
	AuthModeNone   = "none"
	AuthModePublic = "public"
	AuthModeProxy  = "proxy"

	OwnerSystem = "system"
	OwnerLocal  = "local"

	VisibilityPrivate = "private"
	VisibilityMembers = "members"
	VisibilityPublic  = "public"
	// VisibilityUnlisted is retained as a legacy alias that migrates transparently to VisibilityMembers.
	VisibilityUnlisted = "unlisted"

	defaultProxyUserHeader = "X-Forwarded-User"
	defaultTrustedCIDRs    = "127.0.0.0/8,::1/128"
)

var (
	// ErrAuthRequired indicates the caller must authenticate (`HTTP 401`).
	ErrAuthRequired = errors.New("authentication required")
	// ErrUntrustedProxy indicates a proxy auth header arrived from an untrusted peer (`HTTP 403`).
	ErrUntrustedProxy = errors.New("proxy authentication header from untrusted peer rejected")
	// ErrHTTPSRequired indicates non-loopback authenticated access attempted over plain HTTP (`HTTP 403`).
	ErrHTTPSRequired = errors.New("HTTPS is required for non-loopback authenticated requests")
	// ErrInvalidPrincipal indicates a malformed or reserved user identifier (`HTTP 403`).
	ErrInvalidPrincipal = errors.New("invalid authenticated user identifier")
)

// Principal represents the resolved caller identity and coarse capabilities for a single HTTP request.
type Principal struct {
	UserID        string `json:"userId,omitempty"`
	DisplayLabel  string `json:"displayLabel,omitempty"`
	Authenticated bool   `json:"authenticated"`
	CanPersist    bool   `json:"canPersist"`
	CanExecute    bool   `json:"canExecute"`
}

// Authenticator resolves request principals and scheduling actors across server auth modes
// while keeping Store and HTTP route handlers decoupled from specific identity mechanisms.
type Authenticator interface {
	ActorResolver
	Mode() string
	ResolvePrincipal(r *http.Request) (Principal, error)
}

// AuthEndpointProvider optionally exposes validated sign-in and sign-out navigation URLs for `AUTH_MODE=proxy`.
type AuthEndpointProvider interface {
	LoginURL() string
	LogoutURL() string
}

// AuthConfig configures server authentication, proxy trust boundaries, and unrestricted worker policy.
type AuthConfig struct {
	Mode                     string
	AllowInsecureNone        bool
	AllowInsecureHTTP        bool
	AllowPublicPlayground    bool
	AllowUnrestrictedWorkers bool
	TrustedProxyCIDRs        string
	ProxyUserHeader          string
	ProxyDisplayHeader       string
	LoginURL                 string
	LogoutURL                string
}

// NormalizeAuthMode normalizes and validates an `AUTH_MODE` value.
func NormalizeAuthMode(raw string) (string, error) {
	switch strings.ToLower(strings.TrimSpace(raw)) {
	case "", AuthModeNone:
		return AuthModeNone, nil
	case AuthModePublic:
		return AuthModePublic, nil
	case AuthModeProxy:
		return AuthModeProxy, nil
	default:
		return "", fmt.Errorf("unsupported auth mode %q (expected %q, %q, or %q)", raw, AuthModeNone, AuthModePublic, AuthModeProxy)
	}
}

func NormalizeVisibility(raw string) (string, error) {
	switch strings.ToLower(strings.TrimSpace(raw)) {
	case "", VisibilityPrivate:
		return VisibilityPrivate, nil
	case VisibilityMembers, VisibilityUnlisted:
		return VisibilityMembers, nil
	case VisibilityPublic:
		return VisibilityPublic, nil
	default:
		return "", fmt.Errorf("unsupported visibility %q (expected %q, %q, or %q)", raw, VisibilityPrivate, VisibilityMembers, VisibilityPublic)
	}
}

// ValidateAuthNavigationURL validates an optional proxy sign-in or sign-out URL, permitting only
// same-origin relative paths (`/oauth2/sign_in`) or explicit `https://` URLs (plus `http://` on loopback
// or when `allowInsecureHTTP` is enabled) while blocking protocol-relative `//`, backslashes, and script schemes.
func ValidateAuthNavigationURL(raw string, allowInsecureHTTP bool) (string, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return "", nil
	}
	for _, r := range trimmed {
		if r <= 0x20 || r == 0x7f || r == '\\' {
			return "", fmt.Errorf("invalid auth navigation URL %q: control characters and backslashes are disallowed", raw)
		}
	}
	if strings.HasPrefix(trimmed, "/") {
		if strings.HasPrefix(trimmed, "//") {
			return "", fmt.Errorf("invalid auth navigation URL %q: protocol-relative '//' URLs are disallowed", raw)
		}
		u, err := url.ParseRequestURI(trimmed)
		if err != nil || u.Scheme != "" || u.Host != "" {
			return "", fmt.Errorf("invalid relative auth navigation URL %q", raw)
		}
		return trimmed, nil
	}
	u, err := url.Parse(trimmed)
	if err != nil || u.Hostname() == "" || u.User != nil {
		return "", fmt.Errorf("invalid auth navigation URL %q: expected '/path' or 'https://host/path'", raw)
	}
	scheme := strings.ToLower(u.Scheme)
	switch scheme {
	case "https":
		return u.String(), nil
	case "http":
		if allowInsecureHTTP || isLoopbackHost(u.Hostname()) {
			return u.String(), nil
		}
		return "", fmt.Errorf("invalid auth navigation URL %q: plain http:// is only allowed on loopback", raw)
	default:
		return "", fmt.Errorf("invalid auth navigation URL %q: unsupported scheme %q", raw, u.Scheme)
	}
}

// ValidateUIExtensionURL validates an optional UI extension ES module path, enforcing a strict
// same-origin relative path (`^/(?!/)`, e.g. `/ext/integration.js`) with no scheme, host,
// protocol-relative `//`, backslashes, control characters, or `..` traversal segments so `script-src 'self'` holds.
func ValidateUIExtensionURL(raw string) (string, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return "", nil
	}
	for _, r := range trimmed {
		if r <= 0x20 || r == 0x7f || r == '\\' {
			return "", fmt.Errorf("invalid UI extension URL %q: control characters and backslashes are disallowed", raw)
		}
	}
	if !strings.HasPrefix(trimmed, "/") || strings.HasPrefix(trimmed, "//") {
		return "", fmt.Errorf("invalid UI extension URL %q: must be a same-origin relative path starting with a single '/'", raw)
	}
	u, err := url.ParseRequestURI(trimmed)
	if err != nil || u.Scheme != "" || u.Host != "" || u.Opaque != "" || strings.ContainsRune(u.Path, '\\') {
		return "", fmt.Errorf("invalid UI extension URL %q: external origins and schemes are disallowed", raw)
	}
	for _, seg := range strings.Split(u.Path, "/") {
		if seg == ".." {
			return "", fmt.Errorf("invalid UI extension URL %q: '..' path traversal segments are disallowed", raw)
		}
	}
	return trimmed, nil
}

func parseCIDRList(rawCSV string) ([]*net.IPNet, error) {
	trimmed := strings.TrimSpace(rawCSV)
	if trimmed == "" {
		trimmed = defaultTrustedCIDRs
	}
	var nets []*net.IPNet
	for _, part := range strings.Split(trimmed, ",") {
		item := strings.TrimSpace(part)
		if item == "" {
			continue
		}
		if !strings.Contains(item, "/") {
			ip := net.ParseIP(item)
			if ip == nil {
				return nil, fmt.Errorf("invalid trusted proxy IP/CIDR %q", item)
			}
			if ip4 := ip.To4(); ip4 != nil {
				item = ip4.String() + "/32"
			} else {
				item = ip.String() + "/128"
			}
		}
		_, ipNet, err := net.ParseCIDR(item)
		if err != nil {
			return nil, fmt.Errorf("invalid trusted proxy CIDR %q: %w", item, err)
		}
		nets = append(nets, ipNet)
	}
	if len(nets) == 0 {
		return nil, errors.New("trusted proxy CIDR list cannot be empty")
	}
	return nets, nil
}

func localOwnerPrincipal() Principal {
	return Principal{
		UserID:        OwnerLocal,
		Authenticated: true,
		CanPersist:    true,
		CanExecute:    true,
	}
}

func validateHTTPHeaderToken(rawName, envLabel string) (string, error) {
	trimmed := strings.TrimSpace(rawName)
	if trimmed == "" {
		return "", nil
	}
	for _, r := range trimmed {
		if r <= 0x20 || r >= 0x7f || strings.ContainsRune("()<>@,;:\\\"/[]?={}", r) {
			return "", fmt.Errorf("invalid %s header name %q", envLabel, rawName)
		}
	}
	return trimmed, nil
}

func normalizeAndValidateAuthConfig(cfg AuthConfig) (AuthConfig, []*net.IPNet, error) {
	normAuth, err := NormalizeAuthMode(cfg.Mode)
	if err != nil {
		return AuthConfig{}, nil, err
	}
	cfg.Mode = normAuth
	if strings.TrimSpace(cfg.TrustedProxyCIDRs) == "" {
		cfg.TrustedProxyCIDRs = defaultTrustedCIDRs
	} else {
		cfg.TrustedProxyCIDRs = strings.TrimSpace(cfg.TrustedProxyCIDRs)
	}
	nets, err := parseCIDRList(cfg.TrustedProxyCIDRs)
	if err != nil {
		return AuthConfig{}, nil, err
	}
	if strings.TrimSpace(cfg.ProxyUserHeader) == "" {
		cfg.ProxyUserHeader = defaultProxyUserHeader
	} else {
		userHdr, hErr := validateHTTPHeaderToken(cfg.ProxyUserHeader, "PROOF_FOREST_PROXY_USER_HEADER")
		if hErr != nil {
			return AuthConfig{}, nil, hErr
		}
		cfg.ProxyUserHeader = userHdr
	}
	dispHdr, dErr := validateHTTPHeaderToken(cfg.ProxyDisplayHeader, "PROOF_FOREST_PROXY_DISPLAY_HEADER")
	if dErr != nil {
		return AuthConfig{}, nil, dErr
	}
	cfg.ProxyDisplayHeader = dispHdr
	loginURL, lErr := ValidateAuthNavigationURL(cfg.LoginURL, cfg.AllowInsecureHTTP)
	if lErr != nil {
		return AuthConfig{}, nil, fmt.Errorf("PROOF_FOREST_AUTH_LOGIN_URL: %w", lErr)
	}
	logoutURL, oErr := ValidateAuthNavigationURL(cfg.LogoutURL, cfg.AllowInsecureHTTP)
	if oErr != nil {
		return AuthConfig{}, nil, fmt.Errorf("PROOF_FOREST_AUTH_LOGOUT_URL: %w", oErr)
	}
	cfg.LoginURL = loginURL
	cfg.LogoutURL = logoutURL
	return cfg, nets, nil
}

func normalizeExecutionMode(raw string) (string, error) {
	trimmed := strings.ToLower(strings.TrimSpace(raw))
	switch trimmed {
	case "", prover.PolicyProofOnly:
		return prover.PolicyProofOnly, nil
	case "full":
		return "full", nil
	default:
		return "", fmt.Errorf("invalid execution mode %q (expected %q or \"full\")", raw, prover.PolicyProofOnly)
	}
}

// ValidateStartupConfig validates the joint execution mode, network exposure, and `AuthConfig` invariants:
//  1. `--lean-mode=full` (in-process/local unrestricted mode) is strictly single-user local (`AUTH_MODE=none` + loopback only).
//  2. `AllowUnrestrictedWorkers` (isolated container workers with `executionPolicy: "unrestricted"`, e.g. Mathlib / Rocq)
//     is permitted only on single-user loopback (`AUTH_MODE=none`) or authenticated self-hosted `AUTH_MODE=proxy`
//     (never on unauthenticated `AUTH_MODE=public` or non-loopback `AUTH_MODE=none`).
//  3. `AUTH_MODE=none` refuses non-loopback `effectiveBindAddr` or `allowedHostsCSV` unless `AllowInsecureNone` is explicitly enabled.
//  4. `TrustedProxyCIDRs` and `ProxyUserHeader` are validated upfront.
func ValidateStartupConfig(rawExecMode, effectiveBindAddr, allowedHostsCSV string, authCfg AuthConfig) (string, AuthConfig, error) {
	execMode, err := validateServerModeConfig(rawExecMode, effectiveBindAddr, allowedHostsCSV)
	if err != nil {
		return "", AuthConfig{}, err
	}
	normCfg, _, err := normalizeAndValidateAuthConfig(authCfg)
	if err != nil {
		return "", AuthConfig{}, err
	}

	if execMode == "full" && normCfg.Mode != AuthModeNone {
		return "", AuthConfig{}, fmt.Errorf("full mode is single-user local only and cannot be combined with AUTH_MODE=%q", normCfg.Mode)
	}

	if normCfg.Mode == AuthModeNone && !normCfg.AllowInsecureNone {
		if badHost, nonLoopbackAddr := inspectNonLoopbackExposure(effectiveBindAddr, allowedHostsCSV); badHost != "" || nonLoopbackAddr {
			return "", AuthConfig{}, errors.New("AUTH_MODE=none cannot be exposed to non-loopback hosts without explicit -allow-insecure-none / PROOF_FOREST_ALLOW_INSECURE_NONE=1; use AUTH_MODE=public for a stateless playground or AUTH_MODE=proxy behind a reverse proxy")
		}
	}

	if normCfg.AllowUnrestrictedWorkers {
		switch normCfg.Mode {
		case AuthModePublic:
			return "", AuthConfig{}, errors.New("PROOF_FOREST_ALLOW_UNRESTRICTED_WORKERS cannot be enabled with unauthenticated AUTH_MODE=public; use AUTH_MODE=proxy")
		case AuthModeNone:
			if badHost, nonLoopbackAddr := inspectNonLoopbackExposure(effectiveBindAddr, allowedHostsCSV); badHost != "" || nonLoopbackAddr {
				return "", AuthConfig{}, errors.New("PROOF_FOREST_ALLOW_UNRESTRICTED_WORKERS requires AUTH_MODE=proxy on non-loopback hosts")
			}
		}
	}

	return execMode, normCfg, nil
}

// NewAuthenticator builds an `Authenticator` for the given `AuthConfig`.
func NewAuthenticator(cfg AuthConfig) (Authenticator, error) {
	normCfg, nets, err := normalizeAndValidateAuthConfig(cfg)
	if err != nil {
		return nil, err
	}

	switch normCfg.Mode {
	case AuthModeNone:
		return &noneAuthenticator{}, nil
	case AuthModePublic:
		return &publicAuthenticator{trustedNets: nets}, nil
	case AuthModeProxy:
		return &proxyAuthenticator{
			trustedNets:           nets,
			userHeader:            normCfg.ProxyUserHeader,
			displayHeader:         normCfg.ProxyDisplayHeader,
			allowInsecureHTTP:     normCfg.AllowInsecureHTTP,
			allowPublicPlayground: normCfg.AllowPublicPlayground,
			loginURL:              normCfg.LoginURL,
			logoutURL:             normCfg.LogoutURL,
		}, nil
	default:
		return nil, fmt.Errorf("unsupported auth mode %q", normCfg.Mode)
	}
}

func isTrustedProxyPeer(remoteAddr string, trustedNets []*net.IPNet) bool {
	host, _ := splitNormalizedHostPort(remoteAddr)
	if host == "" {
		return false
	}
	if strings.EqualFold(host, "localhost") {
		host = "127.0.0.1"
	}
	ip := net.ParseIP(host)
	if ip == nil {
		return false
	}
	for _, n := range trustedNets {
		if n.Contains(ip) {
			return true
		}
	}
	return false
}

func parseForwardedIPToken(raw string) net.IP {
	cand := strings.TrimSpace(raw)
	if cand == "" {
		return nil
	}
	if ip := net.ParseIP(strings.Trim(cand, "[]")); ip != nil {
		return ip
	}
	if host, portStr, err := net.SplitHostPort(cand); err == nil {
		if p, pErr := strconv.Atoi(portStr); pErr == nil && p >= 0 && p <= 65535 {
			return net.ParseIP(strings.Trim(host, "[]"))
		}
	}
	return nil
}

func resolveClientActorKey(r *http.Request, trustedNets []*net.IPNet) string {
	if r == nil {
		return "ip:loopback"
	}
	if len(trustedNets) > 0 && isTrustedProxyPeer(r.RemoteAddr, trustedNets) {
		if xffVals := r.Header.Values("X-Forwarded-For"); len(xffVals) > 0 {
			if xff := strings.TrimSpace(strings.Join(xffVals, ", ")); xff != "" {
				parts := strings.Split(xff, ",")
				// Walk right-to-left and pick the rightmost IP not inside `trustedNets`.
				// Stop immediately on any malformed hop rather than continuing into client-controlled prefixes.
				var leftmostTrusted net.IP
				allValid := true
				for i := len(parts) - 1; i >= 0; i-- {
					ip := parseForwardedIPToken(parts[i])
					if ip == nil {
						allValid = false
						break
					}
					inTrusted := false
					for _, n := range trustedNets {
						if n.Contains(ip) {
							inTrusted = true
							break
						}
					}
					if !inTrusted {
						return "ip:" + ip.String()
					}
					leftmostTrusted = ip
				}
				// If every hop in X-Forwarded-For was a valid IP inside `trustedNets` (e.g. a LAN/bridge client
				// when RFC1918 ranges are trusted), use the leftmost proxy-recorded peer IP rather than falling
				// through to a potentially unstripped client `X-Real-IP` header.
				if allValid && leftmostTrusted != nil {
					return "ip:" + leftmostTrusted.String()
				}
				return directPeerActor(r).Key
			}
		}
		if xriVals := r.Header.Values("X-Real-IP"); len(xriVals) == 1 {
			if ip := parseForwardedIPToken(xriVals[0]); ip != nil {
				return "ip:" + ip.String()
			}
		}
	}
	return directPeerActor(r).Key
}

func firstHeaderValueToken(v string) string {
	if idx := strings.IndexByte(v, ','); idx >= 0 {
		v = v[:idx]
	}
	return strings.TrimSpace(v)
}

func isHTTPSRequest(r *http.Request, fromTrustedProxy bool) bool {
	if r == nil {
		return false
	}
	if r.TLS != nil {
		return true
	}
	if fromTrustedProxy {
		proto := firstHeaderValueToken(r.Header.Get("X-Forwarded-Proto"))
		if strings.EqualFold(proto, "https") {
			return true
		}
	}
	return false
}

func truncateUTF8Runes(s string, maxRunes int) string {
	if maxRunes <= 0 || utf8.RuneCountInString(s) <= maxRunes {
		return s
	}
	count := 0
	for idx := range s {
		if count == maxRunes {
			return s[:idx]
		}
		count++
	}
	return s
}

// SanitizeDisplayLabel normalizes an optional human-readable display label (e.g. from
// `PROOF_FOREST_PROXY_DISPLAY_HEADER`), stripping email domains, leading `@` prefixes, and
// rejecting control characters or reserved owner names so PII redaction invariants hold.
func SanitizeDisplayLabel(raw string) string {
	s := strings.TrimSpace(raw)
	if s == "" || !utf8.ValidString(s) {
		return ""
	}
	for _, r := range s {
		if r < 0x20 || r == 0x7f {
			return ""
		}
	}
	s = strings.TrimSpace(strings.TrimLeft(s, "@"))
	if at := strings.IndexByte(s, '@'); at > 0 {
		s = strings.TrimSpace(s[:at])
	}
	s = strings.TrimSpace(truncateUTF8Runes(s, 32))
	if s == "" || strings.EqualFold(s, OwnerSystem) || strings.EqualFold(s, OwnerLocal) {
		return ""
	}
	return s
}

func sanitizePrincipalUserID(raw string) (string, error) {
	u := strings.TrimSpace(raw)
	if u == "" || len(u) > 128 || !utf8.ValidString(u) {
		return "", ErrInvalidPrincipal
	}
	for _, r := range u {
		if r <= 0x20 || r == 0x7f || r == ',' {
			return "", ErrInvalidPrincipal
		}
	}
	if strings.EqualFold(u, OwnerSystem) || strings.EqualFold(u, OwnerLocal) {
		return "", ErrInvalidPrincipal
	}
	return u, nil
}

type noneAuthenticator struct{}

func (*noneAuthenticator) Mode() string { return AuthModeNone }

func (*noneAuthenticator) ResolveActor(r *http.Request) RequestActor {
	return directPeerActor(r)
}

func (*noneAuthenticator) ResolvePrincipal(_ *http.Request) (Principal, error) {
	return localOwnerPrincipal(), nil
}

type publicAuthenticator struct {
	trustedNets []*net.IPNet
}

func (*publicAuthenticator) Mode() string { return AuthModePublic }

func (a *publicAuthenticator) IsTrustedProxyPeer(remoteAddr string) bool {
	return isTrustedProxyPeer(remoteAddr, a.trustedNets)
}

func (a *publicAuthenticator) ResolveActor(r *http.Request) RequestActor {
	return RequestActor{Key: resolveClientActorKey(r, a.trustedNets)}
}

func (*publicAuthenticator) ResolvePrincipal(_ *http.Request) (Principal, error) {
	return Principal{
		Authenticated: false,
		CanPersist:    false,
		CanExecute:    true,
	}, nil
}

type proxyAuthenticator struct {
	trustedNets           []*net.IPNet
	userHeader            string
	displayHeader         string
	allowInsecureHTTP     bool
	allowPublicPlayground bool
	loginURL              string
	logoutURL             string
}

func (*proxyAuthenticator) Mode() string        { return AuthModeProxy }
func (a *proxyAuthenticator) LoginURL() string  { return a.loginURL }
func (a *proxyAuthenticator) LogoutURL() string { return a.logoutURL }

func (a *proxyAuthenticator) IsTrustedProxyPeer(remoteAddr string) bool {
	return isTrustedProxyPeer(remoteAddr, a.trustedNets)
}

func (a *proxyAuthenticator) ResolvePrincipal(r *http.Request) (Principal, error) {
	trustedPeer := r != nil && isTrustedProxyPeer(r.RemoteAddr, a.trustedNets)
	rawUser := ""
	if r != nil {
		vals := r.Header.Values(a.userHeader)
		nonEmpty := 0
		for _, v := range vals {
			t := strings.TrimSpace(v)
			if t != "" {
				nonEmpty++
				rawUser = t
			}
		}
		if nonEmpty > 1 || (nonEmpty == 1 && len(vals) > 1) {
			return Principal{}, ErrUntrustedProxy
		}
	}
	if rawUser != "" && !trustedPeer {
		return Principal{}, ErrUntrustedProxy
	}

	reqHost := ""
	peerHost := ""
	if r != nil {
		reqHost, _ = splitNormalizedHostPort(r.Host)
		peerHost, _ = splitNormalizedHostPort(r.RemoteAddr)
	}
	loopbackPlainExempt := reqHost != "" && isLoopbackHost(reqHost) && peerHost != "" && isLoopbackHost(peerHost)
	if !loopbackPlainExempt && !a.allowInsecureHTTP && !isHTTPSRequest(r, trustedPeer) {
		return Principal{}, ErrHTTPSRequired
	}

	if rawUser == "" {
		return Principal{
			Authenticated: false,
			CanPersist:    false,
			CanExecute:    a.allowPublicPlayground,
		}, nil
	}

	uid, err := sanitizePrincipalUserID(rawUser)
	if err != nil {
		return Principal{}, err
	}
	displayLabel := ""
	if a.displayHeader != "" && r != nil {
		dVals := r.Header.Values(a.displayHeader)
		if len(dVals) == 1 {
			displayLabel = SanitizeDisplayLabel(dVals[0])
		}
	}
	return Principal{
		UserID:        uid,
		DisplayLabel:  displayLabel,
		Authenticated: true,
		CanPersist:    true,
		CanExecute:    true,
	}, nil
}

func (a *proxyAuthenticator) ResolveActor(r *http.Request) RequestActor {
	if r != nil {
		if p, ok := r.Context().Value(principalContextKey{}).(Principal); ok {
			if p.Authenticated && p.UserID != "" {
				return RequestActor{Key: "user:" + p.UserID}
			}
			return RequestActor{Key: resolveClientActorKey(r, a.trustedNets)}
		}
	}
	if p, err := a.ResolvePrincipal(r); err == nil && p.Authenticated && p.UserID != "" {
		return RequestActor{Key: "user:" + p.UserID}
	}
	return RequestActor{Key: resolveClientActorKey(r, a.trustedNets)}
}
