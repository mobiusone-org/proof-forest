package server

import (
	"errors"
	"fmt"
	"net"
	"net/http"
	"os"
	"strings"

	"proof-forest/internal/lean"
)

const (
	AuthModeNone   = "none"
	AuthModePublic = "public"
	AuthModeProxy  = "proxy"

	OwnerSystem = "system"
	OwnerLocal  = "local"

	VisibilityPrivate  = "private"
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
	Authenticated bool   `json:"authenticated"`
	CanPersist    bool   `json:"canPersist"`
	CanExecute    bool   `json:"canExecute"`
}

// Authenticator resolves request principals and scheduling actors behind a single interface
// so future modes (such as `builtin` or Downstream SSO) require zero changes to Store or route handlers.
type Authenticator interface {
	ActorResolver
	Mode() string
	ResolvePrincipal(r *http.Request) (Principal, error)
}

// AuthConfig configures server authentication and proxy trust boundaries.
type AuthConfig struct {
	Mode                  string
	AllowInsecureNone     bool
	AllowInsecureHTTP     bool
	AllowPublicPlayground bool
	TrustedProxyCIDRs     string
	ProxyUserHeader       string
}

func parseEnvBool(name string) bool {
	switch strings.ToLower(strings.TrimSpace(os.Getenv(name))) {
	case "1", "true", "yes", "on":
		return true
	default:
		return false
	}
}

// AuthConfigFromEnv reads `AUTH_MODE` and `PROOF_FOREST_*` auth settings from environment variables.
func AuthConfigFromEnv() AuthConfig {
	mode := strings.TrimSpace(os.Getenv("AUTH_MODE"))
	if mode == "" {
		mode = strings.TrimSpace(os.Getenv("PROOF_FOREST_AUTH_MODE"))
	}
	trustedCIDRs := strings.TrimSpace(os.Getenv("TRUSTED_PROXY_CIDRS"))
	if trustedCIDRs == "" {
		trustedCIDRs = strings.TrimSpace(os.Getenv("PROOF_FOREST_TRUSTED_PROXY_CIDRS"))
	}
	userHdr := strings.TrimSpace(os.Getenv("PROOF_FOREST_PROXY_USER_HEADER"))
	return AuthConfig{
		Mode:                  mode,
		AllowInsecureNone:     parseEnvBool("PROOF_FOREST_ALLOW_INSECURE_NONE"),
		AllowInsecureHTTP:     parseEnvBool("PROOF_FOREST_ALLOW_INSECURE_HTTP"),
		AllowPublicPlayground: parseEnvBool("PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND"),
		TrustedProxyCIDRs:     trustedCIDRs,
		ProxyUserHeader:       userHdr,
	}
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
	case VisibilityUnlisted:
		return VisibilityUnlisted, nil
	default:
		return "", fmt.Errorf("unsupported visibility %q (expected %q or %q)", raw, VisibilityPrivate, VisibilityUnlisted)
	}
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
		cfg.ProxyUserHeader = strings.TrimSpace(cfg.ProxyUserHeader)
	}
	return cfg, nets, nil
}

// ValidateStartupConfig validates the joint Lean backend mode, network exposure, and `AuthConfig` invariants:
//  1. `--lean-mode=full` is strictly single-user local (`AUTH_MODE=none` + loopback only).
//  2. `AUTH_MODE=none` refuses non-loopback exposure unless `AllowInsecureNone` is explicitly enabled.
//  3. `TrustedProxyCIDRs` and `ProxyUserHeader` are validated upfront.
func ValidateStartupConfig(rawLeanMode, listenAddr, allowedHostsCSV, remoteWorkerURL string, authCfg AuthConfig) (string, AuthConfig, error) {
	leanMode, err := ValidateServerModeConfig(rawLeanMode, listenAddr, allowedHostsCSV, remoteWorkerURL)
	if err != nil {
		return "", AuthConfig{}, err
	}
	normCfg, _, err := normalizeAndValidateAuthConfig(authCfg)
	if err != nil {
		return "", AuthConfig{}, err
	}

	if leanMode == lean.LeanModeFull && normCfg.Mode != AuthModeNone {
		return "", AuthConfig{}, fmt.Errorf("full Lean mode is single-user local only and cannot be combined with AUTH_MODE=%q", normCfg.Mode)
	}

	if normCfg.Mode == AuthModeNone && !normCfg.AllowInsecureNone {
		if badHost, nonLoopbackAddr := inspectNonLoopbackExposure(listenAddr, allowedHostsCSV, remoteWorkerURL); badHost != "" || nonLoopbackAddr {
			return "", AuthConfig{}, errors.New("AUTH_MODE=none cannot be exposed to non-loopback hosts without explicit -allow-insecure-none / PROOF_FOREST_ALLOW_INSECURE_NONE=1; use AUTH_MODE=public for a stateless playground or AUTH_MODE=proxy behind a reverse proxy")
		}
	}

	return leanMode, normCfg, nil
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
			allowInsecureHTTP:     normCfg.AllowInsecureHTTP,
			allowPublicPlayground: normCfg.AllowPublicPlayground,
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

func resolveClientActorKey(r *http.Request, trustedNets []*net.IPNet) string {
	if r == nil {
		return "ip:loopback"
	}
	if len(trustedNets) > 0 && isTrustedProxyPeer(r.RemoteAddr, trustedNets) {
		if xff := strings.TrimSpace(r.Header.Get("X-Forwarded-For")); xff != "" {
			parts := strings.Split(xff, ",")
			// Walk right-to-left and pick the rightmost IP not inside `trustedNets`.
			for i := len(parts) - 1; i >= 0; i-- {
				cand := strings.TrimSpace(parts[i])
				ip := net.ParseIP(cand)
				if ip == nil {
					continue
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
			}
		}
		if xri := strings.TrimSpace(r.Header.Get("X-Real-IP")); xri != "" {
			if ip := net.ParseIP(xri); ip != nil {
				return "ip:" + ip.String()
			}
		}
	}
	return (ipActorResolver{}).ResolveActor(r).Key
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

func sanitizePrincipalUserID(raw string) (string, error) {
	u := strings.TrimSpace(raw)
	if u == "" || len(u) > 128 {
		return "", ErrInvalidPrincipal
	}
	for _, r := range u {
		if r <= 0x20 || r == 0x7f {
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
	return (ipActorResolver{}).ResolveActor(r)
}

func (*noneAuthenticator) ResolvePrincipal(_ *http.Request) (Principal, error) {
	return localOwnerPrincipal(), nil
}

type publicAuthenticator struct {
	trustedNets []*net.IPNet
}

func (*publicAuthenticator) Mode() string { return AuthModePublic }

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
	allowInsecureHTTP     bool
	allowPublicPlayground bool
}

func (*proxyAuthenticator) Mode() string { return AuthModeProxy }

func (a *proxyAuthenticator) ResolvePrincipal(r *http.Request) (Principal, error) {
	trustedPeer := r != nil && isTrustedProxyPeer(r.RemoteAddr, a.trustedNets)
	rawUser := ""
	if r != nil {
		rawUser = strings.TrimSpace(r.Header.Get(a.userHeader))
	}
	if rawUser != "" && !trustedPeer {
		return Principal{}, ErrUntrustedProxy
	}

	reqHost := ""
	if r != nil {
		reqHost, _ = splitNormalizedHostPort(r.Host)
	}
	if reqHost != "" && !isLoopbackHost(reqHost) && !a.allowInsecureHTTP && !isHTTPSRequest(r, trustedPeer) {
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
	return Principal{
		UserID:        uid,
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
