// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package vcs

import (
	"context"
	"errors"
	"fmt"
	"net"
	"net/url"
	"regexp"
	"strings"
	"time"
)

var scpLikeRemoteRe = regexp.MustCompile(`^([A-Za-z0-9._-]+)@(\[[0-9a-fA-F:]+\]|[A-Za-z0-9.-]+):([A-Za-z0-9._/-]+)$`)

// ParsedRemote describes a validated, credential-scrubbed Git remote URL.
type ParsedRemote struct {
	CanonicalURL string // Safe URL stored in `.git/config` (never embeds passwords/tokens)
	Scheme       string // "https" | "http" | "ssh" | "file"
	Host         string // Lowercase hostname without port or brackets
	Port         string
	RepoPath     string // Normalized `owner/repo` or `group/sub/repo` without leading/trailing `/` or `.git`
	WebBaseURL   string // `https://<host>/<repoPath>` when derivable
}

// NetGuard enforces remote URL transport rules, outbound host allowlists, and SSRF IP/hostname protections.
type NetGuard struct {
	AllowPrivateNetworks bool
	AllowInsecureHTTP    bool
	AllowFileProtocol    bool // Strictly for isolated unit tests; never enabled in production HTTP handlers
	AllowedHosts         []string
	RestrictHosts        []string
	BlockedHosts         []string
	LookupIP             func(ctx context.Context, host string) ([]net.IP, error)
	DialContext          func(ctx context.Context, network, addr string) (net.Conn, error)
}

func DefaultNetGuard(allowedHostsCSV string) *NetGuard {
	g := &NetGuard{}
	g.AddAllowedHosts(allowedHostsCSV)
	return g
}

// ParseHostPatternsCSV parses and validates a comma-separated list of exact hostnames or `.domain` suffixes,
// failing closed if any non-empty entry is malformed (such as `*` or `0.0.0.0`).
func ParseHostPatternsCSV(rawCSV string) ([]string, error) {
	trimmed := strings.TrimSpace(rawCSV)
	if trimmed == "" {
		return nil, nil
	}
	var out []string
	for _, part := range strings.Split(trimmed, ",") {
		rawItem := strings.TrimSpace(part)
		if rawItem == "" {
			continue
		}
		h := normalizeHostPattern(rawItem)
		if h == "" {
			return nil, fmt.Errorf("invalid Git host pattern %q", rawItem)
		}
		dup := false
		for _, existing := range out {
			if existing == h {
				dup = true
				break
			}
		}
		if !dup {
			out = append(out, h)
		}
	}
	if len(out) == 0 {
		return nil, errors.New("Git host restriction list cannot be empty when specified")
	}
	return out, nil
}

func appendUniqueHostPatterns(dst []string, rawCSVs ...string) []string {
	for _, csv := range rawCSVs {
		for _, part := range strings.Split(csv, ",") {
			h := normalizeHostPattern(part)
			if h == "" {
				continue
			}
			dup := false
			for _, existing := range dst {
				if existing == h {
					dup = true
					break
				}
			}
			if !dup {
				dst = append(dst, h)
			}
		}
	}
	return dst
}

func (g *NetGuard) AddAllowedHosts(rawCSVs ...string) {
	if g == nil {
		return
	}
	g.AllowedHosts = appendUniqueHostPatterns(g.AllowedHosts, rawCSVs...)
}

// SetRestrictHostsCSV parses and assigns `PROOF_FOREST_GIT_RESTRICT_HOSTS`, failing closed on invalid entries.
func (g *NetGuard) SetRestrictHostsCSV(rawCSV string) error {
	if g == nil {
		return nil
	}
	patterns, err := ParseHostPatternsCSV(rawCSV)
	if err != nil {
		return err
	}
	g.RestrictHosts = patterns
	return nil
}

func (g *NetGuard) AddBlockedHosts(hosts ...string) {
	if g == nil {
		return
	}
	for _, raw := range hosts {
		h := NormalizeHostPattern(raw)
		if h != "" {
			g.BlockedHosts = append(g.BlockedHosts, h)
		}
	}
}

// NormalizeHostPattern normalizes an exact hostname, IP literal, URL origin, or leading-dot `.domain`
// suffix pattern (rejecting wildcards `*` and unspecified `0.0.0.0` / `::` addresses).
func NormalizeHostPattern(raw string) string {
	s := strings.TrimSpace(raw)
	if s == "" {
		return ""
	}
	if strings.Contains(s, "://") {
		if u, err := url.Parse(s); err == nil && u.Hostname() != "" {
			return strings.ToLower(strings.Trim(u.Hostname(), "[]"))
		}
	}
	if strings.HasPrefix(s, ".") {
		if idx := strings.IndexByte(s, ':'); idx > 0 {
			s = s[:idx]
		}
		s = strings.ToLower(strings.TrimRight(s, "."))
		if len(s) <= 1 {
			return ""
		}
		return s
	}
	if h, _, err := net.SplitHostPort(s); err == nil {
		s = h
	}
	s = strings.ToLower(strings.Trim(s, "[]"))
	if s == "" || s == "*" || s == "0.0.0.0" || s == "::" {
		return ""
	}
	return s
}

func normalizeHostPattern(raw string) string {
	return NormalizeHostPattern(raw)
}

// MatchHostPatterns reports whether `host` matches any exact hostname or leading-dot `.domain` suffix in `patterns`.
func MatchHostPatterns(host string, patterns []string) bool {
	if host == "" || len(patterns) == 0 {
		return false
	}
	h := strings.ToLower(strings.Trim(host, "[]"))
	for _, pat := range patterns {
		if strings.HasPrefix(pat, ".") {
			if len(h) > len(pat) && strings.HasSuffix(h, pat) {
				return true
			}
		} else if h == pat {
			return true
		}
	}
	return false
}

func matchHostPatterns(host string, patterns []string) bool {
	return MatchHostPatterns(host, patterns)
}

func (g *NetGuard) matchesAllowedHost(host string) bool {
	return g != nil && matchHostPatterns(host, g.AllowedHosts)
}

func (g *NetGuard) matchesRestrictHost(host string) bool {
	return g != nil && matchHostPatterns(host, g.RestrictHosts)
}

func (g *NetGuard) matchesBlockedHost(host string) bool {
	return g != nil && matchHostPatterns(host, g.BlockedHosts)
}

// ValidateHostPolicy checks a target hostname against `BlockedHosts` and (when configured) `RestrictHosts`
// without performing network DNS resolution.
func (g *NetGuard) ValidateHostPolicy(rawHost string) error {
	h := NormalizeCredentialHost(rawHost)
	if h == "" || strings.HasPrefix(h, ".") {
		return fmt.Errorf("%w: invalid Git host %q", ErrDisallowedRemote, rawHost)
	}
	return g.checkHostLists(h, false)
}

func (g *NetGuard) checkHostLists(host string, skipRestrictList bool) error {
	if g.matchesBlockedHost(host) {
		return fmt.Errorf("%w: internal host %q is blocked", ErrDisallowedRemote, host)
	}
	if !skipRestrictList && g != nil && len(g.RestrictHosts) > 0 && !g.matchesRestrictHost(host) {
		return fmt.Errorf("%w: host %q is not permitted by server Git host policy", ErrDisallowedRemote, host)
	}
	return nil
}

// ParseRemoteURL parses and scrubs a Git remote URL without performing network DNS resolution.
func ParseRemoteURL(raw string) (ParsedRemote, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return ParsedRemote{}, errors.New("repository URL is required")
	}
	if strings.HasPrefix(trimmed, "-") {
		return ParsedRemote{}, fmt.Errorf("%w: URL cannot start with '-'", ErrDisallowedRemote)
	}
	for _, r := range trimmed {
		if r <= 0x20 || r == 0x7f {
			return ParsedRemote{}, fmt.Errorf("%w: URL contains control characters or spaces", ErrDisallowedRemote)
		}
	}

	// 1. SCP-style SSH remote: `git@github.com:owner/repo.git`
	if !strings.Contains(trimmed, "://") {
		m := scpLikeRemoteRe.FindStringSubmatch(trimmed)
		if m == nil {
			return ParsedRemote{}, fmt.Errorf("%w: expected https://..., ssh://..., or git@host:owner/repo.git", ErrDisallowedRemote)
		}
		sshUser := m[1]
		rawHost := m[2]
		host := strings.ToLower(strings.Trim(rawHost, "[]"))
		if !isSafeSSHToken(sshUser) || !isSafeSSHHost(host) {
			return ParsedRemote{}, fmt.Errorf("%w: unsafe SSH user or hostname in repository URL", ErrDisallowedRemote)
		}
		rawPath := strings.TrimPrefix(m[3], "/")
		repoPath, err := cleanRemoteRepoPath(rawPath)
		if err != nil {
			return ParsedRemote{}, err
		}
		canonical := fmt.Sprintf("%s@%s:%s.git", sshUser, rawHost, repoPath)
		return ParsedRemote{
			CanonicalURL: canonical,
			Scheme:       "ssh",
			Host:         host,
			RepoPath:     repoPath,
			WebBaseURL:   fmt.Sprintf("https://%s/%s", formatHostForURL(host, ""), repoPath),
		}, nil
	}

	// 2. Standard RFC 3986 URL (`https://`, `ssh://`, etc.)
	u, err := url.Parse(trimmed)
	if err != nil {
		return ParsedRemote{}, fmt.Errorf("%w: malformed URL", ErrDisallowedRemote)
	}
	scheme := strings.ToLower(u.Scheme)
	switch scheme {
	case "file":
		if u.Path == "" {
			return ParsedRemote{}, fmt.Errorf("%w: empty file repository path", ErrDisallowedRemote)
		}
		return ParsedRemote{
			CanonicalURL: "file://" + u.Path,
			Scheme:       "file",
			RepoPath:     strings.TrimSuffix(strings.Trim(u.Path, "/"), ".git"),
		}, nil
	case "https", "http", "ssh":
	default:
		return ParsedRemote{}, fmt.Errorf("%w: unsupported transport scheme %q (use https or ssh)", ErrDisallowedRemote, scheme)
	}

	host := strings.ToLower(strings.Trim(u.Hostname(), "[]"))
	if host == "" || strings.HasPrefix(host, "-") {
		return ParsedRemote{}, fmt.Errorf("%w: missing or unsafe hostname in repository URL", ErrDisallowedRemote)
	}
	if scheme == "ssh" && !isSafeSSHHost(host) {
		return ParsedRemote{}, fmt.Errorf("%w: unsafe SSH hostname in repository URL", ErrDisallowedRemote)
	}
	port := u.Port()
	if port != "" {
		for _, ch := range port {
			if ch < '0' || ch > '9' {
				return ParsedRemote{}, fmt.Errorf("%w: invalid port in repository URL", ErrDisallowedRemote)
			}
		}
	}

	repoPath, pErr := cleanRemoteRepoPath(u.Path)
	if pErr != nil {
		return ParsedRemote{}, pErr
	}

	cleanURL := url.URL{
		Scheme: scheme,
		Host:   formatHostForURL(host, port),
		Path:   "/" + strings.TrimLeft(u.Path, "/"),
	}
	if scheme == "ssh" {
		sshUser := "git"
		if u.User != nil && u.User.Username() != "" {
			sshUser = u.User.Username()
		}
		if !isSafeSSHToken(sshUser) {
			return ParsedRemote{}, fmt.Errorf("%w: unsafe SSH username in repository URL", ErrDisallowedRemote)
		}
		// Never retain password in SSH userinfo
		cleanURL.User = url.User(sshUser)
	}
	// For HTTP(S), `cleanURL.User` is strictly nil so tokens/passwords are never stored in `.git/config`.

	webScheme := "https"
	webPort := ""
	if scheme == "http" {
		webScheme = "http"
		webPort = port
	} else if scheme == "https" {
		webPort = port
	}

	return ParsedRemote{
		CanonicalURL: cleanURL.String(),
		Scheme:       scheme,
		Host:         host,
		Port:         port,
		RepoPath:     repoPath,
		WebBaseURL:   fmt.Sprintf("%s://%s/%s", webScheme, formatHostForURL(host, webPort), repoPath),
	}, nil
}

func isSafeSSHToken(s string) bool {
	if s == "" || len(s) > 64 || strings.HasPrefix(s, "-") {
		return false
	}
	for _, r := range s {
		if !((r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' || r == '.' || r == '-') {
			return false
		}
	}
	return true
}

func isSafeSSHHost(host string) bool {
	if host == "" || len(host) > 253 || strings.HasPrefix(host, "-") {
		return false
	}
	for _, r := range host {
		if !((r >= 'a' && r <= 'z') || (r >= '0' && r <= '9') || r == '.' || r == '-' || r == ':') {
			return false
		}
	}
	return true
}

func formatHostForURL(host, port string) string {
	h := host
	if strings.Contains(h, ":") && !strings.HasPrefix(h, "[") {
		h = "[" + h + "]"
	}
	if port != "" {
		return h + ":" + port
	}
	return h
}

func cleanRemoteRepoPath(rawPath string) (string, error) {
	trimmed := strings.Trim(rawPath, "/")
	if trimmed == "" {
		return "", fmt.Errorf("%w: repository path cannot be empty", ErrDisallowedRemote)
	}
	parts := strings.Split(trimmed, "/")
	out := make([]string, 0, len(parts))
	for _, seg := range parts {
		if seg == "" || seg == "." || seg == ".." {
			return "", fmt.Errorf("%w: invalid path segment in repository URL", ErrDisallowedRemote)
		}
		out = append(out, seg)
	}
	joined := strings.Join(out, "/")
	joined = strings.TrimSuffix(joined, ".git")
	if joined == "" {
		return "", fmt.Errorf("%w: repository name cannot be empty", ErrDisallowedRemote)
	}
	return joined, nil
}

// ValidateRemote parses a remote URL and enforces scheme, blocked-host, and SSRF IP protections.
func (g *NetGuard) ValidateRemote(ctx context.Context, rawURL string) (ParsedRemote, error) {
	parsed, err := ParseRemoteURL(rawURL)
	if err != nil {
		return ParsedRemote{}, err
	}

	allowFile := g != nil && g.AllowFileProtocol
	allowHTTP := g != nil && g.AllowInsecureHTTP
	allowPriv := g != nil && g.AllowPrivateNetworks

	if parsed.Scheme == "file" {
		if !allowFile {
			return ParsedRemote{}, fmt.Errorf("%w: local file:// repositories are disabled", ErrDisallowedRemote)
		}
		return parsed, nil
	}
	if parsed.Scheme == "http" && !allowHTTP {
		return ParsedRemote{}, fmt.Errorf("%w: plain http:// Git remotes are disabled; use https:// or ssh://", ErrDisallowedRemote)
	}

	if err := g.checkHostLists(parsed.Host, false); err != nil {
		return ParsedRemote{}, err
	}
	if allowPriv || g.matchesAllowedHost(parsed.Host) {
		return parsed, nil
	}

	if _, err := g.resolveDialTargetIPs(ctx, parsed.Host, true); err != nil {
		return ParsedRemote{}, err
	}
	return parsed, nil
}

func (g *NetGuard) resolveDialTargetIPs(ctx context.Context, rawHost string, skipRestrictList bool) ([]net.IP, error) {
	h := strings.ToLower(strings.Trim(strings.TrimSpace(rawHost), "[]"))
	if h == "" {
		return nil, fmt.Errorf("%w: missing hostname in repository URL", ErrDisallowedRemote)
	}
	if err := g.checkHostLists(h, skipRestrictList); err != nil {
		return nil, err
	}

	allowPriv := g != nil && (g.AllowPrivateNetworks || g.matchesAllowedHost(h))

	if ip := net.ParseIP(h); ip != nil {
		if !allowPriv && isRestrictedTargetIP(ip) {
			return nil, fmt.Errorf("%w: private or loopback IP %q is blocked (add host to PROOF_FOREST_GIT_ALLOWED_HOSTS if intentional)", ErrDisallowedRemote, h)
		}
		return []net.IP{ip}, nil
	}
	if !allowPriv && (strings.EqualFold(h, "localhost") || strings.HasSuffix(h, ".localhost")) {
		return nil, fmt.Errorf("%w: localhost Git remotes are blocked", ErrDisallowedRemote)
	}

	// Resolve DNS with short bounded timeout to prevent SSRF to internal services (e.g., `lean-worker`, cloud metadata)
	lookup := defaultLookupIP
	if g != nil && g.LookupIP != nil {
		lookup = g.LookupIP
	}
	dnsCtx, cancel := context.WithTimeout(ctx, 4*time.Second)
	defer cancel()
	ips, lErr := lookup(dnsCtx, h)
	if lErr != nil {
		return nil, fmt.Errorf("failed to resolve remote Git host %q: %w", h, lErr)
	}
	if len(ips) == 0 {
		return nil, fmt.Errorf("remote Git host %q resolved to no IP addresses", h)
	}
	if !allowPriv {
		for _, ip := range ips {
			if isRestrictedTargetIP(ip) {
				return nil, fmt.Errorf("%w: host %q resolves to private or internal address", ErrDisallowedRemote, h)
			}
		}
	}
	return ips, nil
}

// DialValidated returns a `DialContext` function that resolves DNS once, enforces NetGuard blocked-host,
// restrict-host, and SSRF IP rules, and connects directly to the validated IP literal to prevent DNS rebinding (TOCTOU).
func (g *NetGuard) DialValidated(skipRestrictList bool) func(ctx context.Context, network, addr string) (net.Conn, error) {
	return func(ctx context.Context, network, addr string) (net.Conn, error) {
		host, port, err := net.SplitHostPort(addr)
		if err != nil {
			return nil, err
		}
		ips, err := g.resolveDialTargetIPs(ctx, host, skipRestrictList)
		if err != nil {
			return nil, err
		}
		dial := (&net.Dialer{Timeout: 5 * time.Second}).DialContext
		if g != nil && g.DialContext != nil {
			dial = g.DialContext
		}
		var lastErr error
		for _, ip := range ips {
			conn, dErr := dial(ctx, network, net.JoinHostPort(ip.String(), port))
			if dErr == nil {
				return conn, nil
			}
			lastErr = dErr
		}
		if lastErr != nil {
			return nil, lastErr
		}
		return nil, fmt.Errorf("failed to connect to %q", host)
	}
}

func defaultLookupIP(ctx context.Context, host string) ([]net.IP, error) {
	addrs, err := net.DefaultResolver.LookupIPAddr(ctx, host)
	if err != nil {
		return nil, err
	}
	out := make([]net.IP, 0, len(addrs))
	for _, a := range addrs {
		out = append(out, a.IP)
	}
	return out, nil
}

func isRestrictedTargetIP(ip net.IP) bool {
	if ip == nil {
		return true
	}
	if ip.IsLoopback() || ip.IsPrivate() || ip.IsUnspecified() || ip.IsLinkLocalUnicast() || ip.IsLinkLocalMulticast() || ip.IsMulticast() {
		return true
	}
	// Shared Address Space RFC 6598 (100.64.0.0/10)
	if ip4 := ip.To4(); ip4 != nil {
		if ip4[0] == 100 && (ip4[1]&0xc0) == 64 {
			return true
		}
	}
	return false
}

// ValidateBranchName enforces `git check-ref-format --branch` invariants and blocks option injection.
func ValidateBranchName(raw string) (string, error) {
	b := strings.TrimSpace(raw)
	if b == "" || len(b) > 128 {
		return "", ErrInvalidBranch
	}
	if strings.HasPrefix(b, "-") || strings.HasPrefix(b, "/") || strings.HasSuffix(b, "/") || strings.HasSuffix(b, ".") || strings.HasSuffix(b, ".lock") {
		return "", ErrInvalidBranch
	}
	if b == "@" || strings.Contains(b, "..") || strings.Contains(b, "@{") || strings.Contains(b, "//") {
		return "", ErrInvalidBranch
	}
	for _, r := range b {
		if r <= 0x20 || r == 0x7f {
			return "", ErrInvalidBranch
		}
		switch r {
		case '\\', '~', '^', ':', '?', '*', '[':
			return "", ErrInvalidBranch
		}
	}
	for _, seg := range strings.Split(b, "/") {
		if seg == "" || strings.HasPrefix(seg, ".") || strings.HasSuffix(seg, ".lock") {
			return "", ErrInvalidBranch
		}
	}
	return b, nil
}
