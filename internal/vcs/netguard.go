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

// NetGuard enforces remote URL transport rules and SSRF IP/hostname protections.
type NetGuard struct {
	AllowPrivateNetworks bool
	AllowInsecureHTTP    bool
	AllowFileProtocol    bool // Strictly for isolated unit tests; never enabled in production HTTP handlers
	AllowedHosts         []string
	BlockedHosts         []string
	LookupIP             func(ctx context.Context, host string) ([]net.IP, error)
}

func DefaultNetGuard(allowedHostsCSV string) *NetGuard {
	g := &NetGuard{}
	g.AddAllowedHosts(allowedHostsCSV)
	return g
}

func (g *NetGuard) AddAllowedHosts(rawCSVs ...string) {
	if g == nil {
		return
	}
	for _, csv := range rawCSVs {
		for _, part := range strings.Split(csv, ",") {
			h := normalizeHostPattern(part)
			if h == "" {
				continue
			}
			dup := false
			for _, existing := range g.AllowedHosts {
				if existing == h {
					dup = true
					break
				}
			}
			if !dup {
				g.AllowedHosts = append(g.AllowedHosts, h)
			}
		}
	}
}

func (g *NetGuard) AddBlockedHosts(hosts ...string) {
	if g == nil {
		return
	}
	for _, raw := range hosts {
		h := normalizeHostPattern(raw)
		if h != "" {
			g.BlockedHosts = append(g.BlockedHosts, h)
		}
	}
}

func normalizeHostPattern(raw string) string {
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

func matchHostPatterns(host string, patterns []string) bool {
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

func (g *NetGuard) matchesAllowedHost(host string) bool {
	return g != nil && matchHostPatterns(host, g.AllowedHosts)
}

func (g *NetGuard) matchesBlockedHost(host string) bool {
	return g != nil && matchHostPatterns(host, g.BlockedHosts)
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
	if host == "" {
		return ParsedRemote{}, fmt.Errorf("%w: missing hostname in repository URL", ErrDisallowedRemote)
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

	if g.matchesBlockedHost(parsed.Host) {
		return ParsedRemote{}, fmt.Errorf("%w: internal host %q is blocked", ErrDisallowedRemote, parsed.Host)
	}
	if allowPriv || g.matchesAllowedHost(parsed.Host) {
		return parsed, nil
	}

	// Always block literal loopback/private/link-local IPs immediately
	if ip := net.ParseIP(parsed.Host); ip != nil {
		if isRestrictedTargetIP(ip) {
			return ParsedRemote{}, fmt.Errorf("%w: private or loopback IP %q is blocked (add host to PROOF_FOREST_GIT_ALLOWED_HOSTS if intentional)", ErrDisallowedRemote, parsed.Host)
		}
		return parsed, nil
	}
	if strings.EqualFold(parsed.Host, "localhost") || strings.HasSuffix(parsed.Host, ".localhost") {
		return ParsedRemote{}, fmt.Errorf("%w: localhost Git remotes are blocked", ErrDisallowedRemote)
	}

	// Resolve DNS with short bounded timeout to prevent SSRF to internal services (e.g., `lean-worker`, cloud metadata)
	lookup := defaultLookupIP
	if g != nil && g.LookupIP != nil {
		lookup = g.LookupIP
	}
	dnsCtx, cancel := context.WithTimeout(ctx, 4*time.Second)
	defer cancel()
	ips, lErr := lookup(dnsCtx, parsed.Host)
	if lErr != nil {
		return ParsedRemote{}, fmt.Errorf("failed to resolve remote Git host %q: %w", parsed.Host, lErr)
	}
	if len(ips) == 0 {
		return ParsedRemote{}, fmt.Errorf("remote Git host %q resolved to no IP addresses", parsed.Host)
	}
	for _, ip := range ips {
		if isRestrictedTargetIP(ip) {
			return ParsedRemote{}, fmt.Errorf("%w: host %q resolves to private or internal address", ErrDisallowedRemote, parsed.Host)
		}
	}
	return parsed, nil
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
