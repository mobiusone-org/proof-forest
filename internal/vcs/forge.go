// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package vcs

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"strings"
	"time"
)

// ForgeDriver abstracts the minimal provider-specific differences across GitHub, GitLab,
// and generic Git servers while keeping core Git operations 100% transport-standard.
type ForgeDriver interface {
	ID() ForgeKind
	HTTPSGitUsername() string
	ChangeRequestLabel() string
	BuildChangeRequestURL(webBaseURL, baseBranch, headBranch string) string
	FetchUserIdentity(ctx context.Context, host, token string, guard *NetGuard) (*GitIdentity, error)
}

var (
	githubForge  ForgeDriver = &githubForgeDriver{}
	gitlabForge  ForgeDriver = &gitlabForgeDriver{}
	genericForge ForgeDriver = &genericForgeDriver{}
)

// NormalizeForgeKind normalizes a user-supplied forge identifier (`github` | `gitlab` | `generic`).
func NormalizeForgeKind(raw string) ForgeKind {
	switch strings.ToLower(strings.TrimSpace(raw)) {
	case string(ForgeGitHub):
		return ForgeGitHub
	case string(ForgeGitLab):
		return ForgeGitLab
	case "", string(ForgeGeneric):
		return ForgeGeneric
	default:
		return ForgeGeneric
	}
}

// ForgeForKind returns the `ForgeDriver` for an explicit `ForgeKind`.
func ForgeForKind(kind ForgeKind) ForgeDriver {
	switch kind {
	case ForgeGitHub:
		return githubForge
	case ForgeGitLab:
		return gitlabForge
	default:
		return genericForge
	}
}

// DetectForge selects the appropriate `ForgeDriver` using an optional explicit hint or hostname heuristics.
func DetectForge(remoteURLOrHost string, hint ForgeKind) ForgeDriver {
	if hint == ForgeGitHub {
		return githubForge
	}
	if hint == ForgeGitLab {
		return gitlabForge
	}

	host := strings.ToLower(strings.TrimSpace(remoteURLOrHost))
	if parsed, err := ParseRemoteURL(remoteURLOrHost); err == nil && parsed.Host != "" {
		host = parsed.Host
	}
	switch {
	case host == "github.com", strings.HasPrefix(host, "github."), strings.Contains(host, ".github."):
		return githubForge
	case host == "gitlab.com", strings.HasPrefix(host, "gitlab."), strings.Contains(host, ".gitlab."):
		return gitlabForge
	default:
		return genericForge
	}
}

// ConvertRemoteToSSH rewrites an HTTPS remote URL (`https://host/ns/repo.git`) into standard SCP SSH syntax
// (`git@host:ns/repo.git`) when a Workspace Deploy Key or SSH credential is selected.
func ConvertRemoteToSSH(rawURL string) (string, error) {
	parsed, err := ParseRemoteURL(rawURL)
	if err != nil {
		return "", err
	}
	if parsed.Scheme == "ssh" || parsed.Scheme == "file" {
		return parsed.CanonicalURL, nil
	}
	if parsed.Port != "" {
		return fmt.Sprintf("ssh://git@%s/%s.git", formatHostForURL(parsed.Host, parsed.Port), parsed.RepoPath), nil
	}
	return fmt.Sprintf("git@%s:%s.git", parsed.Host, parsed.RepoPath), nil
}

type githubForgeDriver struct{}

func (*githubForgeDriver) ID() ForgeKind            { return ForgeGitHub }
func (*githubForgeDriver) HTTPSGitUsername() string { return "x-access-token" }
func (*githubForgeDriver) ChangeRequestLabel() string {
	return "Open PR"
}

func (*githubForgeDriver) BuildChangeRequestURL(webBaseURL, baseBranch, headBranch string) string {
	base := strings.TrimRight(strings.TrimSpace(webBaseURL), "/")
	if base == "" || baseBranch == "" || headBranch == "" || baseBranch == headBranch {
		return ""
	}
	return fmt.Sprintf("%s/compare/%s...%s?expand=1",
		base,
		escapeBranchPath(baseBranch),
		escapeBranchPath(headBranch),
	)
}

func (*githubForgeDriver) FetchUserIdentity(ctx context.Context, host, token string, guard *NetGuard) (*GitIdentity, error) {
	h := NormalizeCredentialHost(host)
	if h == "" || token == "" {
		return nil, nil
	}
	if guard != nil {
		if err := guard.ValidateHostPolicy(h); err != nil {
			return nil, err
		}
	}
	apiURL := "https://api.github.com/user"
	skipRestrictOnDial := h == "github.com"
	if h != "github.com" {
		apiURL = fmt.Sprintf("https://%s/api/v3/user", formatHostForURL(h, ""))
	}
	body, err := fetchForgeJSON(ctx, apiURL, map[string]string{
		"Authorization": "Bearer " + token,
		"Accept":        "application/vnd.github+json",
		"User-Agent":    "Proof-Forest-VCS",
	}, guard, skipRestrictOnDial)
	if err != nil {
		return nil, err
	}
	var payload struct {
		Login string `json:"login"`
		Name  string `json:"name"`
		Email string `json:"email"`
	}
	if err := json.Unmarshal(body, &payload); err != nil {
		return nil, err
	}
	name := strings.TrimSpace(payload.Name)
	if name == "" {
		name = strings.TrimSpace(payload.Login)
	}
	email := strings.TrimSpace(payload.Email)
	if email == "" && payload.Login != "" && h == "github.com" {
		email = payload.Login + "@users.noreply.github.com"
	}
	return &GitIdentity{
		Username: strings.TrimSpace(payload.Login),
		Name:     name,
		Email:    email,
	}, nil
}

type gitlabForgeDriver struct{}

func (*gitlabForgeDriver) ID() ForgeKind            { return ForgeGitLab }
func (*gitlabForgeDriver) HTTPSGitUsername() string { return "oauth2" }
func (*gitlabForgeDriver) ChangeRequestLabel() string {
	return "Open MR"
}

func (*gitlabForgeDriver) BuildChangeRequestURL(webBaseURL, baseBranch, headBranch string) string {
	base := strings.TrimRight(strings.TrimSpace(webBaseURL), "/")
	if base == "" || baseBranch == "" || headBranch == "" || baseBranch == headBranch {
		return ""
	}
	q := url.Values{}
	q.Set("merge_request[source_branch]", headBranch)
	q.Set("merge_request[target_branch]", baseBranch)
	return fmt.Sprintf("%s/-/merge_requests/new?%s", base, q.Encode())
}

func (*gitlabForgeDriver) FetchUserIdentity(ctx context.Context, host, token string, guard *NetGuard) (*GitIdentity, error) {
	h := NormalizeCredentialHost(host)
	if h == "" || token == "" {
		return nil, nil
	}
	if guard != nil {
		if err := guard.ValidateHostPolicy(h); err != nil {
			return nil, err
		}
	}
	apiURL := fmt.Sprintf("https://%s/api/v4/user", formatHostForURL(h, ""))
	body, err := fetchForgeJSON(ctx, apiURL, map[string]string{
		"PRIVATE-TOKEN": token,
		"Accept":        "application/json",
		"User-Agent":    "Proof-Forest-VCS",
	}, guard, false)
	if err != nil {
		return nil, err
	}
	var payload struct {
		Username    string `json:"username"`
		Name        string `json:"name"`
		CommitEmail string `json:"commit_email"`
		PublicEmail string `json:"public_email"`
		Email       string `json:"email"`
	}
	if err := json.Unmarshal(body, &payload); err != nil {
		return nil, err
	}
	name := strings.TrimSpace(payload.Name)
	if name == "" {
		name = strings.TrimSpace(payload.Username)
	}
	email := firstNonBlank(payload.CommitEmail, payload.Email, payload.PublicEmail)
	if email == "" && payload.Username != "" {
		email = fmt.Sprintf("%s@noreply.%s", payload.Username, h)
	}
	return &GitIdentity{
		Username: strings.TrimSpace(payload.Username),
		Name:     name,
		Email:    email,
	}, nil
}

type genericForgeDriver struct{}

func (*genericForgeDriver) ID() ForgeKind                               { return ForgeGeneric }
func (*genericForgeDriver) HTTPSGitUsername() string                    { return "oauth2" }
func (*genericForgeDriver) ChangeRequestLabel() string                  { return "" }
func (*genericForgeDriver) BuildChangeRequestURL(_, _, _ string) string { return "" }
func (*genericForgeDriver) FetchUserIdentity(_ context.Context, _, _ string, _ *NetGuard) (*GitIdentity, error) {
	return nil, nil
}

func escapeBranchPath(branch string) string {
	segs := strings.Split(branch, "/")
	for i, s := range segs {
		segs[i] = url.PathEscape(s)
	}
	return strings.Join(segs, "/")
}

func firstNonBlank(vals ...string) string {
	for _, v := range vals {
		if t := strings.TrimSpace(v); t != "" {
			return t
		}
	}
	return ""
}

func fetchForgeJSON(ctx context.Context, targetURL string, headers map[string]string, guard *NetGuard, skipRestrictList bool) ([]byte, error) {
	reqCtx, cancel := context.WithTimeout(ctx, 5*time.Second)
	defer cancel()

	req, err := http.NewRequestWithContext(reqCtx, http.MethodGet, targetURL, nil)
	if err != nil {
		return nil, err
	}
	for k, v := range headers {
		req.Header.Set(k, v)
	}

	var transport http.RoundTripper
	if guard != nil {
		tr := &http.Transport{
			DialContext:       guard.DialValidated(skipRestrictList),
			DisableKeepAlives: true,
		}
		defer tr.CloseIdleConnections()
		transport = tr
	}

	client := &http.Client{
		Timeout:   5 * time.Second,
		Transport: transport,
		CheckRedirect: func(_ *http.Request, _ []*http.Request) error {
			return http.ErrUseLastResponse
		},
	}
	resp, err := client.Do(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()

	if resp.StatusCode == http.StatusUnauthorized || resp.StatusCode == http.StatusForbidden {
		return nil, ErrAuthFailed
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return nil, fmt.Errorf("provider API returned HTTP %d", resp.StatusCode)
	}
	return io.ReadAll(io.LimitReader(resp.Body, 256<<10))
}
