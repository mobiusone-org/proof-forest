// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"archive/zip"
	"bytes"
	"container/list"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"path"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/prover"
	"github.com/mobiusone-org/proof-forest/internal/vcs"
)

const (
	defaultGitHubArchiveBaseURL         = "https://codeload.github.com"
	defaultGitHubRefCacheTTL            = 2 * time.Minute
	defaultGitHubCommitCacheTTL         = 30 * time.Minute
	defaultGitHubArchiveMaxItems        = 32
	defaultGitHubArchiveMaxBytes        = 64 << 20 // 64 MiB compressed archive cache budget
	defaultGitHubDownloadMinCap         = 64 << 20 // Allow downloading >=64 MiB raw archive before subdir filtering
	defaultGitHubMaxConcurrentDownloads = 4        // Hard cap on concurrent cache-miss outbound ZIP downloads
	defaultGitHubKnownDigestsMax        = 1024
	maxGitHubMetaFileBytes              = 64 << 10 // 64 KiB cap for lakefile.toml / lakefile.lean inspection
	defaultGitHubFetchTimeout           = 30 * time.Second
)

var (
	ghOwnerRe         = regexp.MustCompile(`^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$`)
	ghRepoRe          = regexp.MustCompile(`^[A-Za-z0-9._-]{1,100}$`)
	ghHexCommitRe     = regexp.MustCompile(`^[0-9a-fA-F]{7,40}$`)
	ghFullHexCommitRe = regexp.MustCompile(`^[0-9a-fA-F]{40}$`)
	lakeTomlSrcDirRe  = regexp.MustCompile(`(?m)^\s*srcDir\s*=\s*"([^"\r\n]+)"`)
	lakeLeanSrcDirRe  = regexp.MustCompile(`(?m)\bsrcDir\s*:=\s*(?:⟨\s*)?"([^"\r\n]+)"`)
	leanSemverRe      = regexp.MustCompile(`(?:^|[^0-9.])v?(\d+)\.(\d+)\.(\d+)(?:-rc(\d+))?(?:$|[^0-9.])`)
)

// GitHubConfig customizes outbound public GitHub repository archive fetching, unauthenticated access policy, and caching on `Server`.
// When `AllowUnauthenticated` is nil, unauthenticated `?gh=` access defaults to `false` in `AUTH_MODE=proxy`
// (keeping external repository fetching restricted to signed-in internal users even when `AllowPublicPlayground`
// is enabled for shared internal derivations) and `true` in `AUTH_MODE=public`.
type GitHubConfig struct {
	ArchiveBaseURL       string
	Token                string
	AllowUnauthenticated *bool
	HTTPClient           *http.Client
	RefCacheTTL          time.Duration
	CommitCacheTTL       time.Duration
	MaxCachedRepos       int
	MaxCachedBytes       int64
	MaxKnownDigests      int
}

// WithGitHubConfig configures public GitHub repository snapshot fetching on `Server`.
func WithGitHubConfig(cfg GitHubConfig) ServerOption {
	return func(o *serverBuildOptions) {
		cp := cfg
		o.githubCfg = &cp
	}
}

// GitHubSnapshotMeta describes the resolved public GitHub repository origin attached to a read-only `WorkspaceSnapshot`.
type GitHubSnapshotMeta struct {
	Owner         string `json:"owner"`
	Repo          string `json:"repo"`
	Ref           string `json:"ref,omitempty"`
	Commit        string `json:"commit,omitempty"`
	Subdir        string `json:"subdir,omitempty"`
	SrcDir        string `json:"srcDir,omitempty"`
	LeanToolchain string `json:"leanToolchain,omitempty"`
	WebURL        string `json:"webUrl"`
	CloneURL      string `json:"cloneUrl"`
	CanonicalSpec string `json:"canonicalSpec"`
}

// GitHubRepoRequest holds the parsed and validated parameters for opening a public GitHub repository snapshot.
type GitHubRepoRequest struct {
	Owner string
	Repo  string
	Ref   string
	Dir   string
	File  string
}

func cleanRelativeSubdir(raw string) (string, error) {
	trimmed := strings.TrimSpace(strings.ReplaceAll(raw, "\\", "/"))
	trimmed = strings.Trim(trimmed, "/")
	if trimmed == "" || trimmed == "." {
		return "", nil
	}
	parts := strings.Split(trimmed, "/")
	out := make([]string, 0, len(parts))
	for _, seg := range parts {
		seg = strings.TrimSpace(seg)
		if seg == "" || seg == "." {
			continue
		}
		if seg == ".." || strings.HasPrefix(seg, ".") {
			return "", fmt.Errorf("invalid subdirectory path %q", raw)
		}
		for _, r := range seg {
			if r < 0x20 || r == 0x7f || r == ':' {
				return "", fmt.Errorf("invalid character in subdirectory path %q", raw)
			}
		}
		out = append(out, seg)
	}
	return strings.Join(out, "/"), nil
}

func validateGitHubRef(raw string) (string, error) {
	ref := strings.TrimSpace(raw)
	if ref == "" || strings.EqualFold(ref, "HEAD") {
		return "", nil
	}
	if ghHexCommitRe.MatchString(ref) {
		return strings.ToLower(ref), nil
	}
	valid, err := vcs.ValidateBranchName(ref)
	if err != nil {
		return "", fmt.Errorf("invalid Git reference %q", raw)
	}
	return valid, nil
}

// ParseGitHubRepoRequest parses flexible GitHub repository specifications including:
//   - `owner/repo`
//   - `owner/repo@ref`
//   - `https://github.com/owner/repo` (with or without `.git`)
//   - `https://github.com/owner/repo/tree/<ref>/<optional-subdir>`
//   - `https://github.com/owner/repo/blob/<ref>/<file-path>`
//
// Explicit `refOverride`, `dirOverride`, and `fileOverride` arguments take precedence when non-empty.
func ParseGitHubRepoRequest(rawSpec, refOverride, dirOverride, fileOverride string) (GitHubRepoRequest, error) {
	spec := strings.TrimSpace(rawSpec)
	if spec == "" {
		return GitHubRepoRequest{}, errors.New("GitHub repository (e.g. owner/repo) is required")
	}
	for _, r := range spec {
		if r <= 0x20 || r == 0x7f {
			return GitHubRepoRequest{}, errors.New("GitHub repository specification cannot contain spaces or control characters")
		}
	}

	var owner, repo, parsedRef, parsedDir, parsedFile string

	lowerSpec := strings.ToLower(spec)
	if strings.HasPrefix(lowerSpec, "https://") || strings.HasPrefix(lowerSpec, "http://") || strings.HasPrefix(lowerSpec, "github.com/") {
		urlInput := spec
		if strings.HasPrefix(lowerSpec, "github.com/") {
			urlInput = "https://" + spec
		}
		u, err := url.Parse(urlInput)
		if err != nil {
			return GitHubRepoRequest{}, errors.New("invalid GitHub URL")
		}
		if !strings.EqualFold(u.Hostname(), "github.com") && !strings.EqualFold(u.Hostname(), "www.github.com") {
			return GitHubRepoRequest{}, fmt.Errorf("only public github.com URLs are supported (got %q)", u.Hostname())
		}
		segs := strings.Split(strings.Trim(u.Path, "/"), "/")
		if len(segs) < 2 {
			return GitHubRepoRequest{}, errors.New("expected GitHub repository URL of the form https://github.com/owner/repo")
		}
		owner = segs[0]
		repo = strings.TrimSuffix(segs[1], ".git")
		if len(segs) >= 4 && (segs[2] == "tree" || segs[2] == "blob") {
			mode := segs[2]
			parsedRef = segs[3]
			rest := strings.Join(segs[4:], "/")
			if mode == "tree" && rest != "" {
				parsedDir = rest
			} else if mode == "blob" && rest != "" {
				parsedFile = rest
			}
		}
	} else {
		baseSpec := spec
		if atIdx := strings.IndexByte(spec, '@'); atIdx >= 0 {
			baseSpec = spec[:atIdx]
			parsedRef = spec[atIdx+1:]
		}
		baseSpec = strings.Trim(baseSpec, "/")
		segs := strings.Split(baseSpec, "/")
		if len(segs) != 2 {
			return GitHubRepoRequest{}, errors.New("expected GitHub repository in owner/repo[@ref] format")
		}
		owner = segs[0]
		repo = strings.TrimSuffix(segs[1], ".git")
	}

	if owner == "." || owner == ".." || !ghOwnerRe.MatchString(owner) {
		return GitHubRepoRequest{}, fmt.Errorf("invalid GitHub repository owner %q", owner)
	}
	if repo == "" || repo == "." || repo == ".." || !ghRepoRe.MatchString(repo) {
		return GitHubRepoRequest{}, fmt.Errorf("invalid GitHub repository name %q", repo)
	}

	if strings.TrimSpace(refOverride) != "" {
		parsedRef = refOverride
	}
	cleanRef, rErr := validateGitHubRef(parsedRef)
	if rErr != nil {
		return GitHubRepoRequest{}, rErr
	}

	if strings.TrimSpace(dirOverride) != "" {
		parsedDir = dirOverride
	}
	cleanDir, dErr := cleanRelativeSubdir(parsedDir)
	if dErr != nil {
		return GitHubRepoRequest{}, dErr
	}

	if strings.TrimSpace(fileOverride) != "" {
		parsedFile = fileOverride
	}
	var cleanFile string
	if strings.TrimSpace(parsedFile) != "" {
		normFile, fErr := prover.NormalizeSourceWorkspacePath(parsedFile)
		if fErr != nil {
			return GitHubRepoRequest{}, fErr
		}
		cleanFile = normFile
	}

	return GitHubRepoRequest{
		Owner: owner,
		Repo:  repo,
		Ref:   cleanRef,
		Dir:   cleanDir,
		File:  cleanFile,
	}, nil
}

// BuildCanonicalGitHubSpec formats the compact canonical `?gh=` value (`owner/repo` or `owner/repo@ref`).
func BuildCanonicalGitHubSpec(owner, repo, ref string) string {
	base := strings.TrimSpace(owner) + "/" + strings.TrimSpace(repo)
	if cleanRef := strings.TrimSpace(ref); cleanRef != "" && !strings.EqualFold(cleanRef, "HEAD") {
		return base + "@" + cleanRef
	}
	return base
}

type cachedGitHubArchive struct {
	key       string
	commit    string
	zipBytes  []byte
	expiresAt time.Time
}

type archiveFetchFlight struct {
	done     chan struct{}
	zipBytes []byte
	commit   string
	err      error

	// Guarded by `githubFetcher.mu` so singleflight join, last-waiter cancellation, and eviction are atomic.
	waiters  int
	canceled bool
	cancel   context.CancelFunc
}

type githubFetcher struct {
	cfg         GitHubConfig
	downloadSem chan struct{}

	mu           sync.Mutex
	archiveLRU   *list.List
	archiveByKey map[string]*list.Element
	curBytes     int64
	flights      map[string]*archiveFetchFlight

	digestMu      sync.RWMutex
	digestRing    [][32]byte
	digestRingPos int
	knownDigests  map[[32]byte]int
}

func newGitHubFetcher(opt *GitHubConfig) *githubFetcher {
	var cfg GitHubConfig
	if opt != nil {
		cfg = *opt
	}
	if strings.TrimSpace(cfg.ArchiveBaseURL) == "" {
		cfg.ArchiveBaseURL = defaultGitHubArchiveBaseURL
	}
	cfg.ArchiveBaseURL = strings.TrimRight(strings.TrimSpace(cfg.ArchiveBaseURL), "/")
	if cfg.RefCacheTTL <= 0 {
		cfg.RefCacheTTL = defaultGitHubRefCacheTTL
	}
	if cfg.CommitCacheTTL <= 0 {
		cfg.CommitCacheTTL = defaultGitHubCommitCacheTTL
	}
	if cfg.MaxCachedRepos <= 0 {
		cfg.MaxCachedRepos = defaultGitHubArchiveMaxItems
	}
	if cfg.MaxCachedBytes <= 0 {
		cfg.MaxCachedBytes = defaultGitHubArchiveMaxBytes
	}
	if cfg.MaxKnownDigests <= 0 {
		cfg.MaxKnownDigests = defaultGitHubKnownDigestsMax
	}
	return &githubFetcher{
		cfg:          cfg,
		downloadSem:  make(chan struct{}, defaultGitHubMaxConcurrentDownloads),
		archiveLRU:   list.New(),
		archiveByKey: make(map[string]*list.Element, cfg.MaxCachedRepos),
		flights:      make(map[string]*archiveFetchFlight),
		knownDigests: make(map[[32]byte]int, 128),
	}
}

func hashCleanSourceFileSet(overridePath, overrideCleanSrc string, files map[string]string) [32]byte {
	type fileDigest struct {
		path string
		sum  [32]byte
	}
	normTarget := ""
	if overridePath != "" {
		normTarget = overridePath
		if n, err := prover.NormalizeSourceWorkspacePath(overridePath); err == nil {
			normTarget = n
		}
	}
	items := make([]fileDigest, 0, len(files)+1)
	seenTarget := false
	for k, v := range files {
		nk := k
		if n, err := prover.NormalizeSourceWorkspacePath(k); err == nil {
			nk = n
		}
		src := prover.StripEmbeddedLayout(nk, v)
		if normTarget != "" && nk == normTarget {
			src = overrideCleanSrc
			seenTarget = true
		}
		items = append(items, fileDigest{
			path: nk,
			sum:  sha256.Sum256([]byte(src)),
		})
	}
	if !seenTarget && normTarget != "" {
		items = append(items, fileDigest{
			path: normTarget,
			sum:  sha256.Sum256([]byte(overrideCleanSrc)),
		})
	}
	sort.Slice(items, func(i, j int) bool { return items[i].path < items[j].path })
	h := sha256.New()
	for _, it := range items {
		_, _ = h.Write([]byte(it.path))
		_, _ = h.Write([]byte{0})
		_, _ = h.Write(it.sum[:])
	}
	var out [32]byte
	copy(out[:], h.Sum(nil))
	return out
}

func computeSnapshotFilesDigest(entries []WorkspaceFileEntry) [32]byte {
	return hashCleanSourceFileSet("", "", SourceMapFromEntries(entries))
}

func computeRequestFilesDigest(filename, cleanSource string, files map[string]string) [32]byte {
	return hashCleanSourceFileSet(filename, cleanSource, files)
}

func (gf *githubFetcher) recordImmutableDigest(sum [32]byte) {
	if gf == nil {
		return
	}
	gf.digestMu.Lock()
	defer gf.digestMu.Unlock()

	maxCap := gf.cfg.MaxKnownDigests
	if len(gf.digestRing) < maxCap {
		gf.digestRing = append(gf.digestRing, sum)
		gf.knownDigests[sum]++
		return
	}
	old := gf.digestRing[gf.digestRingPos]
	gf.digestRing[gf.digestRingPos] = sum
	gf.digestRingPos = (gf.digestRingPos + 1) % maxCap
	if cnt := gf.knownDigests[old]; cnt <= 1 {
		delete(gf.knownDigests, old)
	} else {
		gf.knownDigests[old] = cnt - 1
	}
	gf.knownDigests[sum]++
}

func (gf *githubFetcher) isImmutableDigest(sum [32]byte) bool {
	if gf == nil {
		return false
	}
	gf.digestMu.RLock()
	_, ok := gf.knownDigests[sum]
	gf.digestMu.RUnlock()
	return ok
}

func (s *Server) isKnownImmutableSnapshotFiles(filename, cleanReqSrc string, mergedFiles map[string]string) bool {
	if s == nil || s.github == nil {
		return false
	}
	return s.github.isImmutableDigest(computeRequestFilesDigest(filename, cleanReqSrc, mergedFiles))
}

func archiveCacheKey(owner, repo, ref string) string {
	effRef := ref
	if effRef == "" {
		effRef = "HEAD"
	}
	return strings.ToLower(owner) + "/" + strings.ToLower(repo) + "@" + effRef
}

func (gf *githubFetcher) lookupArchive(key string, now time.Time) ([]byte, string, bool) {
	gf.mu.Lock()
	defer gf.mu.Unlock()
	elem, ok := gf.archiveByKey[key]
	if !ok {
		return nil, "", false
	}
	ent := elem.Value.(cachedGitHubArchive)
	if now.After(ent.expiresAt) {
		gf.archiveLRU.Remove(elem)
		delete(gf.archiveByKey, key)
		gf.curBytes -= int64(len(ent.zipBytes))
		return nil, "", false
	}
	gf.archiveLRU.MoveToFront(elem)
	return ent.zipBytes, ent.commit, true
}

func (gf *githubFetcher) putArchive(key, commit string, zipBytes []byte, ttl time.Duration, now time.Time) {
	if len(zipBytes) == 0 || int64(len(zipBytes)) > gf.cfg.MaxCachedBytes {
		return
	}
	gf.mu.Lock()
	defer gf.mu.Unlock()

	entry := cachedGitHubArchive{
		key:       key,
		commit:    commit,
		zipBytes:  zipBytes,
		expiresAt: now.Add(ttl),
	}
	if elem, exists := gf.archiveByKey[key]; exists {
		prev := elem.Value.(cachedGitHubArchive)
		gf.curBytes -= int64(len(prev.zipBytes))
		elem.Value = entry
		gf.curBytes += int64(len(zipBytes))
		gf.archiveLRU.MoveToFront(elem)
	} else {
		elem := gf.archiveLRU.PushFront(entry)
		gf.archiveByKey[key] = elem
		gf.curBytes += int64(len(zipBytes))
	}

	for gf.archiveLRU.Len() > gf.cfg.MaxCachedRepos || (gf.curBytes > gf.cfg.MaxCachedBytes && gf.archiveLRU.Len() > 1) {
		back := gf.archiveLRU.Back()
		if back == nil {
			break
		}
		ev := gf.archiveLRU.Remove(back).(cachedGitHubArchive)
		delete(gf.archiveByKey, ev.key)
		gf.curBytes -= int64(len(ev.zipBytes))
	}
}

func extractCommitSHAFromZipOrHeaders(zipBytes []byte, resp *http.Response) string {
	if zr, err := zip.NewReader(bytes.NewReader(zipBytes), int64(len(zipBytes))); err == nil {
		comment := strings.TrimSpace(zr.Comment)
		if ghFullHexCommitRe.MatchString(comment) {
			return strings.ToLower(comment)
		}
		if len(zr.File) > 0 {
			first := strings.ReplaceAll(zr.File[0].Name, "\\", "/")
			if slash := strings.IndexByte(first, '/'); slash > 41 {
				top := first[:slash]
				cand := top[len(top)-40:]
				if top[len(top)-41] == '-' && ghFullHexCommitRe.MatchString(cand) {
					return strings.ToLower(cand)
				}
			}
		}
	}
	if resp != nil {
		etag := strings.Trim(strings.TrimPrefix(strings.TrimSpace(resp.Header.Get("ETag")), "W/"), `"`)
		if ghFullHexCommitRe.MatchString(etag) {
			return strings.ToLower(etag)
		}
	}
	return ""
}

func (gf *githubFetcher) fetchArchiveBytes(ctx context.Context, guard *vcs.NetGuard, owner, repo, ref string, maxDownloadBytes int64) ([]byte, string, error) {
	if guard != nil && gf.cfg.HTTPClient == nil && strings.EqualFold(gf.cfg.ArchiveBaseURL, defaultGitHubArchiveBaseURL) {
		if err := guard.ValidateHostPolicy("github.com"); err != nil {
			return nil, "", err
		}
	}

	now := time.Now()
	lookupKey := archiveCacheKey(owner, repo, ref)
	if data, commit, ok := gf.lookupArchive(lookupKey, now); ok {
		return data, commit, nil
	}

	gf.mu.Lock()
	fl, active := gf.flights[lookupKey]
	if active && fl.canceled {
		delete(gf.flights, lookupKey)
		active = false
	}
	if active {
		fl.waiters++
		gf.mu.Unlock()
	} else {
		flightBaseCtx, cancelFlight := context.WithCancel(context.WithoutCancel(ctx))
		fl = &archiveFetchFlight{
			done:    make(chan struct{}),
			waiters: 1,
			cancel:  cancelFlight,
		}
		gf.flights[lookupKey] = fl
		gf.mu.Unlock()

		go func() {
			defer func() {
				gf.mu.Lock()
				if gf.flights[lookupKey] == fl {
					delete(gf.flights, lookupKey)
				}
				gf.mu.Unlock()
				cancelFlight()
				close(fl.done)
			}()

			fetchCtx, cancel := context.WithTimeout(flightBaseCtx, defaultGitHubFetchTimeout)
			defer cancel()

			if gf.downloadSem != nil {
				select {
				case gf.downloadSem <- struct{}{}:
					defer func() { <-gf.downloadSem }()
				case <-fetchCtx.Done():
					fl.err = fetchCtx.Err()
					return
				}
			}

			if data, commit, ok := gf.lookupArchive(lookupKey, time.Now()); ok {
				fl.zipBytes = data
				fl.commit = commit
				return
			}

			effRef := ref
			if effRef == "" {
				effRef = "HEAD"
			}
			escapedSegments := strings.Split(effRef, "/")
			for i, seg := range escapedSegments {
				escapedSegments[i] = url.PathEscape(seg)
			}
			targetURL := fmt.Sprintf("%s/%s/%s/zip/%s",
				gf.cfg.ArchiveBaseURL,
				url.PathEscape(owner),
				url.PathEscape(repo),
				strings.Join(escapedSegments, "/"),
			)

			httpReq, err := http.NewRequestWithContext(fetchCtx, http.MethodGet, targetURL, nil)
			if err != nil {
				fl.err = err
				return
			}
			httpReq.Header.Set("User-Agent", "Proof-Forest-GitHub-Viewer")
			httpReq.Header.Set("Accept", "application/zip, application/octet-stream")
			if tok := strings.TrimSpace(gf.cfg.Token); tok != "" {
				httpReq.Header.Set("Authorization", "Bearer "+tok)
			}

			client := gf.cfg.HTTPClient
			var ownedTransport *http.Transport
			if client == nil {
				if guard != nil {
					ownedTransport = &http.Transport{
						DialContext:       guard.DialValidated(true),
						DisableKeepAlives: true,
					}
					client = &http.Client{
						Timeout:   defaultGitHubFetchTimeout,
						Transport: ownedTransport,
						CheckRedirect: func(nextReq *http.Request, via []*http.Request) error {
							if len(via) >= 3 {
								return errors.New("too many redirects from GitHub archive endpoint")
							}
							h := strings.ToLower(nextReq.URL.Hostname())
							if h != "codeload.github.com" && h != "github.com" {
								return fmt.Errorf("%w: unexpected redirect host %q", vcs.ErrDisallowedRemote, h)
							}
							return nil
						},
					}
				} else {
					client = &http.Client{Timeout: defaultGitHubFetchTimeout}
				}
			}
			if ownedTransport != nil {
				defer ownedTransport.CloseIdleConnections()
			}

			resp, doErr := client.Do(httpReq)
			if doErr != nil {
				fl.err = fmt.Errorf("failed to download GitHub archive: %w", doErr)
				return
			}
			defer resp.Body.Close()

			switch resp.StatusCode {
			case http.StatusOK:
			case http.StatusNotFound:
				if ref != "" {
					fl.err = &APIError{
						Status:  http.StatusNotFound,
						Code:    "github_not_found",
						Message: fmt.Sprintf("public GitHub repository %s/%s (ref %q) was not found", owner, repo, ref),
					}
				} else {
					fl.err = &APIError{
						Status:  http.StatusNotFound,
						Code:    "github_not_found",
						Message: fmt.Sprintf("public GitHub repository %s/%s was not found (private repositories require Clone Git with credentials)", owner, repo),
					}
				}
				return
			case http.StatusTooManyRequests, http.StatusForbidden:
				fl.err = &APIError{
					Status:     http.StatusBadGateway,
					Code:       "github_rate_limited",
					RetryAfter: 10,
					Message:    "GitHub archive download was rate-limited; please retry shortly",
				}
				return
			default:
				fl.err = &APIError{
					Status:  http.StatusBadGateway,
					Code:    "github_upstream_error",
					Message: fmt.Sprintf("GitHub archive endpoint returned HTTP %d", resp.StatusCode),
				}
				return
			}

			var zipBytes []byte
			var readErr error
			if maxDownloadBytes > 0 {
				zipBytes, readErr = io.ReadAll(io.LimitReader(resp.Body, maxDownloadBytes+1))
				if readErr == nil && int64(len(zipBytes)) > maxDownloadBytes {
					fl.err = fmt.Errorf("%w: GitHub repository archive exceeds %s download limit", ErrWorkspaceSizeLimit, formatByteLimitLabel(maxDownloadBytes))
					return
				}
			} else {
				zipBytes, readErr = io.ReadAll(resp.Body)
			}
			if readErr != nil {
				fl.err = fmt.Errorf("failed to read GitHub archive stream: %w", readErr)
				return
			}
			if len(zipBytes) == 0 {
				fl.err = errors.New("received empty archive from GitHub")
				return
			}

			commit := extractCommitSHAFromZipOrHeaders(zipBytes, resp)
			if ghFullHexCommitRe.MatchString(ref) && commit == "" {
				commit = strings.ToLower(ref)
			}

			storeNow := time.Now()
			ttl := gf.cfg.RefCacheTTL
			if ghFullHexCommitRe.MatchString(ref) {
				ttl = gf.cfg.CommitCacheTTL
			}
			gf.putArchive(lookupKey, commit, zipBytes, ttl, storeNow)
			if commit != "" {
				commitKey := archiveCacheKey(owner, repo, commit)
				if commitKey != lookupKey {
					gf.putArchive(commitKey, commit, zipBytes, gf.cfg.CommitCacheTTL, storeNow)
				}
			}

			fl.zipBytes = zipBytes
			fl.commit = commit
		}()
	}

	select {
	case <-fl.done:
		return fl.zipBytes, fl.commit, fl.err
	case <-ctx.Done():
		var cancelFn context.CancelFunc
		gf.mu.Lock()
		fl.waiters--
		if fl.waiters <= 0 && !fl.canceled {
			fl.canceled = true
			if gf.flights[lookupKey] == fl {
				delete(gf.flights, lookupKey)
			}
			cancelFn = fl.cancel
		}
		gf.mu.Unlock()
		if cancelFn != nil {
			cancelFn()
		}
		return nil, "", ctx.Err()
	}
}

func detectLakeSrcDir(lakeToml, lakeLean string) string {
	for _, match := range [][]string{
		lakeTomlSrcDirRe.FindStringSubmatch(lakeToml),
		lakeLeanSrcDirRe.FindStringSubmatch(lakeLean),
	} {
		if len(match) == 2 {
			if clean, err := cleanRelativeSubdir(match[1]); err == nil && clean != "" {
				return clean
			}
		}
	}
	return ""
}

type extractedGitHubRepo struct {
	Entries       []WorkspaceFileEntry
	EffectiveDir  string
	DetectedSrc   string
	LeanToolchain string
}

func extractScopedGitHubArchive(zipBytes []byte, subdir string, maxFiles int, maxBytes int64) (extractedGitHubRepo, error) {
	if maxFiles == 0 {
		maxFiles = maxZipEntries
	}
	if maxBytes == 0 {
		maxBytes = maxZipTotalBytes
	}

	zr, err := zip.NewReader(bytes.NewReader(zipBytes), int64(len(zipBytes)))
	if err != nil {
		return extractedGitHubRepo{}, fmt.Errorf("invalid GitHub zip archive: %w", err)
	}
	maxRawEntries := 16384
	if maxFiles < 0 {
		maxRawEntries = -1
	} else if scaled := maxFiles * 64; scaled > maxRawEntries {
		maxRawEntries = scaled
	}
	if maxRawEntries > 0 && len(zr.File) > maxRawEntries {
		return extractedGitHubRepo{}, fmt.Errorf("%w: GitHub archive contains too many raw entries (max %d)", ErrWorkspaceSizeLimit, maxRawEntries)
	}

	// Determine common single top-level wrapper folder (`<repo>-<sha>/`) emitted by GitHub archives.
	wrapperPrefix := ""
	for _, zf := range zr.File {
		name := strings.TrimLeft(strings.ReplaceAll(zf.Name, "\\", "/"), "/")
		if name == "" {
			continue
		}
		slash := strings.IndexByte(name, '/')
		if slash <= 0 {
			wrapperPrefix = ""
			break
		}
		cand := name[:slash+1]
		if wrapperPrefix == "" {
			wrapperPrefix = cand
		} else if wrapperPrefix != cand {
			wrapperPrefix = ""
			break
		}
	}

	readSmallMeta := func(zf *zip.File, limit int64) string {
		rc, oErr := zf.Open()
		if oErr != nil {
			return ""
		}
		defer rc.Close()
		b, _ := io.ReadAll(io.LimitReader(rc, limit))
		return strings.TrimSpace(string(b))
	}

	var rootLakeToml, rootLakeLean, rootLeanToolchain string
	for _, zf := range zr.File {
		if zf.FileInfo().IsDir() {
			continue
		}
		rel := strings.TrimPrefix(strings.TrimLeft(strings.ReplaceAll(zf.Name, "\\", "/"), "/"), wrapperPrefix)
		switch rel {
		case "lakefile.toml":
			rootLakeToml = readSmallMeta(zf, maxGitHubMetaFileBytes)
		case "lakefile.lean":
			rootLakeLean = readSmallMeta(zf, maxGitHubMetaFileBytes)
		case "lean-toolchain":
			rootLeanToolchain = readSmallMeta(zf, 256)
		}
	}
	rootDetectedSrc := detectLakeSrcDir(rootLakeToml, rootLakeLean)
	detectedSrc := rootDetectedSrc
	leanToolchain := rootLeanToolchain

	cleanSubdir, dErr := cleanRelativeSubdir(subdir)
	if dErr != nil {
		return extractedGitHubRepo{}, dErr
	}

	// Deterministically select a single directory prefix when `subdir` is requested so a repository
	// containing both `<subdir>/` and `<srcDir>/<subdir>/` never merges two distinct trees.
	selectedPrefix := ""
	if cleanSubdir != "" {
		primaryPfx := cleanSubdir + "/"
		altPfx := ""
		if rootDetectedSrc != "" && cleanSubdir != rootDetectedSrc && !strings.HasPrefix(cleanSubdir, rootDetectedSrc+"/") {
			altPfx = rootDetectedSrc + "/" + cleanSubdir + "/"
		}
		selectedPrefix = primaryPfx
		if altPfx != "" {
			hasPrimaryProof := false
			hasAltProof := false
			for _, zf := range zr.File {
				if zf.FileInfo().IsDir() {
					continue
				}
				rel := strings.TrimPrefix(strings.TrimLeft(strings.ReplaceAll(zf.Name, "\\", "/"), "/"), wrapperPrefix)
				if !prover.HasSupportedExtension(rel) {
					continue
				}
				if strings.HasPrefix(rel, primaryPfx) {
					hasPrimaryProof = true
					break
				}
				if strings.HasPrefix(rel, altPfx) {
					hasAltProof = true
				}
			}
			if !hasPrimaryProof && hasAltProof {
				selectedPrefix = altPfx
			}
		}
	}

	// In multi-project monorepos (e.g. `lean4-samples` with `?dir=NaturalNumbers`), inspect
	// `<selectedPrefix>lean-toolchain` and `<selectedPrefix>lakefile.{toml,lean}` as overrides.
	var subDetectedSrc string
	hasSubProjectMeta := false
	if selectedPrefix != "" {
		var subLakeToml, subLakeLean, subToolchain string
		for _, zf := range zr.File {
			if zf.FileInfo().IsDir() {
				continue
			}
			rel := strings.TrimPrefix(strings.TrimLeft(strings.ReplaceAll(zf.Name, "\\", "/"), "/"), wrapperPrefix)
			switch rel {
			case selectedPrefix + "lakefile.toml":
				subLakeToml = readSmallMeta(zf, maxGitHubMetaFileBytes)
				hasSubProjectMeta = true
			case selectedPrefix + "lakefile.lean":
				subLakeLean = readSmallMeta(zf, maxGitHubMetaFileBytes)
				hasSubProjectMeta = true
			case selectedPrefix + "lean-toolchain":
				subToolchain = readSmallMeta(zf, 256)
				hasSubProjectMeta = true
			}
		}
		if subToolchain != "" {
			leanToolchain = subToolchain
		}
		subDetectedSrc = detectLakeSrcDir(subLakeToml, subLakeLean)
	}

	var totalRead int64
	var rawFiles []RawUploadFile
	proofFileCount := 0

	for _, zf := range zr.File {
		if zf.FileInfo().IsDir() {
			continue
		}
		rel := strings.TrimPrefix(strings.TrimLeft(strings.ReplaceAll(zf.Name, "\\", "/"), "/"), wrapperPrefix)
		if rel == "" || strings.Contains(rel, "..") {
			if strings.Contains(rel, "..") {
				return extractedGitHubRepo{}, errors.New("unsafe relative path '..' rejected in GitHub archive")
			}
			continue
		}
		// Skip hidden paths and build directories (`.lake/`, `.git/`, `build/`, `node_modules/`).
		skip := false
		for _, seg := range strings.Split(rel, "/") {
			lowerSeg := strings.ToLower(seg)
			if strings.HasPrefix(seg, ".") || lowerSeg == "build" || lowerSeg == "node_modules" || lowerSeg == "lake-packages" {
				skip = true
				break
			}
		}
		if skip {
			continue
		}

		if selectedPrefix != "" && !strings.HasPrefix(rel, selectedPrefix) {
			continue
		}

		lower := strings.ToLower(rel)
		isProof := prover.HasSupportedExtension(rel)
		if !isProof && !strings.HasSuffix(lower, SidecarExt) {
			continue
		}
		if isProof {
			proofFileCount++
			if maxFiles > 0 && proofFileCount > maxFiles {
				scopeHint := "narrow the scope with a subdirectory (e.g. ?gh=owner/repo&dir=Subfolder) or increase PROOF_FOREST_MAX_WORKSPACE_FILES on self-hosted servers"
				if cleanSubdir != "" {
					scopeHint = "choose a narrower subdirectory or increase PROOF_FOREST_MAX_WORKSPACE_FILES on self-hosted servers"
				}
				return extractedGitHubRepo{}, fmt.Errorf("%w: repository scope exceeds maximum of %d proof files (%s)", ErrWorkspaceSizeLimit, maxFiles, scopeHint)
			}
		}

		rc, openErr := zf.Open()
		if openErr != nil {
			return extractedGitHubRepo{}, openErr
		}
		var data []byte
		var readErr error
		if maxBytes > 0 {
			remain := maxBytes - totalRead + 1
			data, readErr = io.ReadAll(io.LimitReader(rc, remain))
		} else {
			data, readErr = io.ReadAll(rc)
		}
		_ = rc.Close()
		if readErr != nil {
			return extractedGitHubRepo{}, readErr
		}
		totalRead += int64(len(data))
		if maxBytes > 0 && totalRead > maxBytes {
			return extractedGitHubRepo{}, fmt.Errorf("%w: proof sources in repository scope exceed %s limit", ErrWorkspaceSizeLimit, formatByteLimitLabel(maxBytes))
		}

		rawFiles = append(rawFiles, RawUploadFile{
			Path:    rel,
			Content: string(data),
		})
	}

	if len(rawFiles) == 0 {
		if cleanSubdir != "" {
			return extractedGitHubRepo{}, &APIError{
				Status:  http.StatusNotFound,
				Code:    "github_no_proof_files",
				Message: fmt.Sprintf("no supported proof files (.lean, .v, .thy) found under subdirectory %q", cleanSubdir),
			}
		}
		return extractedGitHubRepo{}, &APIError{
			Status:  http.StatusUnprocessableEntity,
			Code:    "github_no_proof_files",
			Message: "repository does not contain any supported proof files (.lean, .v, .thy)",
		}
	}

	if hasSubProjectMeta && selectedPrefix != "" {
		// Scoped subdirectory is an independent Lake subproject root (e.g. `NaturalNumbers/` or `SubSrcProject/`),
		// so strip the subproject directory prefix directly before applying its own `srcDir` (if any).
		detectedSrc = subDetectedSrc
		for i := range rawFiles {
			rawFiles[i].Path = strings.TrimPrefix(rawFiles[i].Path, selectedPrefix)
		}
	} else {
		// 1. Strip Lake `srcDir` prefix (e.g. `src/`) so workspace-relative paths align with Lean module imports.
		rawFiles = stripUnreferencedSrcDirPrefix(rawFiles, detectedSrc)

		// 2. When `cleanSubdir` was requested, strip any remaining leading subdir segments that are NOT used
		// as module import prefixes (e.g. `dir=examples` where `examples/TypeSafety/Preservation.lean` imports `TypeSafety.Syntax`),
		// while keeping segments that ARE imported (e.g. `dir=MyLib/Core` where files `import MyLib.Core.Basic`).
		if cleanSubdir != "" {
			remSubdir := cleanSubdir
			if detectedSrc != "" && strings.HasPrefix(remSubdir, detectedSrc+"/") {
				remSubdir = strings.TrimPrefix(remSubdir, detectedSrc+"/")
			} else if remSubdir == detectedSrc {
				remSubdir = ""
			}
			for remSubdir != "" {
				segs := strings.SplitN(remSubdir, "/", 2)
				head := segs[0]
				headPfx := head + "/"
				allHaveHead := true
				refsHead := false
				for _, rf := range rawFiles {
					if !strings.HasPrefix(rf.Path, headPfx) {
						allHaveHead = false
						break
					}
					if prover.SourceReferencesRootModule(rf.Path, rf.Content, head) {
						refsHead = true
						break
					}
				}
				if !allHaveHead || refsHead {
					break
				}
				for i := range rawFiles {
					rawFiles[i].Path = strings.TrimPrefix(rawFiles[i].Path, headPfx)
				}
				if len(segs) == 2 {
					remSubdir = segs[1]
				} else {
					remSubdir = ""
				}
			}
		}
	}

	// 3. When a scoped subdirectory defines its own `lakefile` `srcDir` (e.g. `Subproj/lakefile.toml`
	// with `srcDir = "src"`), strip that nested `srcDir` prefix after removing `selectedPrefix`.
	if subDetectedSrc != "" {
		detectedSrc = subDetectedSrc
		rawFiles = stripUnreferencedSrcDirPrefix(rawFiles, subDetectedSrc)
	}

	_, entries, pErr := PairRawUploadFilesWithOptions(rawFiles, false)
	if pErr != nil {
		return extractedGitHubRepo{}, pErr
	}

	effDir := cleanSubdir
	if selectedPrefix != "" {
		effDir = strings.TrimSuffix(selectedPrefix, "/")
	}
	return extractedGitHubRepo{
		Entries:       entries,
		EffectiveDir:  effDir,
		DetectedSrc:   detectedSrc,
		LeanToolchain: leanToolchain,
	}, nil
}

var (
	leanMathlibEcosystemRoots = map[string]bool{
		"Mathlib":          true,
		"Batteries":        true,
		"Aesop":            true,
		"Qq":               true,
		"ProofWidgets":     true,
		"Plausible":        true,
		"ImportGraph":      true,
		"LeanSearchClient": true,
	}
	leanFullModeRoots = map[string]bool{
		"Lean": true,
		"Lake": true,
	}
	leanHeaderStopTokens = map[string]bool{
		"theorem": true, "lemma": true, "def": true, "abbrev": true, "example": true,
		"structure": true, "inductive": true, "class": true, "instance": true,
		"axiom": true, "opaque": true, "namespace": true, "section": true, "end": true,
		"open": true, "variable": true, "variables": true, "universe": true, "universes": true,
		"mutual": true, "private": true, "protected": true, "noncomputable": true,
		"partial": true, "unsafe": true, "scoped": true, "local": true,
		"set_option": true, "attribute": true, "export": true, "deriving": true,
		"notation": true, "infix": true, "infixl": true, "infixr": true, "prefix": true, "postfix": true,
		"macro": true, "macro_rules": true, "syntax": true, "elab": true, "elab_rules": true,
		"run_cmd": true, "run_elab": true, "initialize": true, "builtin_initialize": true,
	}
)

func extractLeanToolchainVersionTag(raw string) string {
	s := strings.TrimSpace(raw)
	if s == "" {
		return ""
	}
	if colon := strings.LastIndexByte(s, ':'); colon >= 0 {
		s = s[colon+1:]
	}
	s = strings.TrimPrefix(strings.TrimSpace(s), "v")
	return s
}

func scanLeanImportHeaderModules(source string) []string {
	stripped := prover.StripCommentsForScan("Scratchpad.lean", source)
	fields := strings.Fields(stripped)
	var modules []string
	seen := map[string]bool{}
	pos := 0
	for pos < len(fields) {
		for pos < len(fields) {
			tok := fields[pos]
			if tok == "module" || tok == "prelude" || tok == "public" || tok == "meta" {
				pos++
				continue
			}
			break
		}
		if pos >= len(fields) || fields[pos] != "import" {
			break
		}
		pos++ // consume "import"
		if pos < len(fields) && fields[pos] == "all" {
			pos++
		}
		reachedBody := false
		for pos < len(fields) {
			tok := fields[pos]
			if tok == "import" || tok == "public" || tok == "meta" || tok == "prelude" || tok == "module" {
				break
			}
			if leanHeaderStopTokens[tok] || strings.HasPrefix(tok, "\"") || strings.ContainsAny(tok, "#@:()[]{}=;") {
				reachedBody = true
				break
			}
			if tok != "" && !seen[tok] {
				seen[tok] = true
				modules = append(modules, tok)
			}
			pos++
		}
		if reachedBody {
			break
		}
	}
	return modules
}

func scanLeanImportHeaderRoots(source string) []string {
	var roots []string
	seen := map[string]bool{}
	for _, mod := range scanLeanImportHeaderModules(source) {
		root := mod
		if dot := strings.IndexByte(mod, '.'); dot >= 0 {
			root = mod[:dot]
		}
		if root != "" && !seen[root] {
			seen[root] = true
			roots = append(roots, root)
		}
	}
	return roots
}

func leanWorkspacePathToModuleName(relPath string) string {
	s := strings.TrimSpace(strings.ReplaceAll(relPath, "\\", "/"))
	s = strings.TrimLeft(s, "/")
	if strings.HasSuffix(strings.ToLower(s), ".lean") {
		s = s[:len(s)-len(".lean")]
	}
	segs := strings.Split(s, "/")
	out := make([]string, 0, len(segs))
	for _, seg := range segs {
		seg = strings.TrimSpace(seg)
		if seg != "" && seg != "." {
			out = append(out, seg)
		}
	}
	if len(out) == 0 {
		return "Scratchpad"
	}
	return strings.Join(out, ".")
}

func detectTransitiveLeanExternalRoots(targetPath, targetSource string, wsFiles map[string]string) (mathlibRoot, fullRoot string) {
	modToSrc := make(map[string]string, len(wsFiles)+1)
	for relPath, src := range wsFiles {
		if prover.LanguageForFilename(relPath).ID != "lean4" {
			continue
		}
		if mod := leanWorkspacePathToModuleName(relPath); mod != "" {
			modToSrc[mod] = src
		}
	}
	startMod := leanWorkspacePathToModuleName(targetPath)
	if startMod == "" {
		startMod = "__target__"
	}
	modToSrc[startMod] = targetSource

	visited := map[string]bool{startMod: true}
	queue := []string{startMod}
	for len(queue) > 0 {
		curMod := queue[0]
		queue = queue[1:]
		for _, impMod := range scanLeanImportHeaderModules(modToSrc[curMod]) {
			if _, isLocal := modToSrc[impMod]; isLocal {
				if !visited[impMod] {
					visited[impMod] = true
					queue = append(queue, impMod)
				}
				continue
			}
			root := impMod
			if dot := strings.IndexByte(impMod, '.'); dot >= 0 {
				root = impMod[:dot]
			}
			if leanMathlibEcosystemRoots[root] {
				if mathlibRoot == "" || root == "Mathlib" {
					mathlibRoot = root
				}
			} else if leanFullModeRoots[root] && fullRoot == "" {
				fullRoot = root
			}
		}
	}
	return mathlibRoot, fullRoot
}

func (s *Server) proofOnlySkipReasonForLeanFile(
	ctx context.Context,
	r *http.Request,
	p Principal,
	resolvedEnv prover.EnvironmentInfo,
	leanToolchain string,
	targetPath string,
	cleanSrc string,
	wsFiles map[string]string,
) string {
	if s == nil || s.registry == nil {
		return ""
	}
	if resolvedEnv.ExecutionPolicy == prover.PolicyUnrestricted {
		return ""
	}
	if prover.LanguageForFilename(targetPath).ID != "lean4" {
		return ""
	}
	mathlibRoot, fullRoot := detectTransitiveLeanExternalRoots(targetPath, cleanSrc, wsFiles)
	if mathlibRoot == "" && fullRoot == "" {
		return ""
	}

	regSnap := s.registry.Snapshot(ctx)
	envs, _, _ := s.catalogForPrincipal(r, p, regSnap)
	ver := extractLeanToolchainVersionTag(leanToolchain)

	restrictionReason := func(env prover.EnvironmentInfo) string {
		if msg := strings.TrimSpace(env.RestrictionMessage); msg != "" {
			return msg
		}
		if !p.Authenticated {
			return fmt.Sprintf("Sign in to use %s.", env.QualifiedDisplayName())
		}
		return fmt.Sprintf("%s is restricted for this session.", env.QualifiedDisplayName())
	}

	if mathlibRoot != "" {
		var restrictedMathlib []prover.EnvironmentInfo
		anyAvailableMathlib := false
		for _, env := range envs {
			if !env.Available || !isMathlibEnvironmentInfo(env) {
				continue
			}
			anyAvailableMathlib = true
			if env.Restricted {
				restrictedMathlib = append(restrictedMathlib, env)
			}
		}
		if chosen, _, ok := pickClosestLeanEnv(restrictedMathlib, ver, func(prover.EnvironmentInfo) bool { return true }); ok {
			return restrictionReason(chosen)
		}
		if !anyAvailableMathlib {
			return fmt.Sprintf("import %s requires a Mathlib prover environment, which is not available on this server.", mathlibRoot)
		}
		return ""
	}

	var restrictedFull []prover.EnvironmentInfo
	anyAvailableFull := false
	for _, env := range envs {
		if !env.Available || env.ExecutionPolicy != prover.PolicyUnrestricted {
			continue
		}
		anyAvailableFull = true
		if env.Restricted {
			restrictedFull = append(restrictedFull, env)
		}
	}
	isPureFull := func(e prover.EnvironmentInfo) bool { return !isMathlibEnvironmentInfo(e) }
	if chosen, _, ok := pickClosestLeanEnv(restrictedFull, ver, isPureFull); ok {
		return restrictionReason(chosen)
	}
	if chosen, _, ok := pickClosestLeanEnv(restrictedFull, ver, func(prover.EnvironmentInfo) bool { return true }); ok {
		return restrictionReason(chosen)
	}
	if !anyAvailableFull {
		return fmt.Sprintf("import %s requires an unrestricted Full prover environment, which is not available on this server.", fullRoot)
	}
	return ""
}

func sourceHasProofDeclaration(filename, source string) bool {
	if strings.TrimSpace(source) == "" {
		return false
	}
	spec := prover.LanguageForFilename(filename)
	stripped := prover.StripCommentsForScan(filename, source)
	fields := strings.Fields(stripped)
	switch spec.ID {
	case "lean4":
		for _, tok := range fields {
			switch tok {
			case "theorem", "lemma", "example":
				return true
			}
		}
	case "rocq":
		for _, tok := range fields {
			switch tok {
			case "Theorem", "Lemma", "Proposition", "Corollary", "Fact", "Remark", "Example", "Goal":
				return true
			}
		}
	case "isabelle":
		for _, tok := range fields {
			switch tok {
			case "theorem", "lemma", "corollary", "proposition", "schematic_goal":
				return true
			}
		}
	}
	return false
}

type parsedLeanSemver struct {
	tag   string
	coord int64
}

func parseLeanSemver(raw string) (parsedLeanSemver, bool) {
	m := leanSemverRe.FindStringSubmatch(raw)
	if len(m) < 4 {
		return parsedLeanSemver{}, false
	}
	maj, err1 := strconv.Atoi(m[1])
	min, err2 := strconv.Atoi(m[2])
	pat, err3 := strconv.Atoi(m[3])
	if err1 != nil || err2 != nil || err3 != nil {
		return parsedLeanSemver{}, false
	}
	rc := 0
	tag := fmt.Sprintf("%d.%d.%d", maj, min, pat)
	if len(m) >= 5 && m[4] != "" {
		if n, err := strconv.Atoi(m[4]); err == nil && n > 0 {
			rc = n
			tag = fmt.Sprintf("%s-rc%d", tag, rc)
		}
	}
	rcOff := int64(100)
	if rc > 0 {
		if rc > 99 {
			rcOff = 99
		} else {
			rcOff = int64(rc)
		}
	}
	coord := ((int64(maj)*1000+int64(min))*1000+int64(pat))*100 + rcOff
	return parsedLeanSemver{tag: tag, coord: coord}, true
}

func extractEnvLeanSemver(env prover.EnvironmentInfo) (parsedLeanSemver, bool) {
	for _, field := range []string{env.EngineVersion, env.DisplayName, env.ID} {
		if sv, ok := parseLeanSemver(field); ok {
			return sv, true
		}
	}
	return parsedLeanSemver{}, false
}

func isMathlibEnvironmentInfo(env prover.EnvironmentInfo) bool {
	return env.VariantLabel() == "Mathlib"
}

func envMatchesLeanVersion(env prover.EnvironmentInfo, ver string) bool {
	if ver == "" {
		return false
	}
	if wantSem, ok := parseLeanSemver(ver); ok {
		if gotSem, gOk := extractEnvLeanSemver(env); gOk {
			return gotSem.tag == wantSem.tag
		}
		return false
	}
	return strings.Contains(env.EngineVersion, ver) ||
		strings.Contains(env.DisplayName, ver) ||
		strings.Contains(env.ID, ver)
}

func pickClosestLeanEnv(
	pool []prover.EnvironmentInfo,
	ver string,
	pred func(prover.EnvironmentInfo) bool,
) (prover.EnvironmentInfo, bool, bool) {
	var cands []prover.EnvironmentInfo
	for _, env := range pool {
		if pred(env) {
			cands = append(cands, env)
		}
	}
	if len(cands) == 0 {
		return prover.EnvironmentInfo{}, false, false
	}
	if ver == "" {
		return cands[0], false, true
	}
	for _, env := range cands {
		if envMatchesLeanVersion(env, ver) {
			return env, true, true
		}
	}
	wantSem, ok := parseLeanSemver(ver)
	if !ok {
		return cands[0], false, true
	}
	var (
		best      prover.EnvironmentInfo
		bestFound bool
		bestDist  int64
		bestNewer bool
	)
	for _, env := range cands {
		gotSem, gOk := extractEnvLeanSemver(env)
		if !gOk {
			continue
		}
		diff := gotSem.coord - wantSem.coord
		newer := diff >= 0
		if diff < 0 {
			diff = -diff
		}
		if !bestFound || diff < bestDist || (diff == bestDist && newer && !bestNewer) {
			best = env
			bestFound = true
			bestDist = diff
			bestNewer = newer
		}
	}
	if bestFound {
		return best, false, true
	}
	return cands[0], false, true
}

// matchEnvironmentForWorkspace selects the most suitable available prover environment for an
// imported, cloned, or GitHub-fetched workspace based on source language, external library imports
// (e.g. `import Mathlib.*`, `import Lean.*`), and `lean-toolchain` version (falling back to the
// SemVer-closest available prover when the exact toolchain is not provisioned), returning a concise
// human-readable `autoReason` whenever the selection differs from the default or uses a fallback version.
func (s *Server) matchEnvironmentForWorkspace(
	ctx context.Context,
	p Principal,
	leanToolchain string,
	activeFile string,
	entries []WorkspaceFileEntry,
) (string, string) {
	if s == nil || s.registry == nil || len(entries) == 0 {
		return "", ""
	}
	samplePath := activeFile
	if strings.TrimSpace(samplePath) == "" {
		samplePath = entries[0].Path
	}
	langSpec := prover.LanguageForFilename(samplePath)
	regSnap := s.registry.Snapshot(ctx)
	r := requestFromContext(ctx)
	envs, defaultEnvID, _ := s.catalogForPrincipal(r, p, regSnap)

	var selectable []prover.EnvironmentInfo
	for _, env := range envs {
		if !env.Available || env.Restricted || !strings.EqualFold(env.Language, langSpec.ID) {
			continue
		}
		selectable = append(selectable, env)
	}
	if len(selectable) == 0 {
		return "", ""
	}

	reasonIfSwitched := func(chosenID, reason string, isVersionFallback bool) (string, string) {
		if chosenID == "" {
			return "", ""
		}
		if !isVersionFallback {
			if defaultEnvID != "" && chosenID == defaultEnvID {
				return chosenID, ""
			}
			if defaultEnvID == "" && len(selectable) <= 1 {
				return chosenID, ""
			}
		}
		return chosenID, reason
	}

	if langSpec.ID != "lean4" {
		chosen := selectable[0]
		return reasonIfSwitched(chosen.ID, langSpec.DisplayName+" source files", false)
	}

	var mathlibRoot, fullRoot string
	for _, ent := range entries {
		if prover.LanguageForFilename(ent.Path).ID != "lean4" {
			continue
		}
		for _, root := range scanLeanImportHeaderRoots(ent.Source) {
			if leanMathlibEcosystemRoots[root] {
				if mathlibRoot == "" || root == "Mathlib" {
					mathlibRoot = root
				}
			} else if leanFullModeRoots[root] && fullRoot == "" {
				fullRoot = root
			}
		}
	}

	ver := extractLeanToolchainVersionTag(leanToolchain)
	finishLeanChoice := func(chosen prover.EnvironmentInfo, importPrefix string, exactVer bool) (string, string) {
		if ver == "" {
			return reasonIfSwitched(chosen.ID, importPrefix, false)
		}
		if exactVer {
			if importPrefix != "" {
				return reasonIfSwitched(chosen.ID, fmt.Sprintf("%s · Lean %s", importPrefix, ver), false)
			}
			return reasonIfSwitched(chosen.ID, "lean-toolchain v"+ver, false)
		}
		fallbackDesc := "lean-toolchain v" + ver
		if chosenSem, ok := extractEnvLeanSemver(chosen); ok && chosenSem.tag != "" && chosenSem.tag != ver {
			fallbackDesc = fmt.Sprintf("lean-toolchain v%s → %s", ver, chosenSem.tag)
		}
		if importPrefix != "" {
			return reasonIfSwitched(chosen.ID, importPrefix+" · "+fallbackDesc, true)
		}
		return reasonIfSwitched(chosen.ID, fallbackDesc, true)
	}

	pickTiered := func(preds ...func(prover.EnvironmentInfo) bool) (prover.EnvironmentInfo, bool, bool) {
		if ver != "" {
			for _, pred := range preds {
				for _, env := range selectable {
					if pred(env) && envMatchesLeanVersion(env, ver) {
						return env, true, true
					}
				}
			}
		}
		for _, pred := range preds {
			if env, exact, ok := pickClosestLeanEnv(selectable, ver, pred); ok {
				return env, exact, true
			}
		}
		return prover.EnvironmentInfo{}, false, false
	}

	if mathlibRoot != "" {
		if env, exact, ok := pickClosestLeanEnv(selectable, ver, isMathlibEnvironmentInfo); ok {
			return finishLeanChoice(env, "import "+mathlibRoot, exact)
		}
	}

	if fullRoot != "" {
		isPureFull := func(e prover.EnvironmentInfo) bool {
			return e.ExecutionPolicy == prover.PolicyUnrestricted && !isMathlibEnvironmentInfo(e)
		}
		isAnyUnrestricted := func(e prover.EnvironmentInfo) bool {
			return e.ExecutionPolicy == prover.PolicyUnrestricted
		}
		if env, exact, ok := pickTiered(isPureFull, isAnyUnrestricted); ok {
			return finishLeanChoice(env, "import "+fullRoot, exact)
		}
	}

	if ver != "" {
		isProofOnly := func(e prover.EnvironmentInfo) bool {
			return e.ExecutionPolicy != prover.PolicyUnrestricted
		}
		isAny := func(prover.EnvironmentInfo) bool { return true }
		if env, exact, ok := pickTiered(isProofOnly, isAny); ok {
			return finishLeanChoice(env, "", exact)
		}
	}

	return "", ""
}

func pickInitialActiveEntryFromPool(pool []WorkspaceFileEntry) string {
	for _, cand := range []string{"Main.lean", "Basic.lean", "Main.v", "Main.thy"} {
		for _, ent := range pool {
			if strings.EqualFold(ent.Path, cand) {
				return ent.Path
			}
		}
	}
	// Prefer top-level root module `<Pkg>.lean` when it belongs to `pool`.
	for _, ent := range pool {
		if !strings.Contains(ent.Path, "/") {
			return ent.Path
		}
	}
	for _, ent := range pool {
		base := path.Base(ent.Path)
		if strings.EqualFold(base, "Basic.lean") || strings.EqualFold(base, "Main.lean") {
			return ent.Path
		}
	}
	return pool[0].Path
}

func stripUnreferencedSrcDirPrefix(rawFiles []RawUploadFile, srcDir string) []RawUploadFile {
	if srcDir == "" || len(rawFiles) == 0 {
		return rawFiles
	}
	srcPfx := srcDir + "/"
	topSrcSeg := strings.SplitN(srcDir, "/", 2)[0]
	for _, rf := range rawFiles {
		if !strings.HasPrefix(rf.Path, srcPfx) {
			return rawFiles
		}
		if prover.SourceReferencesRootModule(rf.Path, rf.Content, topSrcSeg) {
			return rawFiles
		}
	}
	for i := range rawFiles {
		rawFiles[i].Path = strings.TrimPrefix(rawFiles[i].Path, srcPfx)
	}
	return rawFiles
}

func chooseInitialActiveFile(preferred string, entries []WorkspaceFileEntry) string {
	if len(entries) == 0 {
		return ""
	}
	if resolved := resolveImportedActivePath(preferred, entries); resolved != "" {
		return resolved
	}
	// Prefer files that actually declare at least one proof (`theorem`, `lemma`, `example`, etc.)
	// over pure `import`-only umbrella/index files (such as `MyPkg.lean` or `AdditionWorld.lean`).
	proofEntries := make([]WorkspaceFileEntry, 0, len(entries))
	for _, ent := range entries {
		if sourceHasProofDeclaration(ent.Path, ent.Source) {
			proofEntries = append(proofEntries, ent)
		}
	}
	if len(proofEntries) > 0 {
		return pickInitialActiveEntryFromPool(proofEntries)
	}
	return pickInitialActiveEntryFromPool(entries)
}

func (gf *githubFetcher) usesDefaultGitHubHost() bool {
	return gf != nil && gf.cfg.HTTPClient == nil && strings.EqualFold(gf.cfg.ArchiveBaseURL, defaultGitHubArchiveBaseURL)
}

func (s *Server) allowUnauthenticatedGitHub() bool {
	if s == nil || s.github == nil {
		return false
	}
	if s.github.cfg.AllowUnauthenticated != nil {
		return *s.github.cfg.AllowUnauthenticated
	}
	if s.auth != nil && s.auth.Mode() == AuthModeProxy {
		return false
	}
	return true
}

func (s *Server) canOpenGitHubSnapshot(p Principal) bool {
	if s == nil || s.github == nil || !p.CanExecute {
		return false
	}
	if !p.Authenticated && !s.allowUnauthenticatedGitHub() {
		return false
	}
	if s.vcsEngine != nil && s.vcsEngine.Guard != nil && s.github.usesDefaultGitHubHost() {
		if err := s.vcsEngine.Guard.ValidateHostPolicy("github.com"); err != nil {
			return false
		}
	}
	return true
}

func (s *Server) handleGitHubSnapshot(w http.ResponseWriter, r *http.Request) {
	if s.github == nil {
		writeError(w, http.StatusServiceUnavailable, "GitHub snapshot viewer is not configured")
		return
	}
	s.syncDynamicWorkerBlockedHosts()
	p := principalFromContext(r.Context())
	if !p.Authenticated && !s.allowUnauthenticatedGitHub() {
		apiErr := &APIError{
			Status:  http.StatusUnauthorized,
			Code:    "github_auth_required",
			Message: "Sign in is required to open external GitHub repositories on this server.",
		}
		if s.auth != nil && s.auth.Mode() == AuthModeProxy {
			if ep, ok := s.auth.(AuthEndpointProvider); ok && ep.LoginURL() != "" {
				apiErr.ActionLabel = "Sign in"
				apiErr.ActionURL = ep.LoginURL()
			}
		}
		writeStructuredAPIError(w, apiErr)
		return
	}
	q := r.URL.Query()

	rawSpec := strings.TrimSpace(q.Get("repo"))
	if rawSpec == "" {
		rawSpec = strings.TrimSpace(q.Get("gh"))
	}
	ghReq, err := ParseGitHubRepoRequest(rawSpec, q.Get("ref"), q.Get("dir"), q.Get("file"))
	if err != nil {
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}
	if !p.Authenticated {
		releaseSlot, ok := s.acquireUnauthGitHubSnapshotSlot(w, r)
		if !ok {
			return
		}
		defer releaseSlot()
	}

	maxFiles, maxBytes := s.effectiveWorkspaceLimits()
	var maxDownloadBytes int64 = -1
	if maxBytes > 0 {
		maxDownloadBytes = maxBytes * 2
		if maxDownloadBytes < defaultGitHubDownloadMinCap {
			maxDownloadBytes = defaultGitHubDownloadMinCap
		}
	}

	var guard *vcs.NetGuard
	if s.vcsEngine != nil {
		guard = s.vcsEngine.Guard
	}
	zipBytes, commitSHA, fErr := s.github.fetchArchiveBytes(r.Context(), guard, ghReq.Owner, ghReq.Repo, ghReq.Ref, maxDownloadBytes)
	if fErr != nil {
		if errors.Is(fErr, vcs.ErrDisallowedRemote) {
			writeVCSError(w, fErr)
			return
		}
		writeStoreError(w, fErr)
		return
	}

	extracted, eErr := extractScopedGitHubArchive(zipBytes, ghReq.Dir, maxFiles, maxBytes)
	if eErr != nil {
		writeStoreError(w, eErr)
		return
	}

	// Register this commit scope's file-set digest as an authentic immutable snapshot so subsequent
	// file switches across users populate the shared `immutableCache` without allowing client spoofing.
	s.github.recordImmutableDigest(computeSnapshotFilesDigest(extracted.Entries))

	activeFile := chooseInitialActiveFile(ghReq.File, extracted.Entries)
	matchedEnvID, autoEnvReason := s.matchEnvironmentForWorkspace(r.Context(), p, extracted.LeanToolchain, activeFile, extracted.Entries)

	title := ghReq.Owner + "/" + ghReq.Repo
	if ghReq.Dir != "" {
		title += " · " + ghReq.Dir
	}
	webBase := fmt.Sprintf("https://github.com/%s/%s", ghReq.Owner, ghReq.Repo)
	webURL := webBase
	switch {
	case ghReq.Ref != "" && extracted.EffectiveDir != "":
		webURL = fmt.Sprintf("%s/tree/%s/%s", webBase, ghReq.Ref, extracted.EffectiveDir)
	case ghReq.Ref != "":
		webURL = fmt.Sprintf("%s/tree/%s", webBase, ghReq.Ref)
	case extracted.EffectiveDir != "" && commitSHA != "":
		webURL = fmt.Sprintf("%s/tree/%s/%s", webBase, commitSHA, extracted.EffectiveDir)
	}

	snap := &WorkspaceSnapshot{
		WorkspaceMeta: WorkspaceMeta{
			ID:            "",
			Title:         title,
			EnvironmentID: matchedEnvID,
			Visibility:    VisibilityPublic,
			CanWrite:      false,
			ActiveFile:    activeFile,
			FileCount:     len(extracted.Entries),
			UpdatedAt:     time.Now().UTC().Format(time.RFC3339),
			GitBranch:     ghReq.Ref,
		},
		Files:                 extracted.Entries,
		AutoEnvironmentReason: autoEnvReason,
		GitHub: &GitHubSnapshotMeta{
			Owner:         ghReq.Owner,
			Repo:          ghReq.Repo,
			Ref:           ghReq.Ref,
			Commit:        commitSHA,
			Subdir:        ghReq.Dir,
			SrcDir:        extracted.DetectedSrc,
			LeanToolchain: extracted.LeanToolchain,
			WebURL:        webURL,
			CloneURL:      webBase + ".git",
			CanonicalSpec: BuildCanonicalGitHubSpec(ghReq.Owner, ghReq.Repo, ghReq.Ref),
		},
	}

	if shouldElaborateWorkspaceQuery(r) {
		s.elaborateActiveSnapshot(r, snap)
	}
	if r.Context().Err() != nil {
		return
	}
	writeJSON(w, http.StatusOK, snap)
}
