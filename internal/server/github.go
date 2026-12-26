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
	"strings"
	"sync"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/prover"
	"github.com/mobiusone-org/proof-forest/internal/vcs"
)

const (
	defaultGitHubArchiveBaseURL   = "https://codeload.github.com"
	defaultGitHubRefCacheTTL      = 2 * time.Minute
	defaultGitHubCommitCacheTTL   = 30 * time.Minute
	defaultGitHubArchiveMaxItems  = 32
	defaultGitHubArchiveMaxBytes  = 64 << 20 // 64 MiB compressed archive cache budget
	defaultGitHubDownloadMinCap   = 64 << 20 // Allow downloading >=64 MiB raw archive before subdir filtering
	defaultGitHubKnownDigestsMax  = 1024
	maxGitHubMetaFileBytes        = 64 << 10 // 64 KiB cap for lakefile.toml / lakefile.lean inspection
	defaultGitHubFetchTimeout     = 30 * time.Second
)

var (
	ghOwnerRe         = regexp.MustCompile(`^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$`)
	ghRepoRe          = regexp.MustCompile(`^[A-Za-z0-9._-]{1,100}$`)
	ghHexCommitRe     = regexp.MustCompile(`^[0-9a-fA-F]{7,40}$`)
	ghFullHexCommitRe = regexp.MustCompile(`^[0-9a-fA-F]{40}$`)
	lakeTomlSrcDirRe  = regexp.MustCompile(`(?m)^\s*srcDir\s*=\s*"([^"\r\n]+)"`)
	lakeLeanSrcDirRe  = regexp.MustCompile(`(?m)\bsrcDir\s*:=\s*(?:⟨\s*)?"([^"\r\n]+)"`)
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
}

type githubFetcher struct {
	cfg GitHubConfig

	mu             sync.Mutex
	archiveLRU     *list.List
	archiveByKey   map[string]*list.Element
	curBytes       int64
	flights        map[string]*archiveFetchFlight

	digestMu       sync.RWMutex
	digestRing     [][32]byte
	digestRingPos  int
	knownDigests   map[[32]byte]int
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
	if fl, active := gf.flights[lookupKey]; active {
		gf.mu.Unlock()
		select {
		case <-fl.done:
			return fl.zipBytes, fl.commit, fl.err
		case <-ctx.Done():
			return nil, "", ctx.Err()
		}
	}
	fl := &archiveFetchFlight{done: make(chan struct{})}
	gf.flights[lookupKey] = fl
	gf.mu.Unlock()

	go func() {
		defer func() {
			gf.mu.Lock()
			delete(gf.flights, lookupKey)
			gf.mu.Unlock()
			close(fl.done)
		}()

		fetchCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), defaultGitHubFetchTimeout)
		defer cancel()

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

	select {
	case <-fl.done:
		return fl.zipBytes, fl.commit, fl.err
	case <-ctx.Done():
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

	var lakeToml, lakeLean, leanToolchain string
	for _, zf := range zr.File {
		if zf.FileInfo().IsDir() {
			continue
		}
		rel := strings.TrimPrefix(strings.TrimLeft(strings.ReplaceAll(zf.Name, "\\", "/"), "/"), wrapperPrefix)
		switch rel {
		case "lakefile.toml":
			lakeToml = readSmallMeta(zf, maxGitHubMetaFileBytes)
		case "lakefile.lean":
			lakeLean = readSmallMeta(zf, maxGitHubMetaFileBytes)
		case "lean-toolchain":
			leanToolchain = readSmallMeta(zf, 256)
		}
	}
	detectedSrc := detectLakeSrcDir(lakeToml, lakeLean)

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
		if detectedSrc != "" && cleanSubdir != detectedSrc && !strings.HasPrefix(cleanSubdir, detectedSrc+"/") {
			altPfx = detectedSrc + "/" + cleanSubdir + "/"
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

	// 1. Strip Lake `srcDir` prefix (e.g. `src/`) so workspace-relative paths align with Lean module imports.
	if detectedSrc != "" {
		srcPfx := detectedSrc + "/"
		allUnderSrc := true
		refsSrcAsMod := false
		topSrcSeg := strings.SplitN(detectedSrc, "/", 2)[0]
		for _, rf := range rawFiles {
			if !strings.HasPrefix(rf.Path, srcPfx) {
				allUnderSrc = false
				break
			}
			if prover.SourceReferencesRootModule(rf.Path, rf.Content, topSrcSeg) {
				refsSrcAsMod = true
			}
		}
		if allUnderSrc && !refsSrcAsMod {
			for i := range rawFiles {
				rawFiles[i].Path = strings.TrimPrefix(rawFiles[i].Path, srcPfx)
			}
		}
	}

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

func (s *Server) matchEnvironmentForToolchain(ctx context.Context, p Principal, leanToolchain string) string {
	ver := extractLeanToolchainVersionTag(leanToolchain)
	if ver == "" || s == nil || s.registry == nil {
		return ""
	}
	regSnap := s.registry.Snapshot(ctx)
	for _, env := range regSnap.Environments {
		if !env.Available || env.Restricted || !strings.EqualFold(env.Language, "lean4") {
			continue
		}
		if !p.Authenticated && env.ExecutionPolicy == prover.PolicyUnrestricted {
			continue
		}
		if strings.Contains(env.EngineVersion, ver) || strings.Contains(env.DisplayName, ver) {
			return env.ID
		}
	}
	return ""
}

func chooseGitHubInitialActiveFile(preferred string, entries []WorkspaceFileEntry) string {
	if len(entries) == 0 {
		return ""
	}
	if resolved := resolveImportedActivePath(preferred, entries); resolved != "" {
		return resolved
	}
	for _, cand := range []string{"Main.lean", "Basic.lean"} {
		for _, ent := range entries {
			if strings.EqualFold(ent.Path, cand) {
				return ent.Path
			}
		}
	}
	// Prefer top-level root module `<Pkg>.lean` over deeply nested files when present.
	for _, ent := range entries {
		if !strings.Contains(ent.Path, "/") {
			return ent.Path
		}
	}
	for _, ent := range entries {
		if strings.EqualFold(path.Base(ent.Path), "Basic.lean") || strings.EqualFold(path.Base(ent.Path), "Main.lean") {
			return ent.Path
		}
	}
	return entries[0].Path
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

	activeFile := chooseGitHubInitialActiveFile(ghReq.File, extracted.Entries)
	matchedEnvID := s.matchEnvironmentForToolchain(r.Context(), p, extracted.LeanToolchain)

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
		Files: extracted.Entries,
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
