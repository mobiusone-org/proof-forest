// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"context"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"sync"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

// GitHubOriginHint carries optional untrusted repository origin hints supplied by the browser during
// stateless read-only file switches (`POST /api/elaborate`). The server NEVER trusts client hints alone;
// pre-verified forests are served if and only if the request's full clean file-set SHA-256 (`FilesDigest`)
// and target file `SourceHash` match the authoritative record returned by `VerificationStore`.
type GitHubOriginHint struct {
	Owner  string `json:"owner"`
	Repo   string `json:"repo"`
	Ref    string `json:"ref,omitempty"`
	Commit string `json:"commit,omitempty"`
	Subdir string `json:"subdir,omitempty"`
}

// VerificationMeta describes provenance metadata for an externally pre-verified commit snapshot
// (or a hint pointing to the most recent verified commit when `HEAD` has no record yet).
type VerificationMeta struct {
	Source               string `json:"source,omitempty"`
	Commit               string `json:"commit,omitempty"`
	FilesDigest          string `json:"filesDigest,omitempty"`
	LeanToolchain        string `json:"leanToolchain,omitempty"`
	LeanVersion          string `json:"leanVersion,omitempty"`
	VerifiedAt           string `json:"verifiedAt,omitempty"`
	LatestVerifiedCommit string `json:"latestVerifiedCommit,omitempty"`
}

// VerificationLookupQuery is passed to `VerificationStore.LookupVerifiedForest` during read-only
// `GET /api/github/snapshot` loads and clean unedited `POST /api/elaborate` file switches.
type VerificationLookupQuery struct {
	Owner       string
	Repo        string
	Ref         string
	Commit      string
	Subdir      string
	FilesDigest string // 64-char lowercase hex SHA-256 computed by Server over all clean snapshot files
	Path        string // Normalized relative file path within the snapshot
	SourceHash  string // 32-char lowercase hex SHA-256[:16] computed by Server over the clean target file
}

// VerificationLookupResult is returned by `VerificationStore.LookupVerifiedForest`.
// To prevent stale or mismatched records from ever being served, `Server` accepts `Forest` only when
// `FilesDigest` equals `Query.FilesDigest` and `SourceHash` equals `Query.SourceHash` (case-insensitive),
// and always overwrites `Forest.Source` and `Forest.SourceHash` with the snapshot's clean source.
type VerificationLookupResult struct {
	FilesDigest          string
	SourceHash           string
	Forest               json.RawMessage
	Meta                 *VerificationMeta
	LatestVerifiedCommit string
}

// VerificationStore is an optional read-only extension hook (configured via `WithVerificationStore`)
// that serves externally pre-verified public commit derivation forests (such as artifacts produced by
// `proof-forest verify --out ...` in CI) with zero live prover worker load, independent of live
// `ForestCacheStore` (`wsID != ""`) and `PolicyUnrestricted` actor-isolation caches.
type VerificationStore interface {
	LookupVerifiedForest(ctx context.Context, q VerificationLookupQuery) (*VerificationLookupResult, bool, error)
}

// WithVerificationStore attaches an optional read-only `VerificationStore` to `Server`.
func WithVerificationStore(vs VerificationStore) ServerOption {
	return func(o *serverBuildOptions) {
		o.verificationStore = vs
	}
}

func cloneVerificationMeta(in *VerificationMeta) *VerificationMeta {
	if in == nil {
		return nil
	}
	cp := *in
	return &cp
}

func (s *Server) lookupVerifiedForestChecked(
	ctx context.Context,
	q VerificationLookupQuery,
	cleanSource string,
) (*prover.ProofForest, *VerificationMeta, bool) {
	if s == nil || s.verificationStore == nil {
		return nil, nil, false
	}
	q.FilesDigest = strings.ToLower(strings.TrimSpace(q.FilesDigest))
	q.SourceHash = strings.ToLower(strings.TrimSpace(q.SourceHash))
	if len(q.FilesDigest) != 64 || q.SourceHash == "" || q.Path == "" {
		return nil, nil, false
	}

	res, ok, err := s.verificationStore.LookupVerifiedForest(ctx, q)
	if err != nil || !ok || res == nil {
		return nil, nil, false
	}

	meta := cloneVerificationMeta(res.Meta)
	latestHint := strings.ToLower(strings.TrimSpace(res.LatestVerifiedCommit))
	if latestHint != "" && !ghFullHexCommitRe.MatchString(latestHint) && !ghHexCommitRe.MatchString(latestHint) {
		latestHint = ""
	}
	if latestHint != "" {
		if meta == nil {
			meta = &VerificationMeta{}
		}
		if meta.LatestVerifiedCommit == "" {
			meta.LatestVerifiedCommit = latestHint
		}
	}

	if len(res.Forest) == 0 || len(res.Forest) > maxCachedForestFileBytes {
		return nil, meta, false
	}
	if !strings.EqualFold(strings.TrimSpace(res.FilesDigest), q.FilesDigest) ||
		!strings.EqualFold(strings.TrimSpace(res.SourceHash), q.SourceHash) {
		return nil, meta, false
	}

	var forest prover.ProofForest
	if json.Unmarshal(res.Forest, &forest) != nil || !isCacheableForestPayload(&forest) {
		return nil, meta, false
	}

	spec := prover.LanguageForFilename(q.Path)
	ext := ".lean"
	if len(spec.Extensions) > 0 {
		ext = spec.Extensions[0]
	}
	if forest.Language == "" {
		forest.Language = spec.ID
	}
	if forest.FileExt == "" {
		forest.FileExt = ext
	}
	forest.Filename = q.Path
	forest.Source = cleanSource
	forest.SourceHash = q.SourceHash
	if forest.EngineVersion == "" && forest.LeanVersion != "" {
		forest.EngineVersion = forest.LeanVersion
	}
	if forest.Trees == nil {
		forest.Trees = []prover.DerivationTree{}
	}
	if forest.LemmaLinks == nil {
		forest.LemmaLinks = []prover.LemmaLink{}
	}
	if forest.MetaLinks == nil {
		forest.MetaLinks = []prover.MetaLink{}
	}

	if meta == nil {
		meta = &VerificationMeta{}
	}
	if meta.Source == "" {
		meta.Source = "verified-store"
	}
	meta.FilesDigest = q.FilesDigest
	if meta.Commit == "" && q.Commit != "" {
		meta.Commit = q.Commit
	}
	if meta.LeanVersion == "" && forest.LeanVersion != "" {
		meta.LeanVersion = forest.LeanVersion
	}
	return &forest, meta, true
}

func (s *Server) lookupVerifiedGitHubSnapshot(
	ctx context.Context,
	gh *GitHubSnapshotMeta,
	filesDigestHex string,
	normPath string,
	cleanSource string,
	sourceHash string,
) (*prover.ProofForest, *VerificationMeta, bool) {
	if gh == nil {
		return nil, nil, false
	}
	return s.lookupVerifiedForestChecked(ctx, VerificationLookupQuery{
		Owner:       gh.Owner,
		Repo:        gh.Repo,
		Ref:         gh.Ref,
		Commit:      gh.Commit,
		Subdir:      gh.Subdir,
		FilesDigest: filesDigestHex,
		Path:        normPath,
		SourceHash:  sourceHash,
	}, cleanSource)
}

func (s *Server) lookupVerifiedOriginElaborate(
	ctx context.Context,
	origin GitHubOriginHint,
	filesDigestHex string,
	normPath string,
	cleanSource string,
	sourceHash string,
) (*prover.ProofForest, bool) {
	owner := strings.TrimSpace(origin.Owner)
	repo := strings.TrimSpace(origin.Repo)
	if !ghOwnerRe.MatchString(owner) || !ghRepoRe.MatchString(repo) {
		return nil, false
	}
	subdir, err := cleanRelativeSubdir(origin.Subdir)
	if err != nil {
		return nil, false
	}
	ref, err := validateGitHubRef(origin.Ref)
	if err != nil {
		ref = ""
	}
	commit := strings.ToLower(strings.TrimSpace(origin.Commit))
	if commit != "" && !ghHexCommitRe.MatchString(commit) {
		commit = ""
	}
	forest, _, ok := s.lookupVerifiedForestChecked(ctx, VerificationLookupQuery{
		Owner:       owner,
		Repo:        repo,
		Ref:         ref,
		Commit:      commit,
		Subdir:      subdir,
		FilesDigest: filesDigestHex,
		Path:        normPath,
		SourceHash:  sourceHash,
	}, cleanSource)
	return forest, ok && forest != nil
}

// ─── Built-In File/Directory Bundle VerificationStore (`proof-forest verify --out ...`) ───

type bundleManifestWire struct {
	Schema        string `json:"schema"`
	Status        string `json:"status"`
	Repo          string `json:"repo"`
	Commit        string `json:"commit"`
	Subdir        string `json:"subdir"`
	LeanToolchain string `json:"leanToolchain"`
	LeanVersion   string `json:"leanVersion"`
	FilesDigest   string `json:"filesDigest"`
	VerifiedAt    string `json:"verifiedAt"`
	Files         []struct {
		Path       string          `json:"path"`
		SourceHash string          `json:"sourceHash"`
		ForestFile string          `json:"forestFile"`
		Forest     json.RawMessage `json:"forest"`
	} `json:"files"`
}

type indexedBundleFile struct {
	sourceHash string
	rawForest  json.RawMessage
	forestPath string
	bundleDir  string
}

type indexedBundleRecord struct {
	repoLower     string
	subdir        string
	commit        string
	filesDigest   string
	leanToolchain string
	leanVersion   string
	verifiedAt    string
	filesByPath   map[string]indexedBundleFile
}

type bundleVerificationStore struct {
	mu            sync.RWMutex
	byDigest      map[string]*indexedBundleRecord
	latestByScope map[string]string // "<owner/repo>\x00<subdir>" -> latest verified commit SHA
}

// NewBundleVerificationStore constructs a read-only `VerificationStore` backed by one or more
// bundle directories (`<dir>/manifest.json` + `forests/`) or single-file `.json` bundles generated
// by `proof-forest verify --out <path>`.
func NewBundleVerificationStore(bundlePaths ...string) (VerificationStore, error) {
	st := &bundleVerificationStore{
		byDigest:      make(map[string]*indexedBundleRecord),
		latestByScope: make(map[string]string),
	}
	latestTimeByScope := make(map[string]string)

	for _, rawPath := range bundlePaths {
		trimmed := strings.TrimSpace(rawPath)
		if trimmed == "" {
			continue
		}
		absPath, err := filepath.Abs(trimmed)
		if err != nil {
			return nil, err
		}
		info, err := os.Stat(absPath)
		if err != nil {
			return nil, err
		}
		manifestPath := absPath
		bundleDir := ""
		if info.IsDir() {
			bundleDir = absPath
			manifestPath = filepath.Join(absPath, "manifest.json")
		}
		rawBytes, err := os.ReadFile(manifestPath)
		if err != nil {
			return nil, err
		}
		var wire bundleManifestWire
		if err := json.Unmarshal(rawBytes, &wire); err != nil {
			return nil, err
		}
		digest := strings.ToLower(strings.TrimSpace(wire.FilesDigest))
		if len(digest) != 64 || wire.Status == "unsupported_toolchain" {
			continue
		}
		cleanSub, _ := cleanRelativeSubdir(wire.Subdir)
		rec := &indexedBundleRecord{
			repoLower:     strings.ToLower(strings.TrimSpace(wire.Repo)),
			subdir:        cleanSub,
			commit:        strings.ToLower(strings.TrimSpace(wire.Commit)),
			filesDigest:   digest,
			leanToolchain: strings.TrimSpace(wire.LeanToolchain),
			leanVersion:   strings.TrimSpace(wire.LeanVersion),
			verifiedAt:    strings.TrimSpace(wire.VerifiedAt),
			filesByPath:   make(map[string]indexedBundleFile, len(wire.Files)),
		}
		for _, f := range wire.Files {
			normP, nErr := prover.NormalizeSourceWorkspacePath(f.Path)
			if nErr != nil {
				continue
			}
			var entry indexedBundleFile
			entry.sourceHash = strings.ToLower(strings.TrimSpace(f.SourceHash))
			if len(f.Forest) > 0 && string(f.Forest) != "null" {
				cp := make(json.RawMessage, len(f.Forest))
				copy(cp, f.Forest)
				entry.rawForest = cp
			} else if bundleDir != "" && strings.TrimSpace(f.ForestFile) != "" {
				relClean := filepath.Clean(filepath.FromSlash(strings.TrimSpace(f.ForestFile)))
				fullArt := filepath.Join(bundleDir, relClean)
				relCheck, rErr := filepath.Rel(bundleDir, fullArt)
				if rErr != nil || strings.HasPrefix(relCheck, "..") || filepath.IsAbs(relCheck) {
					return nil, errors.New("unsafe forestFile path outside verification bundle directory")
				}
				entry.bundleDir = bundleDir
				entry.forestPath = fullArt
			}
			rec.filesByPath[normP] = entry
		}
		st.byDigest[digest] = rec

		if rec.repoLower != "" && rec.commit != "" {
			scopeKey := rec.repoLower + "\x00" + rec.subdir
			if prevAt, exists := latestTimeByScope[scopeKey]; !exists || rec.verifiedAt >= prevAt {
				latestTimeByScope[scopeKey] = rec.verifiedAt
				st.latestByScope[scopeKey] = rec.commit
			}
		}
	}
	return st, nil
}

func (st *bundleVerificationStore) LookupVerifiedForest(ctx context.Context, q VerificationLookupQuery) (*VerificationLookupResult, bool, error) {
	if ctx != nil && ctx.Err() != nil {
		return nil, false, ctx.Err()
	}
	digest := strings.ToLower(strings.TrimSpace(q.FilesDigest))
	st.mu.RLock()
	rec := st.byDigest[digest]
	var latestCommit string
	if q.Owner != "" && q.Repo != "" {
		cleanSub, _ := cleanRelativeSubdir(q.Subdir)
		scopeKey := strings.ToLower(strings.TrimSpace(q.Owner)+"/"+strings.TrimSpace(q.Repo)) + "\x00" + cleanSub
		latestCommit = st.latestByScope[scopeKey]
	}
	st.mu.RUnlock()

	if rec == nil {
		if latestCommit != "" && !strings.EqualFold(latestCommit, strings.TrimSpace(q.Commit)) {
			return &VerificationLookupResult{
				LatestVerifiedCommit: latestCommit,
			}, true, nil
		}
		return nil, false, nil
	}
	if rec.repoLower != "" && q.Owner != "" && q.Repo != "" {
		wantRepo := strings.ToLower(strings.TrimSpace(q.Owner) + "/" + strings.TrimSpace(q.Repo))
		if rec.repoLower != wantRepo {
			return nil, false, nil
		}
	}

	normPath, err := prover.NormalizeSourceWorkspacePath(q.Path)
	if err != nil {
		return nil, false, nil
	}
	fEnt, exists := rec.filesByPath[normPath]
	if !exists {
		return nil, false, nil
	}

	rawForest := fEnt.rawForest
	if len(rawForest) == 0 && fEnt.forestPath != "" {
		info, lErr := os.Lstat(fEnt.forestPath)
		if lErr != nil || !info.Mode().IsRegular() || info.Size() > maxCachedForestFileBytes {
			return nil, false, nil
		}
		b, rErr := os.ReadFile(fEnt.forestPath)
		if rErr != nil {
			return nil, false, nil
		}
		rawForest = json.RawMessage(b)
	}
	if len(rawForest) == 0 {
		return nil, false, nil
	}

	return &VerificationLookupResult{
		FilesDigest: rec.filesDigest,
		SourceHash:  fEnt.sourceHash,
		Forest:      rawForest,
		Meta: &VerificationMeta{
			Source:        "bundle",
			Commit:        rec.commit,
			FilesDigest:   rec.filesDigest,
			LeanToolchain: rec.leanToolchain,
			LeanVersion:   rec.leanVersion,
			VerifiedAt:    rec.verifiedAt,
		},
	}, true, nil
}
