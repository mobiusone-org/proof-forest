// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"archive/zip"
	"bytes"
	"context"
	"crypto/rand"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"log"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"sync"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/prover"
	"github.com/mobiusone-org/proof-forest/internal/vcs"
)

const (
	SidecarExt                   = ".proof-forest.json"
	projectMetaFilename          = ".proof-forest-project.json"
	maxZipEntries                = 250
	maxRawZipCentralDirEntries   = 4096
	maxZipTotalBytes             = 32 << 20 // 32 MiB
	defaultMaxWorkspacesPerOwner = 64
	defaultMaxPublicListed       = 100
	defaultStarterLeanSource     = "-- Lean 4 Proof Forest Workspace\n\ntheorem starter_goal (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  sorry\n"
)

var (
	// ErrWorkspaceNotFound indicates the requested workspace directory does not exist (or is hidden).
	ErrWorkspaceNotFound = errors.New("workspace not found")
	// ErrWorkspaceReadOnly indicates a write was attempted against a read-only workspace (`HTTP 403`).
	ErrWorkspaceReadOnly = errors.New("workspace is read-only; fork it to save changes")
	// ErrWorkspaceQuotaExceeded indicates an owner reached the maximum workspace count (`HTTP 403`).
	ErrWorkspaceQuotaExceeded = errors.New("workspace limit reached for current user")
	// ErrPublicListingDisabled indicates setting `visibility: "public"` is disallowed by server policy (`HTTP 403`).
	ErrPublicListingDisabled = errors.New("server-wide public workspace listing is disabled on this server")
	// ErrWorkspaceConflict indicates a concurrent modification or optimistic-concurrency conflict (`HTTP 409`).
	ErrWorkspaceConflict = errors.New("workspace update conflict")
	// ErrWorkspaceSizeLimit indicates a workspace exceeded the per-workspace file count or byte cap (`HTTP 413`).
	ErrWorkspaceSizeLimit = errors.New("workspace size limit exceeded")
	// ErrStoreUnavailable indicates the backing storage is temporarily unavailable (`HTTP 503`).
	ErrStoreUnavailable = errors.New("workspace storage temporarily unavailable")
)

var wsSlugCharsRe = regexp.MustCompile(`[^a-zA-Z0-9._-]+`)

type WorkspaceTemplate struct {
	ID          string   `json:"id"`
	Slug        string   `json:"slug"`
	Title       string   `json:"title"`
	Subtitle    string   `json:"subtitle"`
	Description string   `json:"description"`
	ActiveFile  string   `json:"activeFile"`
	Files       []string `json:"files"`
}

type WorkspaceMeta struct {
	ID             string `json:"id"`
	Title          string `json:"title"`
	Description    string `json:"description,omitempty"`
	TemplateID     string `json:"templateId,omitempty"`
	EnvironmentID  string `json:"environmentId,omitempty"`
	OwnerID        string `json:"ownerId,omitempty"`
	OwnerDisplay   string `json:"ownerDisplay,omitempty"`
	OwnerLabel     string `json:"ownerLabel,omitempty"`
	Visibility     string `json:"visibility,omitempty"`
	CanWrite       bool   `json:"canWrite"`
	ActiveFile     string `json:"activeFile"`
	FileCount      int    `json:"fileCount"`
	UpdatedAt      string `json:"updatedAt"`
	VCSMode        string `json:"vcsMode,omitempty"`
	GitBranch      string `json:"gitBranch,omitempty"`
	GitRemoteURL   string `json:"gitRemoteUrl,omitempty"`
	SidecarTracked *bool  `json:"sidecarTracked,omitempty"`
}

type WorkspaceFileEntry struct {
	Path   string                `json:"path"`
	Source string                `json:"source"`
	Layout *prover.SidecarLayout `json:"layout,omitempty"`
}

type WorkspaceSnapshot struct {
	WorkspaceMeta
	Files                 []WorkspaceFileEntry `json:"files"`
	Forest                *prover.ProofForest  `json:"forest,omitempty"`
	GitHub                *GitHubSnapshotMeta  `json:"github,omitempty"`
	Verification          *VerificationMeta    `json:"verification,omitempty"`
	AutoEnvironmentReason string               `json:"autoEnvironmentReason,omitempty"`
	ElaborationSkipped    string               `json:"elaborationSkipped,omitempty"`
}

type RawUploadFile struct {
	Path    string `json:"path"`
	Content string `json:"content"`
}

// BatchFileUpdate describes one workspace file update inside an atomic multi-file save (`SaveFiles`).
type BatchFileUpdate struct {
	Path         string                `json:"path"`
	Source       string                `json:"source"`
	Layout       *prover.SidecarLayout `json:"layout,omitempty"`
	UpdateLayout bool                  `json:"updateLayout,omitempty"`
}

// StoreConfig configures multi-user isolation, virtual system samples, and per-user/per-workspace limits on `WorkspaceStore`.
// For `MaxFilesPerWorkspace` and `MaxWorkspaceBytes`, `0` selects the default cap (`250` files / `32 MiB`),
// a positive value sets an explicit cap, and a negative value (`< 0`) disables the cap (unlimited).
type StoreConfig struct {
	SharedMode            bool
	ReadOnlyDisk          bool
	LegacyOwner           string
	MaxWorkspacesPerOwner int
	MaxPublicListed       int
	AllowPublicListing    *bool
	MaxFilesPerWorkspace  int
	MaxWorkspaceBytes     int64
}

// DefaultStoreConfig builds the baseline `StoreConfig` for a given `AUTH_MODE`.
func DefaultStoreConfig(authMode string) StoreConfig {
	mode, _ := NormalizeAuthMode(authMode)
	return StoreConfig{
		SharedMode:            mode != AuthModeNone,
		ReadOnlyDisk:          mode == AuthModePublic,
		MaxWorkspacesPerOwner: defaultMaxWorkspacesPerOwner,
		MaxPublicListed:       defaultMaxPublicListed,
	}
}

func checkStoreContext(ctx context.Context) error {
	if ctx != nil {
		return ctx.Err()
	}
	return nil
}

// Store abstracts core workspace persistence so `Server` stays decoupled from concrete filesystem storage.
// Optional persistent L2 ProofForest caching and local Git worktree operations are modeled as separate
// extension interfaces (`ForestCacheStore` and `GitWorkspaceStore`), both implemented by `WorkspaceStore`.
type Store interface {
	AllowPublicListing() bool
	GetWorkspaceMeta(ctx context.Context, wsID string) (WorkspaceMeta, bool, error)
	QueryWorkspaces(ctx context.Context, p Principal, opts WorkspaceQueryOptions) (*WorkspaceQueryResult, error)
	GetUserWorkspacePrefs(ctx context.Context, userID string) (UserWorkspacePrefs, error)
	UpdateUserWorkspacePrefs(ctx context.Context, userID string, upd UserWorkspacePrefsUpdate) (UserWorkspacePrefs, error)
	SyncWorkspaceOwnerDisplay(ctx context.Context, wsID, ownerID, displayLabel string) (string, error)
	CreateWorkspaceWithEnvironment(ctx context.Context, ownerID, title, envID, starterPath, starterSource string) (*WorkspaceSnapshot, error)
	ForkWorkspace(ctx context.Context, sourceWsID, newOwnerID, customTitle, activeFile string, overrides []BatchFileUpdate) (*WorkspaceSnapshot, error)
	LoadWorkspace(ctx context.Context, wsID string) (*WorkspaceSnapshot, error)
	UpdateWorkspaceMetaWithEnvironment(ctx context.Context, wsID, newTitle, activeFile, visibility string, envID *string) (*WorkspaceSnapshot, error)
	DeleteWorkspace(ctx context.Context, wsID string) error
	SaveFiles(ctx context.Context, wsID string, updates []BatchFileUpdate, activeFile string, setActive bool) (*WorkspaceSnapshot, []string, error)
	RenameEntry(ctx context.Context, wsID, oldPath, newPath string) (*WorkspaceSnapshot, string, error)
	DeleteEntry(ctx context.Context, wsID, targetPath string) (*WorkspaceSnapshot, error)
	ReadSourceMap(ctx context.Context, wsID string) (map[string]string, error)
	ImportEntries(ctx context.Context, ownerID, title, targetWsID string, entries []WorkspaceFileEntry) (*WorkspaceSnapshot, error)
}

// GitWorkspaceStore is an optional extension interface implemented by local-worktree `Store` backends
// (such as `WorkspaceStore`) that support Git repository cloning, status inspection, and worktree mutations.
type GitWorkspaceStore interface {
	CloneGitWorkspace(ctx context.Context, engine *vcs.Engine, ownerID, customTitle string, opts vcs.CloneOptions) (*WorkspaceSnapshot, *vcs.WorktreeStatus, error)
	InspectWorkspaceGit(ctx context.Context, wsID string, fn func(wsDir string, meta WorkspaceMeta) (*vcs.WorktreeStatus, error)) (*vcs.WorktreeStatus, error)
	MutateWorkspaceGit(ctx context.Context, wsID string, reloadSnap bool, fn func(wsDir string, meta *WorkspaceMeta) (*vcs.WorktreeStatus, error)) (*WorkspaceSnapshot, *vcs.WorktreeStatus, error)
}

var (
	_ Store             = (*WorkspaceStore)(nil)
	_ GitWorkspaceStore = (*WorkspaceStore)(nil)
)

type WorkspaceStore struct {
	rootDir               string
	ownsTempRoot          bool
	examplesFS            fs.FS
	sharedMode            bool
	readOnlyDisk          bool
	legacyOwner           string
	maxWorkspacesPerOwner int
	maxPublicListed       int
	allowPublicListing    bool
	maxFilesPerWorkspace  int
	maxWorkspaceBytes     int64
	systemOrder           []string
	systemSnaps           map[string]WorkspaceSnapshot

	// Lock hierarchy: per-workspace `wsLocks[wsID]` is ALWAYS outer; `indexMu` is ALWAYS a leaf lock
	// protecting only in-memory `metaIndex`, `wsLocks`, and `reservedOwners` (never held across disk I/O
	// after initial startup bootstrap).
	indexMu        sync.RWMutex
	metaIndex      map[string]WorkspaceMeta
	wsLocks        map[string]*sync.RWMutex
	reservedOwners map[string]string
	prefsMu        sync.Mutex
}

// DefaultTemplates returns the built-in Proof Forest sample workspace definitions (`01-logic` .. `05-scale`).
func DefaultTemplates() []WorkspaceTemplate {
	src := defaultTemplates()
	out := make([]WorkspaceTemplate, len(src))
	for i, t := range src {
		t.Files = append([]string(nil), t.Files...)
		out[i] = t
	}
	return out
}

func defaultTemplates() []WorkspaceTemplate {
	return []WorkspaceTemplate{
		{
			ID:          "logic",
			Slug:        "01-logic",
			Title:       "01 · Intuitionistic Logic & ¬¬",
			Subtitle:    "Gentzen NJ · Peirce's Law · Witness ?w",
			Description: "Constructive derivations of ¬¬(P ∨ ¬P) and ¬¬Peirce, triple-negation equivalence, coupled existential witness `?w`, and an open contrapositive frontier.",
			ActiveFile:  "IntuitionisticLogic.lean",
			Files:       []string{"IntuitionisticLogic.lean"},
		},
		{
			ID:          "hoare",
			Slug:        "02-hoare",
			Title:       "02 · Hoare Logic & Loop Invariants",
			Subtitle:    "IMP Semantics · Soundness · VC ω-Solver",
			Description: "Big-step IMP operational semantics, kernel-verified Hoare rules (`Seq`, `If`, `While`, `Conseq`), and loop-invariant trees with `omega`-discharged VCs.",
			ActiveFile:  "HoareLogic.lean",
			Files:       []string{"HoareLogic.lean"},
		},
		{
			ID:          "compiler",
			Slug:        "03-compiler",
			Title:       "03 · Verified Optimizing Compiler",
			Subtitle:    "McCarthy–Painter VM + Constant Folding",
			Description: "Compiles expressions with non-commutative subtraction to a stack VM, verifies constant-folding optimization, and proves end-to-end semantic preservation.",
			ActiveFile:  "StackCompiler.lean",
			Files:       []string{"StackCompiler.lean"},
		},
		{
			ID:          "type-safety",
			Slug:        "04-type-safety",
			Title:       "04 · Type Safety: Progress & Preservation",
			Subtitle:    "3-Module Wright–Felleisen Soundness",
			Description: "Multi-file higher-order calculus (`Syntax`, `Progress`, `Preservation`) demonstrating cross-file `import` resolution, `S K K` typing, and subject reduction.",
			ActiveFile:  "TypeSafety/Preservation.lean",
			Files:       []string{"TypeSafety/Syntax.lean", "TypeSafety/Progress.lean", "TypeSafety/Preservation.lean"},
		},
		{
			ID:          "scale",
			Slug:        "05-scale",
			Title:       "05 · Scale Benchmark (1,650+ Nodes)",
			Subtitle:    "PHP_4^3 + Sorting Network + CLA BDDs",
			Description: "1,650-node verification suite featuring Haken's cut-free vs. `have`-cut Pigeonhole trees, Knuth's 0–1 sorting network, Carry-Lookahead/Carry-Save BDDs, and 3-tier LOD.",
			ActiveFile:  "ScaleVerification.lean",
			Files:       []string{"ScaleVerification.lean"},
		},
	}
}

func NewWorkspaceStore(examplesFS fs.FS, rootDir string, cfg StoreConfig) (*WorkspaceStore, error) {
	maxPerOwner := cfg.MaxWorkspacesPerOwner
	if maxPerOwner <= 0 {
		maxPerOwner = defaultMaxWorkspacesPerOwner
	}
	maxPublic := cfg.MaxPublicListed
	if maxPublic <= 0 {
		maxPublic = defaultMaxPublicListed
	}
	allowPublicListing := true
	if cfg.AllowPublicListing != nil {
		allowPublicListing = *cfg.AllowPublicListing
	}
	maxFilesPerWS := cfg.MaxFilesPerWorkspace
	if maxFilesPerWS == 0 {
		maxFilesPerWS = maxZipEntries
	}
	maxWSBytes := cfg.MaxWorkspaceBytes
	if maxWSBytes == 0 {
		maxWSBytes = maxZipTotalBytes
	}

	legacyOwner := strings.TrimSpace(cfg.LegacyOwner)
	if legacyOwner != "" {
		uid, err := sanitizePrincipalUserID(legacyOwner)
		if err != nil {
			return nil, fmt.Errorf("invalid PROOF_FOREST_LEGACY_OWNER %q: %w", legacyOwner, err)
		}
		legacyOwner = uid
	}

	var absRoot string
	ownsTempRoot := false
	if cfg.ReadOnlyDisk && strings.TrimSpace(rootDir) == "" {
		absRoot = ""
	} else {
		if strings.TrimSpace(rootDir) == "" {
			tmp, err := os.MkdirTemp("", "proof-forest-workspaces-*")
			if err != nil {
				return nil, err
			}
			rootDir = tmp
			ownsTempRoot = true
		}
		resolved, err := filepath.Abs(rootDir)
		if err != nil {
			if ownsTempRoot {
				_ = os.RemoveAll(rootDir)
			}
			return nil, err
		}
		if !cfg.ReadOnlyDisk {
			if err := os.MkdirAll(resolved, 0o755); err != nil {
				if ownsTempRoot {
					_ = os.RemoveAll(resolved)
				}
				return nil, err
			}
		}
		absRoot = resolved
	}

	st := &WorkspaceStore{
		rootDir:               absRoot,
		ownsTempRoot:          ownsTempRoot,
		examplesFS:            examplesFS,
		sharedMode:            cfg.SharedMode || cfg.ReadOnlyDisk,
		readOnlyDisk:          cfg.ReadOnlyDisk,
		legacyOwner:           legacyOwner,
		maxWorkspacesPerOwner: maxPerOwner,
		maxPublicListed:       maxPublic,
		allowPublicListing:    allowPublicListing,
		maxFilesPerWorkspace:  maxFilesPerWS,
		maxWorkspaceBytes:     maxWSBytes,
		metaIndex:             make(map[string]WorkspaceMeta),
		wsLocks:               make(map[string]*sync.RWMutex),
		reservedOwners:        make(map[string]string),
	}
	if err := st.initVirtualSystemSamples(); err != nil {
		_ = st.Close()
		return nil, err
	}
	if err := st.bootstrapIndex(); err != nil {
		_ = st.Close()
		return nil, err
	}
	return st, nil
}

// RootDir returns the resolved filesystem root directory backing this `WorkspaceStore` (or `""` in read-only virtual mode).
func (s *WorkspaceStore) RootDir() string {
	if s == nil {
		return ""
	}
	return s.rootDir
}

// WorkspaceLimits returns the configured per-workspace proof file count and total byte limits (`< 0` means unlimited).
func (s *WorkspaceStore) WorkspaceLimits() (maxFiles int, maxBytes int64) {
	if s == nil {
		return maxZipEntries, maxZipTotalBytes
	}
	mf := s.maxFilesPerWorkspace
	if mf == 0 {
		mf = maxZipEntries
	}
	mb := s.maxWorkspaceBytes
	if mb == 0 {
		mb = maxZipTotalBytes
	}
	return mf, mb
}

// Close removes any auto-allocated temporary root directory when `NewWorkspaceStore` was initialized with `rootDir == ""`.
// Explicit persistent workspace directories passed by callers are never deleted on Close.
func (s *WorkspaceStore) Close() error {
	if s == nil || !s.ownsTempRoot || s.rootDir == "" {
		return nil
	}
	return os.RemoveAll(s.rootDir)
}

// BuildSystemSampleSnapshots parses the embedded sample templates from `examplesFS` into ordered
// read-only `OwnerSystem` workspace snapshots (`01-logic` .. `05-scale`). Custom `Store` backends
// can call this once at startup to serve built-in samples identically to `WorkspaceStore`.
func BuildSystemSampleSnapshots(examplesFS fs.FS) ([]string, map[string]WorkspaceSnapshot, error) {
	if examplesFS == nil {
		return nil, nil, errors.New("examples filesystem is nil")
	}
	templates := defaultTemplates()
	order := make([]string, 0, len(templates))
	snaps := make(map[string]WorkspaceSnapshot, len(templates))
	nowStr := time.Now().UTC().Format(time.RFC3339)

	readTmpl := func(relPath string) ([]byte, error) {
		rawBytes, err := fs.ReadFile(examplesFS, "examples/"+relPath)
		if err != nil {
			if altBytes, altErr := fs.ReadFile(examplesFS, relPath); altErr == nil {
				return altBytes, nil
			}
			return nil, fmt.Errorf("missing embedded template %s: %w", relPath, err)
		}
		return rawBytes, nil
	}

	for _, tmpl := range templates {
		files := make([]WorkspaceFileEntry, 0, len(tmpl.Files))
		for _, relPath := range tmpl.Files {
			normRel, nErr := prover.NormalizeSourceWorkspacePath(relPath)
			if nErr != nil {
				return nil, nil, nErr
			}
			rawBytes, readErr := readTmpl(relPath)
			if readErr != nil {
				return nil, nil, readErr
			}
			rawStr := string(rawBytes)
			files = append(files, WorkspaceFileEntry{
				Path:   normRel,
				Source: prover.StripEmbeddedLayout(normRel, rawStr),
				Layout: prover.ExtractEmbeddedLayout(normRel, rawStr),
			})
		}
		sort.Slice(files, func(i, j int) bool { return files[i].Path < files[j].Path })

		active := tmpl.ActiveFile
		if !containsFilePath(files, active) && len(files) > 0 {
			active = files[0].Path
		}
		meta := WorkspaceMeta{
			ID:          tmpl.Slug,
			Title:       tmpl.Title,
			Description: tmpl.Description,
			TemplateID:  tmpl.ID,
			OwnerID:     OwnerSystem,
			Visibility:  VisibilityPublic,
			ActiveFile:  active,
			FileCount:   len(files),
			UpdatedAt:   nowStr,
		}
		order = append(order, tmpl.Slug)
		snaps[tmpl.Slug] = WorkspaceSnapshot{
			WorkspaceMeta: meta,
			Files:         files,
		}
	}
	return order, snaps, nil
}

func (s *WorkspaceStore) initVirtualSystemSamples() error {
	order, snaps, err := BuildSystemSampleSnapshots(s.examplesFS)
	if err != nil {
		return err
	}
	s.systemOrder = order
	s.systemSnaps = snaps
	return nil
}

func cloneWorkspaceSnapshot(src WorkspaceSnapshot) *WorkspaceSnapshot {
	files := make([]WorkspaceFileEntry, len(src.Files))
	for i, f := range src.Files {
		files[i] = WorkspaceFileEntry{
			Path:   f.Path,
			Source: f.Source,
			Layout: f.Layout.Clone(),
		}
	}
	return &WorkspaceSnapshot{
		WorkspaceMeta: src.WorkspaceMeta,
		Files:         files,
	}
}

// CanWriteWorkspace reports whether principal `p` has owner write privileges on `meta`.
func CanWriteWorkspace(meta WorkspaceMeta, p Principal) bool {
	if !p.CanPersist || !p.Authenticated || p.UserID == "" {
		return false
	}
	if meta.OwnerID == OwnerSystem {
		return false
	}
	if p.UserID == OwnerLocal {
		return meta.OwnerID == "" || meta.OwnerID == OwnerLocal
	}
	return meta.OwnerID != "" && meta.OwnerID == p.UserID
}

// CanReadWorkspace reports whether principal `p` may read `meta` (and its dependency files).
func CanReadWorkspace(meta WorkspaceMeta, p Principal) bool {
	if CanWriteWorkspace(meta, p) {
		return true
	}
	if meta.OwnerID == OwnerSystem {
		return p.CanExecute
	}
	normVis, err := NormalizeVisibility(meta.Visibility)
	if err != nil {
		return false
	}
	if p.Authenticated {
		return p.CanExecute && (normVis == VisibilityMembers || normVis == VisibilityPublic)
	}
	// Unauthenticated callers may only read explicit `public` user workspaces via direct link.
	return normVis == VisibilityPublic
}

// CanStaticPublicReadWorkspace reports whether an unauthenticated caller without `CanExecute`
// may view `meta` as a zero-compute static public link (`?ws=<id>`).
func CanStaticPublicReadWorkspace(meta WorkspaceMeta, allowPublicListing bool) bool {
	if !allowPublicListing || meta.OwnerID == "" || meta.OwnerID == OwnerSystem {
		return false
	}
	normVis, err := NormalizeVisibility(meta.Visibility)
	return err == nil && normVis == VisibilityPublic
}

func derivePublicOwnerLabel(ownerID string) string {
	u := strings.TrimSpace(ownerID)
	if u == "" || u == OwnerSystem || u == OwnerLocal {
		return ""
	}
	if at := strings.IndexByte(u, '@'); at > 0 {
		u = u[:at]
	}
	return truncateUTF8Runes(u, 32)
}

func resolvePublicOwnerLabel(meta WorkspaceMeta) string {
	if disp := SanitizeDisplayLabel(meta.OwnerDisplay); disp != "" {
		return disp
	}
	return derivePublicOwnerLabel(meta.OwnerID)
}

// AnnotateMetaForPrincipal computes `CanWrite` for `p`, redacts other users' raw `OwnerID` PII,
// and attaches a domain-stripped `OwnerLabel` on `members`/`public` workspaces for signed-in peers.
func AnnotateMetaForPrincipal(meta WorkspaceMeta, p Principal) WorkspaceMeta {
	meta.CanWrite = CanWriteWorkspace(meta, p)
	meta.OwnerLabel = ""
	if meta.Visibility == "" {
		if meta.OwnerID == OwnerSystem {
			meta.Visibility = VisibilityPublic
		} else {
			meta.Visibility = VisibilityPrivate
		}
	} else if normVis, err := NormalizeVisibility(meta.Visibility); err == nil {
		meta.Visibility = normVis
	} else {
		meta.Visibility = VisibilityPrivate
	}
	if meta.OwnerID != OwnerSystem && meta.OwnerID != OwnerLocal && !meta.CanWrite {
		if (meta.Visibility == VisibilityMembers || meta.Visibility == VisibilityPublic) && p.Authenticated {
			meta.OwnerLabel = resolvePublicOwnerLabel(meta)
		}
		meta.OwnerID = ""
		meta.GitRemoteURL = ""
	}
	meta.OwnerDisplay = ""
	return meta
}

// AnnotateSnapshotForPrincipal updates `snap.WorkspaceMeta` in-place for caller `p`.
func AnnotateSnapshotForPrincipal(snap *WorkspaceSnapshot, p Principal) {
	if snap == nil {
		return
	}
	snap.WorkspaceMeta = AnnotateMetaForPrincipal(snap.WorkspaceMeta, p)
}

func (s *WorkspaceStore) AllowPublicListing() bool {
	return s.allowPublicListing
}

func (s *WorkspaceStore) GetWorkspaceMeta(ctx context.Context, wsID string) (WorkspaceMeta, bool, error) {
	if err := checkStoreContext(ctx); err != nil {
		return WorkspaceMeta{}, false, err
	}
	if err := ValidateWorkspaceID(wsID); err != nil {
		return WorkspaceMeta{}, false, nil
	}
	if sysSnap, ok := s.systemSnaps[wsID]; ok {
		return sysSnap.WorkspaceMeta, true, nil
	}
	s.indexMu.RLock()
	meta, ok := s.metaIndex[wsID]
	s.indexMu.RUnlock()
	return meta, ok, nil
}

// SyncWorkspaceOwnerDisplay persists the owner's latest sanitized proxy display label onto `wsID`
// whenever it differs from the stored value, returning the effective stored `OwnerDisplay`.
func (s *WorkspaceStore) SyncWorkspaceOwnerDisplay(ctx context.Context, wsID, ownerID, displayLabel string) (string, error) {
	if err := checkStoreContext(ctx); err != nil {
		return "", err
	}
	if s == nil || s.readOnlyDisk {
		return "", nil
	}
	cleanOwner := strings.TrimSpace(ownerID)
	cleanLabel := SanitizeDisplayLabel(displayLabel)
	if cleanOwner == "" || cleanOwner == OwnerSystem || cleanOwner == OwnerLocal || cleanLabel == "" {
		return "", nil
	}
	if err := ValidateWorkspaceID(wsID); err != nil {
		return "", nil
	}

	s.indexMu.RLock()
	cur, ok := s.metaIndex[wsID]
	s.indexMu.RUnlock()
	if !ok || cur.OwnerID != cleanOwner {
		return "", nil
	}
	if cur.OwnerDisplay == cleanLabel {
		return cleanLabel, nil
	}

	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return "", err
	}
	defer unlock()

	meta := readProjectMetaFile(wsDir, wsID)
	if meta.OwnerID != cleanOwner {
		return "", nil
	}
	if meta.OwnerDisplay != cleanLabel {
		meta.OwnerDisplay = cleanLabel
		if err := writeProjectMetaFile(wsDir, meta); err != nil {
			return "", err
		}
	}
	s.indexMu.Lock()
	if idxMeta, exists := s.metaIndex[wsID]; exists && idxMeta.OwnerID == cleanOwner {
		idxMeta.OwnerDisplay = cleanLabel
		s.metaIndex[wsID] = idxMeta
	}
	s.indexMu.Unlock()
	return cleanLabel, nil
}

func (s *WorkspaceStore) setMetaIndex(wsID string, meta WorkspaceMeta) {
	s.indexMu.Lock()
	s.metaIndex[wsID] = meta
	if _, ok := s.wsLocks[wsID]; !ok {
		s.wsLocks[wsID] = &sync.RWMutex{}
	}
	s.indexMu.Unlock()
}

func (s *WorkspaceStore) acquireExistingWorkspaceLock(wsID string, write bool) (string, func(), error) {
	if write && s.readOnlyDisk {
		return "", nil, ErrWorkspaceReadOnly
	}
	if _, isSys := s.systemSnaps[wsID]; isSys {
		if write {
			return "", nil, ErrWorkspaceReadOnly
		}
		return "", nil, fmt.Errorf("%w: %q", ErrWorkspaceNotFound, wsID)
	}
	wsDir, err := s.resolveWorkspaceDir(wsID)
	if err != nil {
		return "", nil, err
	}

	s.indexMu.RLock()
	_, exists := s.metaIndex[wsID]
	lk := s.wsLocks[wsID]
	s.indexMu.RUnlock()
	if !exists || lk == nil {
		return "", nil, fmt.Errorf("%w: %q", ErrWorkspaceNotFound, wsID)
	}

	var unlock func()
	if write {
		lk.Lock()
		unlock = lk.Unlock
	} else {
		lk.RLock()
		unlock = lk.RUnlock
	}

	s.indexMu.RLock()
	_, stillExists := s.metaIndex[wsID]
	curLk := s.wsLocks[wsID]
	s.indexMu.RUnlock()
	if !stillExists || curLk != lk {
		unlock()
		return "", nil, fmt.Errorf("%w: %q", ErrWorkspaceNotFound, wsID)
	}

	info, statErr := os.Stat(wsDir)
	if statErr != nil || !info.IsDir() {
		unlock()
		return "", nil, fmt.Errorf("%w: %q", ErrWorkspaceNotFound, wsID)
	}
	return wsDir, unlock, nil
}

func newRandomWorkspaceID() (string, error) {
	var raw [16]byte
	if _, err := rand.Read(raw[:]); err != nil {
		return "", fmt.Errorf("failed to generate random workspace id: %w", err)
	}
	return "ws_" + hex.EncodeToString(raw[:]), nil
}

func (s *WorkspaceStore) countWorkspacesForOwnerLocked(ownerID string) int {
	if ownerID == "" || ownerID == OwnerSystem || ownerID == OwnerLocal {
		return 0
	}
	n := 0
	for _, m := range s.metaIndex {
		if m.OwnerID == ownerID {
			n++
		}
	}
	for _, ro := range s.reservedOwners {
		if ro == ownerID {
			n++
		}
	}
	return n
}

func (s *WorkspaceStore) reserveNewWorkspaceLock(preferred, ownerID string) (string, string, func(WorkspaceMeta), func(), error) {
	if s.readOnlyDisk {
		return "", "", nil, nil, ErrWorkspaceReadOnly
	}
	if s.sharedMode && (ownerID == "" || ownerID == OwnerSystem) {
		return "", "", nil, nil, ErrWorkspaceReadOnly
	}

	s.indexMu.Lock()
	if s.sharedMode && s.maxWorkspacesPerOwner > 0 {
		if s.countWorkspacesForOwnerLocked(ownerID) >= s.maxWorkspacesPerOwner {
			s.indexMu.Unlock()
			return "", "", nil, nil, fmt.Errorf("%w (max %d)", ErrWorkspaceQuotaExceeded, s.maxWorkspacesPerOwner)
		}
	}

	var wsID string
	if s.sharedMode {
		for attempt := 0; attempt < 16; attempt++ {
			cand, rErr := newRandomWorkspaceID()
			if rErr != nil {
				s.indexMu.Unlock()
				return "", "", nil, nil, rErr
			}
			_, inIdx := s.metaIndex[cand]
			_, inRes := s.reservedOwners[cand]
			_, inSys := s.systemSnaps[cand]
			if !inIdx && !inRes && !inSys {
				if _, stErr := os.Stat(filepath.Join(s.rootDir, cand)); os.IsNotExist(stErr) {
					wsID = cand
					break
				}
			}
		}
		if wsID == "" {
			s.indexMu.Unlock()
			return "", "", nil, nil, errors.New("failed to allocate unique workspace id")
		}
	} else {
		wsID = s.uniqueWorkspaceIDInIndexLocked(preferred)
	}

	wsDir, err := s.resolveWorkspaceDir(wsID)
	if err != nil {
		s.indexMu.Unlock()
		return "", "", nil, nil, err
	}
	s.reservedOwners[wsID] = ownerID
	lk := &sync.RWMutex{}
	s.wsLocks[wsID] = lk
	s.indexMu.Unlock()

	lk.Lock()

	commit := func(meta WorkspaceMeta) {
		s.indexMu.Lock()
		delete(s.reservedOwners, wsID)
		s.metaIndex[wsID] = meta
		s.indexMu.Unlock()
		lk.Unlock()
	}
	abort := func() {
		_ = os.RemoveAll(wsDir)
		_ = removeExternalProjectMetaFile(wsDir, wsID)
		_ = s.removeWorkspaceForestCacheDir(wsID)
		s.indexMu.Lock()
		delete(s.reservedOwners, wsID)
		delete(s.wsLocks, wsID)
		s.indexMu.Unlock()
		lk.Unlock()
	}
	return wsID, wsDir, commit, abort, nil
}

func (s *WorkspaceStore) bootstrapIndex() error {
	if s.rootDir == "" {
		return nil
	}
	entries, err := os.ReadDir(s.rootDir)
	if err != nil {
		if s.readOnlyDisk && os.IsNotExist(err) {
			return nil
		}
		return err
	}

	for _, ent := range entries {
		if !ent.IsDir() || strings.HasPrefix(ent.Name(), ".") {
			continue
		}
		wsID := ent.Name()
		if _, reservedSys := s.systemSnaps[wsID]; reservedSys {
			continue
		}
		wsDir, dErr := s.resolveWorkspaceDir(wsID)
		if dErr != nil {
			continue
		}
		isGit := vcs.IsGitWorktree(wsDir)
		paths, fErr := s.scanWorkspaceFilePaths(wsDir)
		if fErr != nil || (len(paths) == 0 && !isGit) {
			continue
		}
		meta := readProjectMetaFile(wsDir, wsID)
		if !s.readOnlyDisk {
			migrateLegacyProjectMetaFile(wsDir, meta)
		}
		meta.FileCount = len(paths)
		if len(paths) > 0 && !containsDiscoveredPath(paths, meta.ActiveFile) {
			meta.ActiveFile = paths[0].relPOSIX
		} else if len(paths) == 0 && meta.ActiveFile == "" {
			meta.ActiveFile = "Main.lean"
		}
		syncBasicGitFlagsOnMeta(wsDir, &meta)
		if meta.UpdatedAt == "" {
			if info, iErr := ent.Info(); iErr == nil {
				meta.UpdatedAt = info.ModTime().UTC().Format(time.RFC3339)
			}
		}
		if s.sharedMode {
			if meta.OwnerID == "" || meta.OwnerID == OwnerLocal || meta.OwnerID == OwnerSystem {
				if s.legacyOwner != "" && !s.readOnlyDisk {
					meta.OwnerID = s.legacyOwner
					if meta.Visibility == "" {
						meta.Visibility = VisibilityPrivate
					}
					if wErr := writeProjectMetaFile(wsDir, meta); wErr != nil {
						log.Printf("[workspace-store] warning: failed to persist legacy owner on %q: %v", wsID, wErr)
						continue
					}
					log.Printf("[workspace-store] claimed legacy workspace %q for owner %q", wsID, s.legacyOwner)
				} else {
					log.Printf("[workspace-store] skipping unowned legacy workspace %q in shared mode (set PROOF_FOREST_LEGACY_OWNER to claim)", wsID)
					continue
				}
			}
			rawVis := strings.ToLower(strings.TrimSpace(meta.Visibility))
			if normVis, vErr := NormalizeVisibility(meta.Visibility); vErr == nil {
				meta.Visibility = normVis
				if rawVis == VisibilityUnlisted && !s.readOnlyDisk {
					_ = writeProjectMetaFile(wsDir, meta)
				}
			} else {
				meta.Visibility = VisibilityPrivate
			}
		} else {
			if meta.OwnerID == "" {
				meta.OwnerID = OwnerLocal
			}
			if meta.Visibility == "" {
				meta.Visibility = VisibilityPrivate
			}
		}
		s.metaIndex[wsID] = meta
		s.wsLocks[wsID] = &sync.RWMutex{}
	}
	return nil
}

func ValidateWorkspaceID(id string) error {
	trimmed := strings.TrimSpace(id)
	if trimmed == "" || len(trimmed) > 64 {
		return errors.New("invalid workspace id")
	}
	if trimmed == "." || trimmed == ".." || strings.HasPrefix(trimmed, ".") {
		return errors.New("workspace id cannot start with '.'")
	}
	if strings.ContainsAny(trimmed, "/\\:") {
		return errors.New("workspace id cannot contain path separators")
	}
	if wsSlugCharsRe.MatchString(trimmed) {
		return errors.New("workspace id contains unsupported characters")
	}
	return nil
}

func slugifyWorkspaceID(title string) string {
	s := strings.ToLower(strings.TrimSpace(title))
	s = strings.TrimSuffix(s, ".zip")
	for _, ext := range prover.SupportedExtensions() {
		s = strings.TrimSuffix(s, strings.ToLower(ext))
	}
	s = wsSlugCharsRe.ReplaceAllString(s, "-")
	s = strings.Trim(s, "-._")
	if s == "" {
		s = "workspace"
	}
	if len(s) > 48 {
		s = strings.Trim(s[:48], "-._")
	}
	if s == "" {
		s = "workspace"
	}
	return s
}

func (s *WorkspaceStore) uniqueWorkspaceIDInIndexLocked(preferred string) string {
	base := slugifyWorkspaceID(preferred)
	cand := base
	for i := 2; i < 500; i++ {
		_, inIdx := s.metaIndex[cand]
		_, inRes := s.reservedOwners[cand]
		_, inSys := s.systemSnaps[cand]
		if !inIdx && !inRes && !inSys {
			wsDir := filepath.Join(s.rootDir, cand)
			if _, err := os.Stat(wsDir); os.IsNotExist(err) {
				return cand
			}
		}
		cand = fmt.Sprintf("%s-%d", base, i)
	}
	return fmt.Sprintf("%s-%d", base, time.Now().UnixNano())
}

func (s *WorkspaceStore) resolveWorkspaceDir(wsID string) (string, error) {
	if err := ValidateWorkspaceID(wsID); err != nil {
		return "", err
	}
	full := filepath.Clean(filepath.Join(s.rootDir, wsID))
	prefix := filepath.Clean(s.rootDir) + string(filepath.Separator)
	if !strings.HasPrefix(full, prefix) {
		return "", errors.New("workspace path escapes root")
	}
	if info, err := os.Lstat(full); err == nil && (info.Mode()&os.ModeSymlink != 0) {
		return "", errors.New("symlink workspace directories are disallowed")
	}
	return full, nil
}

func resolveSafeFileInWorkspace(wsDir, relPath string) (string, string, error) {
	normRel, err := prover.NormalizeWorkspacePath(relPath)
	if err != nil {
		return "", "", err
	}
	cleanWs := filepath.Clean(wsDir)
	full := filepath.Clean(filepath.Join(cleanWs, filepath.FromSlash(normRel)))
	prefix := cleanWs + string(filepath.Separator)
	if !strings.HasPrefix(full, prefix) {
		return "", "", errors.New("file path escapes workspace directory")
	}
	cur := cleanWs
	for _, seg := range strings.Split(normRel, "/") {
		cur = filepath.Join(cur, seg)
		info, statErr := os.Lstat(cur)
		if statErr != nil {
			if os.IsNotExist(statErr) {
				break
			}
			return "", "", errors.New("unable to access workspace path")
		}
		if info.Mode()&os.ModeSymlink != 0 {
			return "", "", errors.New("symlinks inside workspace are disallowed")
		}
	}
	return normRel, full, nil
}

func sourceStem(normSrcPath string) string {
	return strings.TrimSuffix(normSrcPath, path.Ext(normSrcPath))
}

// SidecarRelPathForSource returns the canonical `.proof-forest.json` sidecar path for a normalized source path.
func SidecarRelPathForSource(normSrcPath string) string {
	return sourceStem(normSrcPath) + SidecarExt
}

// qualifiedSidecarRelPathForSource returns `<file>.<ext>.proof-forest.json` used to disambiguate
// sidecars when multiple prover files share the same stem in a folder (e.g. `Demo.lean` and `Demo.v`).
func qualifiedSidecarRelPathForSource(normSrcPath string) string {
	return normSrcPath + SidecarExt
}

func findSiblingSourcesOnDisk(wsDir, normSrcPath string) []string {
	if wsDir == "" {
		return nil
	}
	stem := sourceStem(normSrcPath)
	var siblings []string
	for _, ext := range prover.SupportedExtensions() {
		cand := stem + ext
		if strings.EqualFold(cand, normSrcPath) {
			continue
		}
		_, fullCand, err := resolveSafeFileInWorkspace(wsDir, cand)
		if err != nil {
			continue
		}
		if info, stErr := os.Lstat(fullCand); stErr == nil && info.Mode().IsRegular() {
			siblings = append(siblings, cand)
		}
	}
	return siblings
}

func hasStemCollision(wsDir, normSrcPath string, incomingPaths map[string]bool) (bool, []string) {
	stem := sourceStem(normSrcPath)
	collides := false
	for other := range incomingPaths {
		if !strings.EqualFold(other, normSrcPath) && sourceStem(other) == stem {
			collides = true
			break
		}
	}
	diskSibs := findSiblingSourcesOnDisk(wsDir, normSrcPath)
	if len(diskSibs) > 0 {
		collides = true
	}
	return collides, diskSibs
}

func existingSidecarsForSourceOnDisk(wsDir, normSrcPath string) []string {
	if wsDir == "" {
		return nil
	}
	var out []string
	qualRel := qualifiedSidecarRelPathForSource(normSrcPath)
	if _, fullQual, err := resolveSafeFileInWorkspace(wsDir, qualRel); err == nil {
		if info, stErr := os.Lstat(fullQual); stErr == nil && info.Mode().IsRegular() {
			out = append(out, fullQual)
		}
	}
	if len(findSiblingSourcesOnDisk(wsDir, normSrcPath)) == 0 {
		legRel := SidecarRelPathForSource(normSrcPath)
		if _, fullLeg, err := resolveSafeFileInWorkspace(wsDir, legRel); err == nil {
			if info, stErr := os.Lstat(fullLeg); stErr == nil && info.Mode().IsRegular() {
				out = append(out, fullLeg)
			}
		}
	}
	return out
}

// SourceMapFromEntries builds a `path -> source` map from workspace file entries.
func SourceMapFromEntries(files []WorkspaceFileEntry) map[string]string {
	out := make(map[string]string, len(files))
	for _, f := range files {
		out[f.Path] = f.Source
	}
	return out
}

// ReadWorkspaceLakeOptions statically reads any `leanOptions` declared in a persisted workspace's
// `lakefile.toml` or `lakefile.lean` (for example, in Git-cloned Lake repositories) without executing code.
func (s *WorkspaceStore) ReadWorkspaceLakeOptions(ctx context.Context, wsID string) []prover.LakeOptionEntry {
	if err := checkStoreContext(ctx); err != nil || s == nil || s.rootDir == "" || wsID == "" {
		return nil
	}
	if _, isSys := s.systemSnaps[wsID]; isSys {
		return nil
	}
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, false)
	if err != nil {
		return nil
	}
	defer unlock()

	readCap := func(name string) string {
		full := filepath.Join(wsDir, name)
		info, lErr := os.Lstat(full)
		if lErr != nil || !info.Mode().IsRegular() {
			return ""
		}
		f, oErr := os.Open(full)
		if oErr != nil {
			return ""
		}
		defer f.Close()
		b, _ := io.ReadAll(io.LimitReader(f, 64<<10))
		return strings.TrimSpace(string(b))
	}
	tomlTxt := readCap("lakefile.toml")
	leanTxt := readCap("lakefile.lean")
	if tomlTxt == "" && leanTxt == "" {
		return nil
	}
	return prover.ParseLakeProjectMetadata(tomlTxt, leanTxt).LeanOptions
}

func (s *WorkspaceStore) writeWorkspaceFile(wsDir, rawSrcPath, source string, layout *prover.SidecarLayout, updateLayout bool) error {
	pw, err := buildProjectedFileWrite(rawSrcPath, source, layout, updateLayout)
	if err != nil {
		return err
	}
	if err := validateProjectedFilesystemCollisions(wsDir, []string{pw.normPath}, map[string]projectedFileWrite{pw.normPath: pw}); err != nil {
		return err
	}
	return s.writeProjectedWorkspaceFile(wsDir, pw, nil)
}

func (s *WorkspaceStore) writeProjectedWorkspaceFile(wsDir string, pw projectedFileWrite, incomingPaths map[string]bool) error {
	_, fullSrc, err := resolveSafeFileInWorkspace(wsDir, pw.normPath)
	if err != nil {
		return err
	}
	_, preStatErr := os.Lstat(fullSrc)
	wasNewFile := os.IsNotExist(preStatErr)

	collides, diskSibs := hasStemCollision(wsDir, pw.normPath, incomingPaths)
	if collides && wasNewFile && len(diskSibs) == 1 {
		// Migrate the sole pre-existing sibling's `<Stem>.proof-forest.json` to `<Stem>.<sibExt>.proof-forest.json`
		// before writing the colliding language file so neither language overwrites the other's layout.
		legRel := SidecarRelPathForSource(pw.normPath)
		sibQualRel := qualifiedSidecarRelPathForSource(diskSibs[0])
		if _, fullLeg, e1 := resolveSafeFileInWorkspace(wsDir, legRel); e1 == nil {
			if _, fullSibQual, e2 := resolveSafeFileInWorkspace(wsDir, sibQualRel); e2 == nil {
				if _, stLeg := os.Lstat(fullLeg); stLeg == nil {
					if _, stQual := os.Lstat(fullSibQual); os.IsNotExist(stQual) {
						_ = os.Rename(fullLeg, fullSibQual)
					}
				}
			}
		}
	}

	if err := os.MkdirAll(filepath.Dir(fullSrc), 0o755); err != nil {
		return err
	}
	if err := atomicWriteFile(fullSrc, pw.cleanContent); err != nil {
		return err
	}

	if !pw.updateLayout {
		return nil
	}

	scRel := SidecarRelPathForSource(pw.normPath)
	if collides {
		scRel = qualifiedSidecarRelPathForSource(pw.normPath)
	} else {
		// Clean up any stale extension-qualified sidecar if a sibling was previously removed.
		if _, fullQual, qErr := resolveSafeFileInWorkspace(wsDir, qualifiedSidecarRelPathForSource(pw.normPath)); qErr == nil {
			_ = os.Remove(fullQual)
		}
	}
	_, fullSidecar, err := resolveSafeFileInWorkspace(wsDir, scRel)
	if err != nil {
		return err
	}
	if len(pw.sidecarContent) > 0 {
		if err := atomicWriteFile(fullSidecar, pw.sidecarContent); err != nil {
			return err
		}
	} else {
		if err := os.Remove(fullSidecar); err != nil && !os.IsNotExist(err) {
			return err
		}
	}
	return nil
}

func ensureSafeWriteTarget(targetPath string) error {
	if info, err := os.Lstat(targetPath); err == nil {
		if info.Mode()&os.ModeSymlink != 0 {
			return errors.New("symlinks inside workspace are disallowed")
		}
		if info.IsDir() {
			return errors.New("target file path conflicts with an existing directory")
		}
	} else if !os.IsNotExist(err) {
		return errors.New("unable to inspect target file path")
	}
	return nil
}

func atomicWriteFile(targetPath string, content []byte) error {
	if err := ensureSafeWriteTarget(targetPath); err != nil {
		return err
	}
	dir := filepath.Dir(targetPath)
	tmp, err := os.CreateTemp(dir, ".proof-forest-tmp-*")
	if err != nil {
		if sErr := ensureSafeWriteTarget(targetPath); sErr != nil {
			return sErr
		}
		return os.WriteFile(targetPath, content, 0o644)
	}
	tmpName := tmp.Name()
	if _, wErr := tmp.Write(content); wErr != nil {
		_ = tmp.Close()
		_ = os.Remove(tmpName)
		return wErr
	}
	if cErr := tmp.Close(); cErr != nil {
		_ = os.Remove(tmpName)
		return cErr
	}
	_ = os.Chmod(tmpName, 0o644)
	if err := ensureSafeWriteTarget(targetPath); err != nil {
		_ = os.Remove(tmpName)
		return err
	}
	if rErr := os.Rename(tmpName, targetPath); rErr != nil {
		_ = os.Remove(tmpName)
		if sErr := ensureSafeWriteTarget(targetPath); sErr != nil {
			return sErr
		}
		return os.WriteFile(targetPath, content, 0o644)
	}
	return nil
}

func externalProjectMetaPath(wsDir, wsID string) string {
	id := strings.TrimSpace(wsID)
	if id == "" {
		id = filepath.Base(filepath.Clean(wsDir))
	}
	return filepath.Join(filepath.Dir(filepath.Clean(wsDir)), ".meta", id+".json")
}

func removeExternalProjectMetaFile(wsDir, wsID string) error {
	return os.Remove(externalProjectMetaPath(wsDir, wsID))
}

func migrateLegacyProjectMetaFile(wsDir string, meta WorkspaceMeta) {
	legPath := filepath.Join(wsDir, projectMetaFilename)
	if _, err := os.Lstat(legPath); err != nil {
		return
	}
	if wErr := writeProjectMetaFile(wsDir, meta); wErr == nil {
		_ = os.Remove(legPath)
	}
}

func syncBasicGitFlagsOnMeta(wsDir string, meta *WorkspaceMeta) {
	if meta == nil {
		return
	}
	if !vcs.IsGitWorktree(wsDir) {
		meta.VCSMode = ""
		meta.GitBranch = ""
		meta.GitRemoteURL = ""
		meta.SidecarTracked = nil
		return
	}
	meta.VCSMode = "git"
	tracked := vcs.IsSidecarTracked(wsDir)
	meta.SidecarTracked = &tracked
	if headBytes, err := os.ReadFile(filepath.Join(wsDir, ".git", "HEAD")); err == nil {
		headLine := strings.TrimSpace(string(headBytes))
		if strings.HasPrefix(headLine, "ref: refs/heads/") {
			meta.GitBranch = strings.TrimSpace(strings.TrimPrefix(headLine, "ref: refs/heads/"))
		} else if len(headLine) >= 7 {
			meta.GitBranch = headLine[:7]
		}
	}
}

func readProjectMetaFile(wsDir, wsID string) WorkspaceMeta {
	var raw WorkspaceMeta
	extPath := externalProjectMetaPath(wsDir, wsID)
	if b, err := os.ReadFile(extPath); err == nil {
		_ = json.Unmarshal(b, &raw)
	} else if legBytes, legErr := os.ReadFile(filepath.Join(wsDir, projectMetaFilename)); legErr == nil {
		_ = json.Unmarshal(legBytes, &raw)
	}
	raw.ID = wsID
	raw.Title = strings.TrimSpace(raw.Title)
	if raw.Title == "" {
		raw.Title = wsID
	}
	raw.OwnerID = strings.TrimSpace(raw.OwnerID)
	raw.OwnerDisplay = SanitizeDisplayLabel(raw.OwnerDisplay)
	if raw.Visibility == "" {
		raw.Visibility = VisibilityPrivate
	}
	raw.CanWrite = false
	return raw
}

func writeProjectMetaFile(wsDir string, meta WorkspaceMeta) error {
	extPath := externalProjectMetaPath(wsDir, meta.ID)
	if err := os.MkdirAll(filepath.Dir(extPath), 0o755); err != nil {
		return err
	}
	vis, err := NormalizeVisibility(meta.Visibility)
	if err != nil {
		vis = VisibilityPrivate
	}
	meta.OwnerID = strings.TrimSpace(meta.OwnerID)
	meta.OwnerDisplay = SanitizeDisplayLabel(meta.OwnerDisplay)
	meta.OwnerLabel = ""
	meta.Visibility = vis
	meta.CanWrite = false
	disk := struct {
		WorkspaceMeta
		CanWrite bool `json:"canWrite,omitempty"`
	}{WorkspaceMeta: meta}
	b, err := json.MarshalIndent(disk, "", "  ")
	if err != nil {
		return err
	}
	if err := atomicWriteFile(extPath, append(b, '\n')); err != nil {
		return err
	}
	_ = os.Remove(filepath.Join(wsDir, projectMetaFilename))
	return nil
}

type discoveredWorkspaceFile struct {
	relPOSIX string
	fullPath string
}

func (s *WorkspaceStore) scanWorkspaceFilePaths(wsDir string) ([]discoveredWorkspaceFile, error) {
	var found []discoveredWorkspaceFile
	err := filepath.WalkDir(wsDir, func(curPath string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return nil
		}
		if curPath == wsDir {
			return nil
		}
		name := d.Name()
		if strings.HasPrefix(name, ".") {
			if d.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		if d.Type()&os.ModeSymlink != 0 {
			if d.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		if d.IsDir() {
			lower := strings.ToLower(name)
			if lower == "build" || lower == "node_modules" {
				return filepath.SkipDir
			}
			return nil
		}
		if !prover.HasSupportedExtension(name) {
			return nil
		}

		relOS, rErr := filepath.Rel(wsDir, curPath)
		if rErr != nil {
			return nil
		}
		relPOSIX, nErr := prover.NormalizeSourceWorkspacePath(filepath.ToSlash(relOS))
		if nErr != nil {
			return nil
		}
		found = append(found, discoveredWorkspaceFile{
			relPOSIX: relPOSIX,
			fullPath: curPath,
		})
		return nil
	})
	if err != nil {
		return nil, err
	}
	sort.Slice(found, func(i, j int) bool {
		return found[i].relPOSIX < found[j].relPOSIX
	})
	return found, nil
}

func (s *WorkspaceStore) scanWorkspaceFiles(wsDir string) ([]WorkspaceFileEntry, error) {
	paths, err := s.scanWorkspaceFilePaths(wsDir)
	if err != nil {
		return nil, err
	}
	stemCounts := make(map[string]int, len(paths))
	for _, item := range paths {
		stemCounts[sourceStem(item.relPOSIX)]++
	}
	tryReadSidecar := func(scRel string) *prover.SidecarLayout {
		if _, scFull, scErr := resolveSafeFileInWorkspace(wsDir, scRel); scErr == nil {
			if scBytes, sErr := os.ReadFile(scFull); sErr == nil {
				var parsed prover.SidecarLayout
				if json.Unmarshal(scBytes, &parsed) == nil {
					return &parsed
				}
			}
		}
		return nil
	}

	files := make([]WorkspaceFileEntry, 0, len(paths))
	for _, item := range paths {
		rawBytes, readErr := os.ReadFile(item.fullPath)
		if readErr != nil {
			continue
		}
		rawStr := string(rawBytes)
		layout := tryReadSidecar(qualifiedSidecarRelPathForSource(item.relPOSIX))
		if layout == nil && stemCounts[sourceStem(item.relPOSIX)] == 1 {
			layout = tryReadSidecar(SidecarRelPathForSource(item.relPOSIX))
		}
		if layout == nil {
			layout = prover.ExtractEmbeddedLayout(item.relPOSIX, rawStr)
		}
		cleanSrc := prover.StripEmbeddedLayout(item.relPOSIX, rawStr)
		files = append(files, WorkspaceFileEntry{
			Path:   item.relPOSIX,
			Source: cleanSrc,
			Layout: layout,
		})
	}
	return files, nil
}

func (s *WorkspaceStore) readWorkspaceSourcesOnly(wsDir string) (map[string]string, error) {
	paths, err := s.scanWorkspaceFilePaths(wsDir)
	if err != nil {
		return nil, err
	}
	out := make(map[string]string, len(paths))
	for _, item := range paths {
		rawBytes, readErr := os.ReadFile(item.fullPath)
		if readErr != nil {
			continue
		}
		out[item.relPOSIX] = prover.StripEmbeddedLayout(item.relPOSIX, string(rawBytes))
	}
	return out, nil
}

func (s *WorkspaceStore) ListWorkspaces(ctx context.Context, p Principal) ([]WorkspaceMeta, error) {
	res, err := s.QueryWorkspaces(ctx, p, WorkspaceQueryOptions{Scope: "quick"})
	if err != nil {
		return nil, err
	}
	return res.Workspaces, nil
}

func (s *WorkspaceStore) CreateWorkspace(ctx context.Context, ownerID, title string) (*WorkspaceSnapshot, error) {
	return s.CreateWorkspaceWithEnvironment(ctx, ownerID, title, "", "Main.lean", defaultStarterLeanSource)
}

func (s *WorkspaceStore) CreateWorkspaceWithEnvironment(ctx context.Context, ownerID, title, envID, starterPath, starterSource string) (*WorkspaceSnapshot, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, err
	}
	if !s.sharedMode && ownerID == "" {
		ownerID = OwnerLocal
	}
	cleanTitle := strings.TrimSpace(title)
	if cleanTitle == "" {
		cleanTitle = "New Proof Workspace"
	}
	initPath := strings.TrimSpace(starterPath)
	if initPath == "" {
		initPath = "Main.lean"
	}
	normInitPath, pErr := prover.NormalizeSourceWorkspacePath(initPath)
	if pErr != nil {
		normInitPath = "Main.lean"
	}
	initSrc := starterSource
	if strings.TrimSpace(initSrc) == "" {
		initSrc = prover.LanguageForFilename(normInitPath).StarterSource
	}
	wsID, wsDir, commit, abort, err := s.reserveNewWorkspaceLock(cleanTitle, ownerID)
	if err != nil {
		return nil, err
	}
	if err := os.MkdirAll(wsDir, 0o755); err != nil {
		abort()
		return nil, err
	}
	if err := s.writeWorkspaceFile(wsDir, normInitPath, initSrc, nil, true); err != nil {
		abort()
		return nil, err
	}

	meta := WorkspaceMeta{
		ID:            wsID,
		Title:         cleanTitle,
		EnvironmentID: strings.TrimSpace(envID),
		OwnerID:       ownerID,
		Visibility:    VisibilityPrivate,
		ActiveFile:    normInitPath,
		FileCount:     1,
		UpdatedAt:     time.Now().UTC().Format(time.RFC3339),
	}
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		abort()
		return nil, err
	}
	snap, lErr := s.loadWorkspaceFromDir(wsID, wsDir)
	if lErr != nil {
		abort()
		return nil, lErr
	}
	commit(snap.WorkspaceMeta)
	return snap, nil
}

// ForkWorkspace duplicates a readable workspace (either an embedded system sample or an existing workspace)
// into a caller-owned `private` workspace, optionally applying any unsaved playground edits (`overrides`).
func (s *WorkspaceStore) ForkWorkspace(ctx context.Context, sourceWsID, newOwnerID, customTitle, activeFile string, overrides []BatchFileUpdate) (*WorkspaceSnapshot, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, err
	}
	if s.readOnlyDisk {
		return nil, ErrWorkspaceReadOnly
	}
	if !s.sharedMode && newOwnerID == "" {
		newOwnerID = OwnerLocal
	}
	if s.maxFilesPerWorkspace > 0 && len(overrides) > s.maxFilesPerWorkspace {
		return nil, fmt.Errorf("too many override files in fork payload (max %d)", s.maxFilesPerWorkspace)
	}

	srcSnap, err := s.LoadWorkspace(ctx, sourceWsID)
	if err != nil {
		return nil, err
	}

	mergedByPath := make(map[string]WorkspaceFileEntry, len(srcSnap.Files)+len(overrides))
	order := make([]string, 0, len(srcSnap.Files)+len(overrides))
	for _, f := range srcSnap.Files {
		mergedByPath[f.Path] = f
		order = append(order, f.Path)
	}
	for _, ov := range overrides {
		normPath, nErr := prover.NormalizeSourceWorkspacePath(ov.Path)
		if nErr != nil {
			return nil, nErr
		}
		prev, existed := mergedByPath[normPath]
		layout := prev.Layout
		if ov.UpdateLayout || ov.Layout != nil {
			layout = ov.Layout
		}
		mergedByPath[normPath] = WorkspaceFileEntry{
			Path:   normPath,
			Source: ov.Source,
			Layout: layout,
		}
		if !existed {
			order = append(order, normPath)
		}
	}
	sort.Strings(order)

	projected := make(map[string]projectedFileWrite, len(mergedByPath))
	incomingPaths := make(map[string]bool, len(mergedByPath))
	for _, relPath := range order {
		ent := mergedByPath[relPath]
		pw, pErr := buildProjectedFileWrite(ent.Path, ent.Source, ent.Layout, true)
		if pErr != nil {
			return nil, pErr
		}
		projected[relPath] = pw
		incomingPaths[relPath] = true
	}
	if err := validateProjectedFilesystemCollisions("", order, projected); err != nil {
		return nil, err
	}
	if err := s.checkProjectedWorkspaceLimits("", projected); err != nil {
		return nil, err
	}

	forkTitle := strings.TrimSpace(customTitle)
	if forkTitle == "" {
		baseTitle := strings.TrimSpace(srcSnap.Title)
		if baseTitle == "" {
			baseTitle = sourceWsID
		}
		if !strings.HasSuffix(baseTitle, " (Fork)") {
			forkTitle = baseTitle + " (Fork)"
		} else {
			forkTitle = baseTitle
		}
	}

	newID, wsDir, commit, abort, err := s.reserveNewWorkspaceLock(forkTitle, newOwnerID)
	if err != nil {
		return nil, err
	}
	if err := os.MkdirAll(wsDir, 0o755); err != nil {
		abort()
		return nil, err
	}

	for _, relPath := range order {
		if err := s.writeProjectedWorkspaceFile(wsDir, projected[relPath], incomingPaths); err != nil {
			abort()
			return nil, err
		}
	}

	chosenActive := srcSnap.ActiveFile
	if strings.TrimSpace(activeFile) != "" {
		if normAct, aErr := prover.NormalizeSourceWorkspacePath(activeFile); aErr == nil {
			if _, ok := mergedByPath[normAct]; ok {
				chosenActive = normAct
			}
		}
	}
	if _, ok := mergedByPath[chosenActive]; !ok && len(order) > 0 {
		chosenActive = order[0]
	}

	meta := WorkspaceMeta{
		ID:            newID,
		Title:         forkTitle,
		Description:   srcSnap.Description,
		TemplateID:    srcSnap.TemplateID,
		EnvironmentID: srcSnap.EnvironmentID,
		OwnerID:       newOwnerID,
		Visibility:    VisibilityPrivate,
		ActiveFile:    chosenActive,
		FileCount:     len(order),
		UpdatedAt:     time.Now().UTC().Format(time.RFC3339),
	}
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		abort()
		return nil, err
	}
	snap, lErr := s.loadWorkspaceFromDir(newID, wsDir)
	if lErr != nil {
		abort()
		return nil, lErr
	}
	commit(snap.WorkspaceMeta)
	return snap, nil
}

func (s *WorkspaceStore) LoadWorkspace(ctx context.Context, wsID string) (*WorkspaceSnapshot, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, err
	}
	if sysSnap, ok := s.systemSnaps[wsID]; ok {
		return cloneWorkspaceSnapshot(sysSnap), nil
	}
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, false)
	if err != nil {
		return nil, err
	}
	defer unlock()
	return s.loadWorkspaceFromDir(wsID, wsDir)
}

func (s *WorkspaceStore) loadWorkspaceFromDir(wsID, wsDir string) (*WorkspaceSnapshot, error) {
	return s.loadWorkspaceFromDirWithMeta(wsID, wsDir, nil)
}

func (s *WorkspaceStore) loadWorkspaceFromDirWithMeta(wsID, wsDir string, preloadedMeta *WorkspaceMeta) (*WorkspaceSnapshot, error) {
	files, err := s.scanWorkspaceFiles(wsDir)
	if err != nil {
		return nil, err
	}
	isGit := vcs.IsGitWorktree(wsDir)
	if len(files) == 0 && !isGit {
		files = []WorkspaceFileEntry{{Path: "Main.lean", Source: defaultStarterLeanSource}}
	}

	var meta WorkspaceMeta
	if preloadedMeta != nil {
		meta = *preloadedMeta
	} else {
		meta = readProjectMetaFile(wsDir, wsID)
	}
	if !s.sharedMode && meta.OwnerID == "" {
		meta.OwnerID = OwnerLocal
	}
	meta.FileCount = len(files)
	if len(files) > 0 {
		if !containsFilePath(files, meta.ActiveFile) {
			meta.ActiveFile = files[0].Path
		}
	} else {
		meta.ActiveFile = ""
	}
	syncBasicGitFlagsOnMeta(wsDir, &meta)

	return &WorkspaceSnapshot{
		WorkspaceMeta: meta,
		Files:         files,
	}, nil
}

func (s *WorkspaceStore) UpdateWorkspaceMeta(ctx context.Context, wsID, newTitle, activeFile, visibility string) (*WorkspaceSnapshot, error) {
	return s.UpdateWorkspaceMetaWithEnvironment(ctx, wsID, newTitle, activeFile, visibility, nil)
}

func (s *WorkspaceStore) UpdateWorkspaceMetaWithEnvironment(ctx context.Context, wsID, newTitle, activeFile, visibility string, envID *string) (*WorkspaceSnapshot, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, err
	}
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return nil, err
	}
	defer unlock()

	meta := readProjectMetaFile(wsDir, wsID)
	if strings.TrimSpace(newTitle) != "" {
		meta.Title = strings.TrimSpace(newTitle)
	}
	if envID != nil {
		meta.EnvironmentID = strings.TrimSpace(*envID)
	}
	if strings.TrimSpace(visibility) != "" {
		normVis, vErr := NormalizeVisibility(visibility)
		if vErr != nil {
			return nil, vErr
		}
		if (normVis == VisibilityMembers || normVis == VisibilityPublic) && !s.allowPublicListing {
			return nil, ErrPublicListingDisabled
		}
		meta.Visibility = normVis
	}
	if strings.TrimSpace(activeFile) != "" {
		norm, nErr := prover.NormalizeSourceWorkspacePath(activeFile)
		if nErr != nil {
			return nil, nErr
		}
		paths, sErr := s.scanWorkspaceFilePaths(wsDir)
		if sErr != nil {
			return nil, sErr
		}
		if !containsDiscoveredPath(paths, norm) {
			return nil, fmt.Errorf("active file %q does not exist in workspace", norm)
		}
		meta.ActiveFile = norm
	}
	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		return nil, err
	}
	snap, err := s.loadWorkspaceFromDirWithMeta(wsID, wsDir, &meta)
	if err != nil {
		return nil, err
	}
	s.setMetaIndex(wsID, snap.WorkspaceMeta)
	return snap, nil
}

func (s *WorkspaceStore) DeleteWorkspace(ctx context.Context, wsID string) error {
	if err := checkStoreContext(ctx); err != nil {
		return err
	}
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return err
	}

	if err := os.RemoveAll(wsDir); err != nil {
		unlock()
		return err
	}
	_ = removeExternalProjectMetaFile(wsDir, wsID)
	_ = s.removeWorkspaceForestCacheDir(wsID)

	s.indexMu.Lock()
	delete(s.metaIndex, wsID)
	delete(s.wsLocks, wsID)
	s.indexMu.Unlock()
	unlock()
	return nil
}

// SaveSourceOnly persists mutated source code without touching or deleting an existing `.proof-forest.json` sidecar.
func (s *WorkspaceStore) SaveSourceOnly(ctx context.Context, wsID, relPath, source string, setActive bool) (*WorkspaceSnapshot, string, error) {
	snap, savedPaths, err := s.SaveFiles(ctx, wsID, []BatchFileUpdate{{
		Path:         relPath,
		Source:       source,
		UpdateLayout: false,
	}}, relPath, setActive)
	if err != nil || len(savedPaths) == 0 {
		return nil, "", err
	}
	return snap, savedPaths[0], nil
}

// SaveFiles atomically validates and persists multiple workspace files under that workspace's lock.
// Files with `UpdateLayout == false && Layout == nil` preserve any existing `.proof-forest.json` sidecar untouched.
func (s *WorkspaceStore) SaveFiles(ctx context.Context, wsID string, updates []BatchFileUpdate, activeFile string, setActive bool) (*WorkspaceSnapshot, []string, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, nil, err
	}
	if len(updates) == 0 {
		return nil, nil, errors.New("files batch cannot be empty")
	}

	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return nil, nil, err
	}
	defer unlock()

	type validatedItem struct {
		normPath     string
		source       string
		layout       *prover.SidecarLayout
		updateLayout bool
	}

	validated := make([]validatedItem, 0, len(updates))
	seen := make(map[string]int, len(updates))
	for _, u := range updates {
		normSrc, nErr := prover.NormalizeSourceWorkspacePath(u.Path)
		if nErr != nil {
			return nil, nil, nErr
		}
		if _, _, sErr := resolveSafeFileInWorkspace(wsDir, normSrc); sErr != nil {
			return nil, nil, sErr
		}
		item := validatedItem{
			normPath:     normSrc,
			source:       u.Source,
			layout:       u.Layout,
			updateLayout: u.UpdateLayout || u.Layout != nil,
		}
		if prevIdx, dup := seen[normSrc]; dup {
			validated[prevIdx] = item
		} else {
			seen[normSrc] = len(validated)
			validated = append(validated, item)
		}
	}

	var normActive string
	if strings.TrimSpace(activeFile) != "" {
		na, aErr := prover.NormalizeSourceWorkspacePath(activeFile)
		if aErr != nil {
			return nil, nil, aErr
		}
		if _, _, sErr := resolveSafeFileInWorkspace(wsDir, na); sErr != nil {
			return nil, nil, sErr
		}
		normActive = na
	}

	projected := make(map[string]projectedFileWrite, len(validated))
	incomingPaths := make(map[string]bool, len(validated))
	order := make([]string, 0, len(validated))
	for _, item := range validated {
		pw, pErr := buildProjectedFileWrite(item.normPath, item.source, item.layout, item.updateLayout)
		if pErr != nil {
			return nil, nil, pErr
		}
		projected[item.normPath] = pw
		incomingPaths[item.normPath] = true
		order = append(order, item.normPath)
	}
	if err := validateProjectedFilesystemCollisions(wsDir, order, projected); err != nil {
		return nil, nil, err
	}
	if err := s.checkProjectedWorkspaceLimits(wsDir, projected); err != nil {
		return nil, nil, err
	}

	savedPaths := make([]string, 0, len(validated))
	for _, item := range validated {
		if err := s.writeProjectedWorkspaceFile(wsDir, projected[item.normPath], incomingPaths); err != nil {
			return nil, nil, err
		}
		savedPaths = append(savedPaths, item.normPath)
	}

	meta := readProjectMetaFile(wsDir, wsID)
	if (setActive && normActive != "") || meta.ActiveFile == "" {
		if normActive != "" {
			meta.ActiveFile = normActive
		} else if len(savedPaths) > 0 {
			meta.ActiveFile = savedPaths[0]
		}
	}
	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		return nil, nil, err
	}

	snap, err := s.loadWorkspaceFromDirWithMeta(wsID, wsDir, &meta)
	if err != nil {
		return nil, nil, err
	}
	s.setMetaIndex(wsID, snap.WorkspaceMeta)
	return snap, savedPaths, nil
}

func (s *WorkspaceStore) RenameEntry(ctx context.Context, wsID, oldPath, newPath string) (*WorkspaceSnapshot, string, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, "", err
	}
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return nil, "", err
	}
	defer unlock()

	normOld, fullOld, err := resolveSafeFileInWorkspace(wsDir, oldPath)
	if err != nil {
		return nil, "", err
	}
	if strings.HasSuffix(strings.ToLower(normOld), SidecarExt) {
		return nil, "", errors.New("layout sidecar files cannot be renamed directly")
	}
	info, err := os.Stat(fullOld)
	if err != nil {
		normOldSrc, nErr := prover.NormalizeSourceWorkspacePath(oldPath)
		if nErr != nil {
			return nil, "", fmt.Errorf("source path %q not found", oldPath)
		}
		normOld, fullOld, err = resolveSafeFileInWorkspace(wsDir, normOldSrc)
		if err != nil {
			return nil, "", err
		}
		info, err = os.Stat(fullOld)
		if err != nil {
			return nil, "", fmt.Errorf("source path %q not found", oldPath)
		}
	}

	meta := readProjectMetaFile(wsDir, wsID)
	var resultingPath string

	if info.IsDir() {
		normNewDir, fullNewDir, dErr := resolveSafeFileInWorkspace(wsDir, newPath)
		if dErr != nil {
			return nil, "", dErr
		}
		if normNewDir == normOld {
			snap, lErr := s.loadWorkspaceFromDirWithMeta(wsID, wsDir, &meta)
			return snap, normNewDir, lErr
		}
		if strings.HasPrefix(normNewDir, normOld+"/") {
			return nil, "", fmt.Errorf("cannot move folder %q inside itself", normOld)
		}
		if destInfo, existsErr := os.Stat(fullNewDir); existsErr == nil && !os.SameFile(info, destInfo) {
			return nil, "", fmt.Errorf("destination %q already exists", normNewDir)
		}
		if err := os.MkdirAll(filepath.Dir(fullNewDir), 0o755); err != nil {
			return nil, "", err
		}
		if err := os.Rename(fullOld, fullNewDir); err != nil {
			return nil, "", err
		}
		cleanupEmptyParents(wsDir, filepath.Dir(fullOld))
		if strings.HasPrefix(meta.ActiveFile, normOld+"/") {
			meta.ActiveFile = normNewDir + strings.TrimPrefix(meta.ActiveFile, normOld)
		}
		resultingPath = normNewDir
	} else {
		if !prover.HasSupportedExtension(normOld) {
			return nil, "", fmt.Errorf("only proof source files can be renamed (%q)", normOld)
		}
		normNewSrc, nErr := prover.NormalizeSourceWorkspacePath(newPath)
		if nErr != nil {
			return nil, "", nErr
		}
		_, fullNewSrc, fErr := resolveSafeFileInWorkspace(wsDir, normNewSrc)
		if fErr != nil {
			return nil, "", fErr
		}
		if normOld == normNewSrc {
			snap, lErr := s.loadWorkspaceFromDirWithMeta(wsID, wsDir, &meta)
			return snap, normNewSrc, lErr
		}
		if destInfo, existsErr := os.Stat(fullNewSrc); existsErr == nil && !os.SameFile(info, destInfo) {
			return nil, "", fmt.Errorf("file %q already exists", normNewSrc)
		}
		oldSidecars := existingSidecarsForSourceOnDisk(wsDir, normOld)
		var fullOldSc string
		if len(oldSidecars) > 0 {
			fullOldSc = oldSidecars[0]
		}

		if err := os.MkdirAll(filepath.Dir(fullNewSrc), 0o755); err != nil {
			return nil, "", err
		}
		if err := os.Rename(fullOld, fullNewSrc); err != nil {
			return nil, "", err
		}

		// Disambiguate any pre-existing legacy `<stem>.proof-forest.json` belonging to a sibling with a different
		// extension (e.g. `Demo.lean` + `Demo.proof-forest.json` when renaming `Other.v` -> `Demo.v`), even when
		// the renamed file itself had no sidecar.
		newSibs := findSiblingSourcesOnDisk(wsDir, normNewSrc)
		if len(newSibs) == 1 {
			legRel := SidecarRelPathForSource(normNewSrc)
			sibQualRel := qualifiedSidecarRelPathForSource(newSibs[0])
			if _, fullLeg, e1 := resolveSafeFileInWorkspace(wsDir, legRel); e1 == nil {
				if _, fullSibQual, e2 := resolveSafeFileInWorkspace(wsDir, sibQualRel); e2 == nil {
					if fullLeg != fullOldSc {
						if _, stLeg := os.Lstat(fullLeg); stLeg == nil {
							if _, stQual := os.Lstat(fullSibQual); os.IsNotExist(stQual) {
								_ = os.Rename(fullLeg, fullSibQual)
							}
						}
					}
				}
			}
		}

		if fullOldSc != "" {
			newScRel := SidecarRelPathForSource(normNewSrc)
			if len(newSibs) > 0 {
				newScRel = qualifiedSidecarRelPathForSource(normNewSrc)
			}
			if _, fullNewSc, sErr := resolveSafeFileInWorkspace(wsDir, newScRel); sErr == nil {
				_ = os.Rename(fullOldSc, fullNewSc)
			}
		}

		cleanupEmptyParents(wsDir, filepath.Dir(fullOld))
		if meta.ActiveFile == normOld {
			meta.ActiveFile = normNewSrc
		}
		resultingPath = normNewSrc
	}

	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		return nil, "", err
	}
	snap, err := s.loadWorkspaceFromDirWithMeta(wsID, wsDir, &meta)
	if err != nil {
		return nil, "", err
	}
	s.setMetaIndex(wsID, snap.WorkspaceMeta)
	return snap, resultingPath, nil
}

func (s *WorkspaceStore) DeleteEntry(ctx context.Context, wsID, targetPath string) (*WorkspaceSnapshot, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, err
	}
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return nil, err
	}
	defer unlock()

	normTarget, fullTarget, err := resolveSafeFileInWorkspace(wsDir, targetPath)
	if err != nil {
		return nil, err
	}
	info, err := os.Stat(fullTarget)
	if err != nil {
		return nil, fmt.Errorf("path %q not found", targetPath)
	}

	if info.IsDir() {
		if err := os.RemoveAll(fullTarget); err != nil {
			return nil, err
		}
	} else {
		if err := os.Remove(fullTarget); err != nil {
			return nil, err
		}
		if prover.HasSupportedExtension(normTarget) {
			if _, fullQual, qErr := resolveSafeFileInWorkspace(wsDir, qualifiedSidecarRelPathForSource(normTarget)); qErr == nil {
				_ = os.Remove(fullQual)
			}
			if len(findSiblingSourcesOnDisk(wsDir, normTarget)) == 0 {
				if _, fullSc, sErr := resolveSafeFileInWorkspace(wsDir, SidecarRelPathForSource(normTarget)); sErr == nil {
					_ = os.Remove(fullSc)
				}
			}
		}
	}
	cleanupEmptyParents(wsDir, filepath.Dir(fullTarget))

	paths, _ := s.scanWorkspaceFilePaths(wsDir)
	meta := readProjectMetaFile(wsDir, wsID)
	if len(paths) == 0 && !vcs.IsGitWorktree(wsDir) {
		spec := prover.LanguageForFilename(normTarget)
		if !prover.HasSupportedExtension(normTarget) && strings.Contains(strings.ToLower(meta.EnvironmentID), "rocq") {
			spec = prover.RocqSpec
		}
		ext := ".lean"
		if len(spec.Extensions) > 0 {
			ext = spec.Extensions[0]
		}
		starterName := "Main" + ext
		starterSrc := spec.StarterSource
		if starterSrc == "" {
			starterSrc = defaultStarterLeanSource
		}
		_ = s.writeWorkspaceFile(wsDir, starterName, starterSrc, nil, true)
		paths = []discoveredWorkspaceFile{{relPOSIX: starterName, fullPath: filepath.Join(wsDir, starterName)}}
	}

	if !containsDiscoveredPath(paths, meta.ActiveFile) {
		if len(paths) > 0 {
			meta.ActiveFile = paths[0].relPOSIX
		} else {
			meta.ActiveFile = ""
		}
	}
	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		return nil, err
	}

	snap, err := s.loadWorkspaceFromDirWithMeta(wsID, wsDir, &meta)
	if err != nil {
		return nil, err
	}
	s.setMetaIndex(wsID, snap.WorkspaceMeta)
	return snap, nil
}

func (s *WorkspaceStore) ReadSourceMap(ctx context.Context, wsID string) (map[string]string, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, err
	}
	if sysSnap, ok := s.systemSnaps[wsID]; ok {
		return SourceMapFromEntries(sysSnap.Files), nil
	}
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, false)
	if err != nil {
		return nil, err
	}
	defer unlock()
	return s.readWorkspaceSourcesOnly(wsDir)
}

// ImportEntries creates a new workspace (when `targetWsID == ""`) or merges files into an existing workspace.
func (s *WorkspaceStore) ImportEntries(ctx context.Context, ownerID, title, targetWsID string, entries []WorkspaceFileEntry) (*WorkspaceSnapshot, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, err
	}
	if len(entries) == 0 {
		return nil, errors.New("no valid proof source files found to import")
	}
	if !s.sharedMode && ownerID == "" {
		ownerID = OwnerLocal
	}

	projected := make(map[string]projectedFileWrite, len(entries))
	incomingPaths := make(map[string]bool, len(entries))
	var order []string
	for _, ent := range entries {
		normSrc, nErr := prover.NormalizeSourceWorkspacePath(ent.Path)
		if nErr != nil {
			continue
		}
		pw, pErr := buildProjectedFileWrite(normSrc, ent.Source, ent.Layout, true)
		if pErr != nil {
			return nil, pErr
		}
		if !incomingPaths[normSrc] {
			incomingPaths[normSrc] = true
			order = append(order, normSrc)
		}
		projected[normSrc] = pw
	}
	if len(projected) == 0 {
		return nil, errors.New("no valid source paths in import payload")
	}

	wsID := strings.TrimSpace(targetWsID)
	if wsID == "" {
		if err := validateProjectedFilesystemCollisions("", order, projected); err != nil {
			return nil, err
		}
		if err := s.checkProjectedWorkspaceLimits("", projected); err != nil {
			return nil, err
		}
		cleanTitle := strings.TrimSpace(title)
		if cleanTitle == "" {
			base := path.Base(order[0])
			cleanTitle = strings.TrimSuffix(base, path.Ext(base))
		}
		newID, wsDir, commit, abort, err := s.reserveNewWorkspaceLock(cleanTitle, ownerID)
		if err != nil {
			return nil, err
		}
		if err := os.MkdirAll(wsDir, 0o755); err != nil {
			abort()
			return nil, err
		}
		firstImportedPath, wErr := s.writeProjectedEntriesToDir(wsDir, order, projected, incomingPaths)
		if wErr != nil {
			abort()
			return nil, wErr
		}
		meta := readProjectMetaFile(wsDir, newID)
		if strings.TrimSpace(title) != "" {
			meta.Title = strings.TrimSpace(title)
		} else if strings.TrimSpace(cleanTitle) != "" {
			meta.Title = cleanTitle
		}
		meta.OwnerID = ownerID
		meta.Visibility = VisibilityPrivate
		meta.ActiveFile = firstImportedPath
		meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
		if err := writeProjectMetaFile(wsDir, meta); err != nil {
			abort()
			return nil, err
		}
		snap, lErr := s.loadWorkspaceFromDir(newID, wsDir)
		if lErr != nil {
			abort()
			return nil, lErr
		}
		commit(snap.WorkspaceMeta)
		return snap, nil
	}

	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return nil, err
	}
	defer unlock()

	if err := validateProjectedFilesystemCollisions(wsDir, order, projected); err != nil {
		return nil, err
	}
	if err := s.checkProjectedWorkspaceLimits(wsDir, projected); err != nil {
		return nil, err
	}

	firstImportedPath, wErr := s.writeProjectedEntriesToDir(wsDir, order, projected, incomingPaths)
	if wErr != nil {
		return nil, wErr
	}
	meta := readProjectMetaFile(wsDir, wsID)
	meta.ActiveFile = firstImportedPath
	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		return nil, err
	}
	snap, err := s.loadWorkspaceFromDirWithMeta(wsID, wsDir, &meta)
	if err != nil {
		return nil, err
	}
	s.setMetaIndex(wsID, snap.WorkspaceMeta)
	return snap, nil
}

type projectedFileWrite struct {
	normPath       string
	cleanContent   []byte
	sidecarContent []byte
	updateLayout   bool
}

func buildProjectedFileWrite(rawSrcPath, source string, layout *prover.SidecarLayout, updateLayout bool) (projectedFileWrite, error) {
	normSrc, err := prover.NormalizeSourceWorkspacePath(rawSrcPath)
	if err != nil {
		return projectedFileWrite{}, err
	}
	if layout == nil {
		if extracted := prover.ExtractEmbeddedLayout(normSrc, source); extracted != nil && (updateLayout || extracted.HasContent()) {
			layout = extracted
			updateLayout = true
		}
	}
	cleanSrc := prover.StripEmbeddedLayout(normSrc, source)
	var scContent []byte
	if updateLayout && layout.HasContent() {
		marshaled, mErr := json.MarshalIndent(layout, "", "  ")
		if mErr != nil {
			return projectedFileWrite{}, mErr
		}
		scContent = append(marshaled, '\n')
	}
	return projectedFileWrite{
		normPath:       normSrc,
		cleanContent:   []byte(cleanSrc),
		sidecarContent: scContent,
		updateLayout:   updateLayout,
	}, nil
}

// validateProjectedFilesystemCollisions verifies before touching disk that no incoming file path
// collides with a directory prefix of another incoming file or with an existing file/directory/symlink on disk.
func validateProjectedFilesystemCollisions(wsDir string, order []string, projected map[string]projectedFileWrite) error {
	incomingPaths := make(map[string]bool, len(projected))
	for k := range projected {
		incomingPaths[k] = true
	}

	fileTargets := make([]string, 0, len(order)*2)
	for _, relPath := range order {
		pw := projected[relPath]
		fileTargets = append(fileTargets, pw.normPath)
		if pw.updateLayout {
			collides, _ := hasStemCollision(wsDir, pw.normPath, incomingPaths)
			if collides {
				fileTargets = append(fileTargets, qualifiedSidecarRelPathForSource(pw.normPath))
			} else {
				fileTargets = append(fileTargets, SidecarRelPathForSource(pw.normPath))
			}
		}
	}

	dirAncestors := make(map[string]string, len(fileTargets))
	for _, ft := range fileTargets {
		for dir := path.Dir(ft); dir != "." && dir != "/" && dir != ""; dir = path.Dir(dir) {
			if _, exists := dirAncestors[dir]; !exists {
				dirAncestors[dir] = ft
			}
		}
	}
	for _, ft := range fileTargets {
		if child, isDir := dirAncestors[ft]; isDir {
			return fmt.Errorf("file path %q conflicts with folder path of %q", ft, child)
		}
	}

	if wsDir == "" {
		return nil
	}
	cleanWs := filepath.Clean(wsDir)
	for _, ft := range fileTargets {
		normRel, fullTarget, err := resolveSafeFileInWorkspace(cleanWs, ft)
		if err != nil {
			return err
		}
		segs := strings.Split(normRel, "/")
		cur := cleanWs
		for _, seg := range segs[:len(segs)-1] {
			cur = filepath.Join(cur, seg)
			if info, stErr := os.Lstat(cur); stErr == nil && !info.IsDir() {
				return fmt.Errorf("parent folder of %q conflicts with an existing file", normRel)
			}
		}
		if info, stErr := os.Lstat(fullTarget); stErr == nil && info.IsDir() {
			return fmt.Errorf("file path %q conflicts with an existing folder", normRel)
		}
	}
	return nil
}

func (s *WorkspaceStore) checkProjectedWorkspaceLimits(wsDir string, incoming map[string]projectedFileWrite) error {
	fileCount := len(incoming)
	var totalBytes int64
	for _, pw := range incoming {
		totalBytes += int64(len(pw.cleanContent)) + int64(len(pw.sidecarContent))
	}

	if wsDir != "" {
		existingPaths, err := s.scanWorkspaceFilePaths(wsDir)
		if err != nil {
			return err
		}
		for _, item := range existingPaths {
			if pw, overwritten := incoming[item.relPOSIX]; overwritten {
				if !pw.updateLayout {
					for _, scFull := range existingSidecarsForSourceOnDisk(wsDir, item.relPOSIX) {
						if st, stErr := os.Stat(scFull); stErr == nil {
							totalBytes += st.Size()
						}
					}
				}
				continue
			}
			fileCount++
			if st, stErr := os.Stat(item.fullPath); stErr == nil {
				totalBytes += st.Size()
			}
			for _, scFull := range existingSidecarsForSourceOnDisk(wsDir, item.relPOSIX) {
				if st, stErr := os.Stat(scFull); stErr == nil {
					totalBytes += st.Size()
				}
			}
		}
	}

	if s.maxFilesPerWorkspace > 0 && fileCount > s.maxFilesPerWorkspace {
		return fmt.Errorf("%w: workspace exceeds maximum of %d files", ErrWorkspaceSizeLimit, s.maxFilesPerWorkspace)
	}
	if s.maxWorkspaceBytes > 0 && totalBytes > s.maxWorkspaceBytes {
		return fmt.Errorf("%w: workspace exceeds %s limit", ErrWorkspaceSizeLimit, formatByteLimitLabel(s.maxWorkspaceBytes))
	}
	return nil
}

func formatByteLimitLabel(limitBytes int64) string {
	if limitBytes%(1<<20) == 0 && limitBytes >= (1<<20) {
		return fmt.Sprintf("%d MiB", limitBytes>>20)
	}
	return fmt.Sprintf("%d bytes", limitBytes)
}

func (s *WorkspaceStore) writeProjectedEntriesToDir(wsDir string, order []string, projected map[string]projectedFileWrite, incomingPaths map[string]bool) (string, error) {
	var firstImportedPath string
	for _, normSrc := range order {
		if err := s.writeProjectedWorkspaceFile(wsDir, projected[normSrc], incomingPaths); err != nil {
			return "", err
		}
		if firstImportedPath == "" {
			firstImportedPath = normSrc
		}
	}
	if firstImportedPath == "" {
		return "", errors.New("no valid source paths in import payload")
	}
	return firstImportedPath, nil
}

// PairRawUploadFiles pairs `<Stem>.<ext>` source files with `<Stem>.proof-forest.json` sidecar files
// and strips any shared single root folder prefix (e.g. from `webkitdirectory` or `.zip`).
func PairRawUploadFiles(rawFiles []RawUploadFile) (suggestedTitle string, paired []WorkspaceFileEntry, err error) {
	return PairRawUploadFilesWithOptions(rawFiles, true)
}

func PairRawUploadFilesWithOptions(rawFiles []RawUploadFile, stripCommonRoot bool) (suggestedTitle string, paired []WorkspaceFileEntry, err error) {
	type cleanedRaw struct {
		segs    []string
		content string
	}
	var usable []cleanedRaw
	for _, rf := range rawFiles {
		norm, nErr := prover.NormalizeWorkspacePath(rf.Path)
		if nErr != nil {
			continue
		}
		lower := strings.ToLower(norm)
		if prover.HasSupportedExtension(norm) || strings.HasSuffix(lower, SidecarExt) {
			usable = append(usable, cleanedRaw{segs: strings.Split(norm, "/"), content: rf.Content})
		}
	}
	if len(usable) == 0 {
		return "", nil, errors.New("no supported proof source files found")
	}

	if stripCommonRoot && len(usable[0].segs) >= 2 {
		candRoot := usable[0].segs[0]
		allShareRoot := true
		usesRootAsModulePrefix := false
		for _, u := range usable {
			if len(u.segs) < 2 || u.segs[0] != candRoot {
				allShareRoot = false
				break
			}
			if prover.SourceReferencesRootModule(strings.Join(u.segs, "/"), u.content, candRoot) {
				usesRootAsModulePrefix = true
			}
		}
		if allShareRoot && !usesRootAsModulePrefix {
			suggestedTitle = candRoot
			for i := range usable {
				usable[i].segs = usable[i].segs[1:]
			}
		}
	}

	srcByPath := map[string]string{}
	sidecarByExactPath := map[string]*prover.SidecarLayout{}
	sidecarByStem := map[string]*prover.SidecarLayout{}

	for _, u := range usable {
		rel := strings.Join(u.segs, "/")
		norm, nErr := prover.NormalizeWorkspacePath(rel)
		if nErr != nil {
			continue
		}
		lower := strings.ToLower(norm)
		if strings.HasSuffix(lower, SidecarExt) {
			prefix := norm[:len(norm)-len(SidecarExt)]
			var sc prover.SidecarLayout
			if json.Unmarshal([]byte(u.content), &sc) == nil {
				if prover.HasSupportedExtension(prefix) {
					sidecarByExactPath[prefix] = &sc
				} else {
					sidecarByStem[prefix] = &sc
				}
			}
		} else if prover.HasSupportedExtension(norm) {
			srcByPath[norm] = u.content
		}
	}

	if len(srcByPath) == 0 {
		return "", nil, errors.New("no valid proof source files found")
	}

	paths := make([]string, 0, len(srcByPath))
	stemCounts := make(map[string]int, len(srcByPath))
	for p := range srcByPath {
		paths = append(paths, p)
		stemCounts[sourceStem(p)]++
	}
	sort.Strings(paths)

	for _, p := range paths {
		rawSrc := srcByPath[p]
		stem := sourceStem(p)
		layout := sidecarByExactPath[p]
		if layout == nil && stemCounts[stem] == 1 {
			layout = sidecarByStem[stem]
		}
		if layout == nil {
			layout = prover.ExtractEmbeddedLayout(p, rawSrc)
		}
		paired = append(paired, WorkspaceFileEntry{
			Path:   p,
			Source: prover.StripEmbeddedLayout(p, rawSrc),
			Layout: layout,
		})
	}

	if suggestedTitle == "" && len(paired) == 1 {
		base := path.Base(paired[0].Path)
		suggestedTitle = strings.TrimSuffix(base, path.Ext(base))
	}
	return suggestedTitle, paired, nil
}

// BuildZipArchive packages workspace files into a standard `.zip` archive in `"sidecar"` or `"embedded"` mode.
func BuildZipArchive(files []WorkspaceFileEntry, rootFolder, mode string) ([]byte, error) {
	var buf bytes.Buffer
	zw := zip.NewWriter(&buf)

	prefix := ""
	if cleanRoot := slugifyWorkspaceID(rootFolder); cleanRoot != "" && rootFolder != "" {
		prefix = cleanRoot + "/"
	}

	type validZipItem struct {
		normSrc string
		entry   WorkspaceFileEntry
	}
	validItems := make([]validZipItem, 0, len(files))
	stemCounts := make(map[string]int, len(files))
	for _, f := range files {
		normSrc, err := prover.NormalizeSourceWorkspacePath(f.Path)
		if err != nil {
			continue
		}
		validItems = append(validItems, validZipItem{normSrc: normSrc, entry: f})
		stemCounts[sourceStem(normSrc)]++
	}

	now := time.Now().UTC()
	for _, it := range validItems {
		normSrc := it.normSrc
		f := it.entry
		cleanSrc := prover.StripEmbeddedLayout(normSrc, f.Source)
		outSrc := cleanSrc
		if mode == "embedded" && f.Layout.HasContent() {
			outSrc = prover.EmbedLayoutComment(normSrc, cleanSrc, f.Layout)
		}

		hdr := &zip.FileHeader{
			Name:     prefix + normSrc,
			Method:   zip.Deflate,
			Modified: now,
		}
		w, err := zw.CreateHeader(hdr)
		if err != nil {
			_ = zw.Close()
			return nil, err
		}
		if _, err := w.Write([]byte(outSrc)); err != nil {
			_ = zw.Close()
			return nil, err
		}

		if mode != "embedded" && f.Layout.HasContent() {
			scBytes, mErr := json.MarshalIndent(f.Layout, "", "  ")
			if mErr == nil {
				scRel := SidecarRelPathForSource(normSrc)
				if stemCounts[sourceStem(normSrc)] > 1 {
					scRel = qualifiedSidecarRelPathForSource(normSrc)
				}
				scHdr := &zip.FileHeader{
					Name:     prefix + scRel,
					Method:   zip.Deflate,
					Modified: now,
				}
				scW, cErr := zw.CreateHeader(scHdr)
				if cErr == nil {
					_, _ = scW.Write(append(scBytes, '\n'))
				}
			}
		}
	}

	if err := zw.Close(); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

// ParseZipArchive safely extracts supported proof source files and `.proof-forest.json` sidecars from a `.zip` archive,
// enforcing default entry limits (`250`), uncompressed size limits (`32 MiB`), and strict Zip-Slip traversal checks.
func ParseZipArchive(zipBytes []byte) (string, []WorkspaceFileEntry, error) {
	return ParseZipArchiveWithLimits(zipBytes, maxZipEntries, maxZipTotalBytes)
}

// ParseZipArchiveWithLimits safely extracts supported proof source files and `.proof-forest.json` sidecars
// from a `.zip` archive using custom file-count and byte caps (`0` = default, `< 0` = unlimited).
func ParseZipArchiveWithLimits(zipBytes []byte, maxFiles int, maxBytes int64) (string, []WorkspaceFileEntry, error) {
	if maxFiles == 0 {
		maxFiles = maxZipEntries
	}
	if maxBytes == 0 {
		maxBytes = maxZipTotalBytes
	}
	if len(zipBytes) == 0 {
		return "", nil, errors.New("empty zip archive")
	}
	if maxBytes > 0 && int64(len(zipBytes)) > maxBytes {
		return "", nil, fmt.Errorf("%w: zip archive exceeds %s limit", ErrWorkspaceSizeLimit, formatByteLimitLabel(maxBytes))
	}

	zr, err := zip.NewReader(bytes.NewReader(zipBytes), int64(len(zipBytes)))
	if err != nil {
		return "", nil, fmt.Errorf("invalid zip archive: %w", err)
	}
	maxCentralDir := maxRawZipCentralDirEntries
	if maxFiles < 0 {
		maxCentralDir = -1
	} else if scaled := maxFiles * 16; scaled > maxCentralDir {
		maxCentralDir = scaled
	}
	if maxCentralDir > 0 && len(zr.File) > maxCentralDir {
		return "", nil, fmt.Errorf("%w: zip archive contains too many raw entries (max %d)", ErrWorkspaceSizeLimit, maxCentralDir)
	}

	var totalRead int64
	var rawFiles []RawUploadFile
	proofFileCount := 0

	for _, zf := range zr.File {
		if zf.FileInfo().IsDir() {
			continue
		}
		entryName := strings.ReplaceAll(zf.Name, "\\", "/")
		if strings.Contains(entryName, "..") {
			return "", nil, errors.New("unsafe relative path '..' rejected in zip archive")
		}
		lower := strings.ToLower(entryName)
		isProof := prover.HasSupportedExtension(entryName)
		if !isProof && !strings.HasSuffix(lower, SidecarExt) {
			continue
		}
		if isProof {
			proofFileCount++
			if maxFiles > 0 && proofFileCount > maxFiles {
				return "", nil, fmt.Errorf("%w: zip archive contains too many proof files (max %d)", ErrWorkspaceSizeLimit, maxFiles)
			}
		}

		rc, openErr := zf.Open()
		if openErr != nil {
			return "", nil, openErr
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
			return "", nil, readErr
		}
		totalRead += int64(len(data))
		if maxBytes > 0 && totalRead > maxBytes {
			return "", nil, fmt.Errorf("%w: uncompressed zip contents exceed %s limit", ErrWorkspaceSizeLimit, formatByteLimitLabel(maxBytes))
		}

		rawFiles = append(rawFiles, RawUploadFile{
			Path:    entryName,
			Content: string(data),
		})
	}

	return PairRawUploadFiles(rawFiles)
}

func cleanupEmptyParents(wsDir, startDir string) {
	cleanWs := filepath.Clean(wsDir)
	cur := filepath.Clean(startDir)
	for cur != cleanWs && strings.HasPrefix(cur, cleanWs+string(filepath.Separator)) {
		entries, err := os.ReadDir(cur)
		if err != nil || len(entries) > 0 {
			break
		}
		_ = os.Remove(cur)
		cur = filepath.Dir(cur)
	}
}

func containsPathBy[T any](items []T, target string, pathOf func(T) string) bool {
	return target != "" && slices.ContainsFunc(items, func(it T) bool { return pathOf(it) == target })
}

func containsDiscoveredPath(paths []discoveredWorkspaceFile, target string) bool {
	return containsPathBy(paths, target, func(p discoveredWorkspaceFile) string { return p.relPOSIX })
}

func containsFilePath(files []WorkspaceFileEntry, target string) bool {
	return containsPathBy(files, target, func(f WorkspaceFileEntry) string { return f.Path })
}

// CloneGitWorkspace clones a remote Git repository into a newly allocated workspace directory
// under the store's workspace quota and per-workspace lock guarantees.
func (s *WorkspaceStore) CloneGitWorkspace(ctx context.Context, engine *vcs.Engine, ownerID, customTitle string, opts vcs.CloneOptions) (*WorkspaceSnapshot, *vcs.WorktreeStatus, error) {
	if engine == nil {
		return nil, nil, vcs.ErrGitUnavailable
	}
	if !s.sharedMode && ownerID == "" {
		ownerID = OwnerLocal
	}
	parsed, err := engine.Guard.ValidateRemote(ctx, opts.RemoteURL)
	if err != nil {
		return nil, nil, err
	}

	cleanTitle := strings.TrimSpace(customTitle)
	if cleanTitle == "" {
		cleanTitle = path.Base(parsed.RepoPath)
		if cleanTitle == "" || cleanTitle == "." || cleanTitle == "/" {
			cleanTitle = "Cloned Repository"
		}
	}

	wsID, wsDir, commit, abort, err := s.reserveNewWorkspaceLock(cleanTitle, ownerID)
	if err != nil {
		return nil, nil, err
	}

	if _, cErr := engine.Clone(ctx, wsDir, opts); cErr != nil {
		abort()
		return nil, nil, cErr
	}

	st, stErr := engine.Status(ctx, wsDir)
	if stErr != nil {
		abort()
		return nil, nil, stErr
	}

	paths, pErr := s.scanWorkspaceFilePaths(wsDir)
	if pErr != nil {
		abort()
		return nil, nil, pErr
	}
	activeFile := ""
	if len(paths) > 0 {
		activeFile = paths[0].relPOSIX
		for _, item := range paths {
			if strings.EqualFold(item.relPOSIX, "Main.lean") {
				activeFile = item.relPOSIX
				break
			}
		}
	}

	tracked := st.SidecarTracked
	meta := WorkspaceMeta{
		ID:             wsID,
		Title:          cleanTitle,
		OwnerID:        ownerID,
		Visibility:     VisibilityPrivate,
		ActiveFile:     activeFile,
		FileCount:      len(paths),
		UpdatedAt:      time.Now().UTC().Format(time.RFC3339),
		VCSMode:        "git",
		GitBranch:      st.Branch,
		GitRemoteURL:   st.RemoteURL,
		SidecarTracked: &tracked,
	}
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		abort()
		return nil, nil, err
	}

	snap, lErr := s.loadWorkspaceFromDir(wsID, wsDir)
	if lErr != nil {
		abort()
		return nil, nil, lErr
	}
	commit(snap.WorkspaceMeta)
	return snap, st, nil
}

func applyWorktreeStatusToMeta(st *vcs.WorktreeStatus, meta *WorkspaceMeta) {
	if st == nil || meta == nil {
		return
	}
	if st.Initialized {
		tracked := st.SidecarTracked
		meta.VCSMode = "git"
		meta.GitBranch = st.Branch
		meta.GitRemoteURL = st.RemoteURL
		meta.SidecarTracked = &tracked
	} else {
		meta.VCSMode = ""
		meta.GitBranch = ""
		meta.GitRemoteURL = ""
		meta.SidecarTracked = nil
	}
}

// InspectWorkspaceGit runs a read-only Git inspection under `wsID`'s read lock.
func (s *WorkspaceStore) InspectWorkspaceGit(ctx context.Context, wsID string, fn func(wsDir string, meta WorkspaceMeta) (*vcs.WorktreeStatus, error)) (*vcs.WorktreeStatus, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, err
	}
	if _, isSys := s.systemSnaps[wsID]; isSys {
		return &vcs.WorktreeStatus{
			Initialized:    false,
			Clean:          true,
			SidecarTracked: true,
		}, nil
	}
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, false)
	if err != nil {
		return nil, err
	}
	defer unlock()

	meta := readProjectMetaFile(wsDir, wsID)
	syncBasicGitFlagsOnMeta(wsDir, &meta)
	st, err := fn(wsDir, meta)
	if err != nil {
		return nil, err
	}
	if st != nil {
		applyWorktreeStatusToMeta(st, &meta)
		s.indexMu.Lock()
		if prev, ok := s.metaIndex[wsID]; ok {
			prev.VCSMode = meta.VCSMode
			prev.GitBranch = meta.GitBranch
			prev.GitRemoteURL = meta.GitRemoteURL
			prev.SidecarTracked = meta.SidecarTracked
			s.metaIndex[wsID] = prev
		}
		s.indexMu.Unlock()
	}
	return st, nil
}

// MutateWorkspaceGit executes a Git mutation under `wsID`'s write lock, updates external workspace metadata
// directly from the returned `*vcs.WorktreeStatus` without spawning a redundant `git status`,
// and reloads the resulting `WorkspaceSnapshot` when `reloadSnap` is true.
func (s *WorkspaceStore) MutateWorkspaceGit(ctx context.Context, wsID string, reloadSnap bool, fn func(wsDir string, meta *WorkspaceMeta) (*vcs.WorktreeStatus, error)) (*WorkspaceSnapshot, *vcs.WorktreeStatus, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, nil, err
	}
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return nil, nil, err
	}
	defer unlock()

	meta := readProjectMetaFile(wsDir, wsID)
	st, err := fn(wsDir, &meta)
	if err != nil {
		return nil, nil, err
	}

	syncBasicGitFlagsOnMeta(wsDir, &meta)
	applyWorktreeStatusToMeta(st, &meta)
	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		return nil, nil, err
	}

	if !reloadSnap {
		s.setMetaIndex(wsID, meta)
		return &WorkspaceSnapshot{WorkspaceMeta: meta}, st, nil
	}

	snap, lErr := s.loadWorkspaceFromDir(wsID, wsDir)
	if lErr != nil {
		return nil, nil, lErr
	}
	applyWorktreeStatusToMeta(st, &snap.WorkspaceMeta)
	s.setMetaIndex(wsID, snap.WorkspaceMeta)
	return snap, st, nil
}
