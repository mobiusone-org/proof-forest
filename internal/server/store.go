package server

import (
	"archive/zip"
	"bytes"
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
	"sort"
	"strings"
	"sync"
	"time"

	"proof-forest/internal/lean"
)

const (
	SidecarExt                   = ".proof-forest.json"
	projectMetaFilename          = ".proof-forest-project.json"
	maxZipEntries                = 250
	maxZipTotalBytes             = 32 << 20 // 32 MiB
	defaultMaxWorkspacesPerOwner = 64
	defaultStarterLeanSource     = "-- Lean 4 Proof Forest Workspace\n\ntheorem starter_goal (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  sorry\n"
)

var (
	// ErrWorkspaceNotFound indicates the requested workspace directory does not exist (or is hidden).
	ErrWorkspaceNotFound = errors.New("workspace not found")
	// ErrWorkspaceReadOnly indicates a write was attempted against a read-only workspace (`HTTP 403`).
	ErrWorkspaceReadOnly = errors.New("workspace is read-only; fork it to save changes")
	// ErrWorkspaceQuotaExceeded indicates an owner reached the maximum workspace count (`HTTP 403`).
	ErrWorkspaceQuotaExceeded = errors.New("workspace limit reached for current user")
	// ErrWorkspaceSizeLimit indicates a workspace exceeded the per-workspace file count or byte cap (`HTTP 413`).
	ErrWorkspaceSizeLimit = errors.New("workspace size limit exceeded")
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
	ID          string `json:"id"`
	Title       string `json:"title"`
	Description string `json:"description,omitempty"`
	TemplateID  string `json:"templateId,omitempty"`
	OwnerID     string `json:"ownerId,omitempty"`
	Visibility  string `json:"visibility,omitempty"`
	CanWrite    bool   `json:"canWrite"`
	ActiveFile  string `json:"activeFile"`
	FileCount   int    `json:"fileCount"`
	UpdatedAt   string `json:"updatedAt"`
}

type WorkspaceFileEntry struct {
	Path   string              `json:"path"`
	Source string              `json:"source"`
	Layout *lean.SidecarLayout `json:"layout,omitempty"`
}

type WorkspaceSnapshot struct {
	WorkspaceMeta
	Files              []WorkspaceFileEntry `json:"files"`
	Forest             *lean.ProofForest    `json:"forest,omitempty"`
	ElaborationSkipped string               `json:"elaborationSkipped,omitempty"`
}

type RawUploadFile struct {
	Path    string `json:"path"`
	Content string `json:"content"`
}

// BatchFileUpdate describes one workspace file update inside an atomic multi-file save (`SaveFiles`).
type BatchFileUpdate struct {
	Path         string              `json:"path"`
	Source       string              `json:"source"`
	Layout       *lean.SidecarLayout `json:"layout,omitempty"`
	UpdateLayout bool                `json:"updateLayout,omitempty"`
}

// StoreConfig configures multi-user isolation, virtual system samples, and per-user limits on `WorkspaceStore`.
type StoreConfig struct {
	SharedMode            bool
	ReadOnlyDisk          bool
	LegacyOwner           string
	MaxWorkspacesPerOwner int
}

// DefaultStoreConfig builds the baseline `StoreConfig` for a given `AUTH_MODE`.
func DefaultStoreConfig(authMode string) StoreConfig {
	mode, _ := NormalizeAuthMode(authMode)
	return StoreConfig{
		SharedMode:            mode != AuthModeNone,
		ReadOnlyDisk:          mode == AuthModePublic,
		MaxWorkspacesPerOwner: defaultMaxWorkspacesPerOwner,
	}
}

// Store abstracts workspace persistence so `Server` stays decoupled from concrete filesystem storage.
type Store interface {
	Templates() []WorkspaceTemplate
	GetWorkspaceMeta(wsID string) (WorkspaceMeta, bool)
	ListWorkspaces(p Principal) ([]WorkspaceMeta, error)
	CreateWorkspace(ownerID, title, templateID string) (*WorkspaceSnapshot, error)
	ForkWorkspace(sourceWsID, newOwnerID, customTitle, activeFile string, overrides []BatchFileUpdate) (*WorkspaceSnapshot, error)
	LoadWorkspace(wsID string) (*WorkspaceSnapshot, error)
	UpdateWorkspaceMeta(wsID, newTitle, activeFile, visibility string) (*WorkspaceSnapshot, error)
	DeleteWorkspace(wsID string) error
	SaveSourceOnly(wsID, relPath, source string, setActive bool) (*WorkspaceSnapshot, string, error)
	SaveFiles(wsID string, updates []BatchFileUpdate, activeFile string, setActive bool) (*WorkspaceSnapshot, []string, error)
	RenameEntry(wsID, oldPath, newPath string) (*WorkspaceSnapshot, string, error)
	DeleteEntry(wsID, targetPath string) (*WorkspaceSnapshot, error)
	ReadSourceMap(wsID string) (map[string]string, error)
	ImportEntries(ownerID, title, targetWsID string, entries []WorkspaceFileEntry) (*WorkspaceSnapshot, error)
}

var _ Store = (*WorkspaceStore)(nil)

type WorkspaceStore struct {
	rootDir               string
	examplesFS            fs.FS
	templates             []WorkspaceTemplate
	sharedMode            bool
	readOnlyDisk          bool
	legacyOwner           string
	maxWorkspacesPerOwner int
	systemOrder           []string
	systemSnaps           map[string]WorkspaceSnapshot

	// Lock hierarchy: per-workspace `wsLocks[wsID]` is ALWAYS outer; `indexMu` is ALWAYS a leaf lock
	// protecting only in-memory `metaIndex`, `wsLocks`, and `reservedOwners` (never held across disk I/O
	// after initial startup bootstrap).
	indexMu        sync.RWMutex
	metaIndex      map[string]WorkspaceMeta
	wsLocks        map[string]*sync.RWMutex
	reservedOwners map[string]string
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

	legacyOwner := strings.TrimSpace(cfg.LegacyOwner)
	if legacyOwner != "" {
		uid, err := sanitizePrincipalUserID(legacyOwner)
		if err != nil {
			return nil, fmt.Errorf("invalid PROOF_FOREST_LEGACY_OWNER %q: %w", legacyOwner, err)
		}
		legacyOwner = uid
	}

	var absRoot string
	if cfg.ReadOnlyDisk && strings.TrimSpace(rootDir) == "" {
		absRoot = ""
	} else {
		if strings.TrimSpace(rootDir) == "" {
			tmp, err := os.MkdirTemp("", "proof-forest-workspaces-*")
			if err != nil {
				return nil, err
			}
			rootDir = tmp
		}
		resolved, err := filepath.Abs(rootDir)
		if err != nil {
			return nil, err
		}
		if !cfg.ReadOnlyDisk {
			if err := os.MkdirAll(resolved, 0o755); err != nil {
				return nil, err
			}
		}
		absRoot = resolved
	}

	st := &WorkspaceStore{
		rootDir:               absRoot,
		examplesFS:            examplesFS,
		templates:             defaultTemplates(),
		sharedMode:            cfg.SharedMode || cfg.ReadOnlyDisk,
		readOnlyDisk:          cfg.ReadOnlyDisk,
		legacyOwner:           legacyOwner,
		maxWorkspacesPerOwner: maxPerOwner,
		metaIndex:             make(map[string]WorkspaceMeta),
		wsLocks:               make(map[string]*sync.RWMutex),
		reservedOwners:        make(map[string]string),
	}
	if st.sharedMode {
		if err := st.initVirtualSystemSamples(); err != nil {
			return nil, err
		}
	}
	if err := st.bootstrapIndex(); err != nil {
		return nil, err
	}
	return st, nil
}

func (s *WorkspaceStore) readTemplateFile(relPath string) ([]byte, error) {
	if s.examplesFS == nil {
		return nil, fmt.Errorf("missing embedded template %s: examples filesystem is nil", relPath)
	}
	rawBytes, err := fs.ReadFile(s.examplesFS, "examples/"+relPath)
	if err != nil {
		return nil, fmt.Errorf("missing embedded template %s: %w", relPath, err)
	}
	return rawBytes, nil
}

func (s *WorkspaceStore) initVirtualSystemSamples() error {
	s.systemOrder = make([]string, 0, len(s.templates))
	s.systemSnaps = make(map[string]WorkspaceSnapshot, len(s.templates))
	nowStr := time.Now().UTC().Format(time.RFC3339)

	for _, tmpl := range s.templates {
		files := make([]WorkspaceFileEntry, 0, len(tmpl.Files))
		for _, relPath := range tmpl.Files {
			normRel, nErr := lean.NormalizeSourceWorkspacePath(relPath)
			if nErr != nil {
				return nErr
			}
			rawBytes, readErr := s.readTemplateFile(relPath)
			if readErr != nil {
				return readErr
			}
			rawStr := string(rawBytes)
			drv := lean.DriverForFilename(normRel)
			files = append(files, WorkspaceFileEntry{
				Path:   normRel,
				Source: drv.StripEmbeddedLayout(rawStr),
				Layout: drv.ExtractEmbeddedLayout(rawStr),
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
			Visibility:  VisibilityUnlisted,
			ActiveFile:  active,
			FileCount:   len(files),
			UpdatedAt:   nowStr,
		}
		s.systemOrder = append(s.systemOrder, tmpl.Slug)
		s.systemSnaps[tmpl.Slug] = WorkspaceSnapshot{
			WorkspaceMeta: meta,
			Files:         files,
		}
	}
	return nil
}

func cloneWorkspaceSnapshot(src WorkspaceSnapshot) *WorkspaceSnapshot {
	files := make([]WorkspaceFileEntry, len(src.Files))
	for i, f := range src.Files {
		files[i] = WorkspaceFileEntry{
			Path:   f.Path,
			Source: f.Source,
		}
		if f.Layout != nil {
			if b, err := json.Marshal(f.Layout); err == nil {
				var cp lean.SidecarLayout
				if json.Unmarshal(b, &cp) == nil {
					files[i].Layout = &cp
				}
			}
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
	if !p.CanExecute {
		return false
	}
	if CanWriteWorkspace(meta, p) {
		return true
	}
	if meta.OwnerID == OwnerSystem {
		return true
	}
	return meta.Visibility == VisibilityUnlisted
}

// AnnotateMetaForPrincipal computes `CanWrite` for `p` and redacts other users' raw `OwnerID` on unlisted workspaces.
func AnnotateMetaForPrincipal(meta WorkspaceMeta, p Principal) WorkspaceMeta {
	meta.CanWrite = CanWriteWorkspace(meta, p)
	if meta.Visibility == "" {
		if meta.OwnerID == OwnerSystem {
			meta.Visibility = VisibilityUnlisted
		} else {
			meta.Visibility = VisibilityPrivate
		}
	}
	if meta.OwnerID != OwnerSystem && meta.OwnerID != OwnerLocal && !meta.CanWrite {
		meta.OwnerID = ""
	}
	return meta
}

// AnnotateSnapshotForPrincipal updates `snap.WorkspaceMeta` in-place for caller `p`.
func AnnotateSnapshotForPrincipal(snap *WorkspaceSnapshot, p Principal) {
	if snap == nil {
		return
	}
	snap.WorkspaceMeta = AnnotateMetaForPrincipal(snap.WorkspaceMeta, p)
}

func (s *WorkspaceStore) GetWorkspaceMeta(wsID string) (WorkspaceMeta, bool) {
	if err := ValidateWorkspaceID(wsID); err != nil {
		return WorkspaceMeta{}, false
	}
	if s.sharedMode {
		if sysSnap, ok := s.systemSnaps[wsID]; ok {
			return sysSnap.WorkspaceMeta, true
		}
	}
	s.indexMu.RLock()
	meta, ok := s.metaIndex[wsID]
	s.indexMu.RUnlock()
	return meta, ok
}

func (s *WorkspaceStore) Templates() []WorkspaceTemplate {
	out := make([]WorkspaceTemplate, len(s.templates))
	copy(out, s.templates)
	return out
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
	if s.sharedMode {
		if _, isSys := s.systemSnaps[wsID]; isSys {
			if write {
				return "", nil, ErrWorkspaceReadOnly
			}
			return "", nil, fmt.Errorf("%w: %q", ErrWorkspaceNotFound, wsID)
		}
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
	s.indexMu.RUnlock()
	if !stillExists {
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

	if !s.sharedMode {
		hasAnyDir := false
		for _, ent := range entries {
			if ent.IsDir() && !strings.HasPrefix(ent.Name(), ".") {
				hasAnyDir = true
				break
			}
		}
		if !hasAnyDir {
			for _, tmpl := range s.templates {
				meta, mErr := s.materializeTemplateToDisk(tmpl.Slug, tmpl.Title, OwnerLocal, tmpl)
				if mErr != nil {
					return mErr
				}
				s.metaIndex[tmpl.Slug] = meta
				s.wsLocks[tmpl.Slug] = &sync.RWMutex{}
			}
			return nil
		}
	}

	for _, ent := range entries {
		if !ent.IsDir() || strings.HasPrefix(ent.Name(), ".") {
			continue
		}
		wsID := ent.Name()
		if s.sharedMode {
			if _, reservedSys := s.systemSnaps[wsID]; reservedSys {
				continue
			}
		}
		wsDir, dErr := s.resolveWorkspaceDir(wsID)
		if dErr != nil {
			continue
		}
		paths, fErr := s.scanWorkspaceFilePaths(wsDir)
		if fErr != nil || len(paths) == 0 {
			continue
		}
		meta := readProjectMetaFile(wsDir, wsID)
		meta.FileCount = len(paths)
		if !containsDiscoveredPath(paths, meta.ActiveFile) {
			meta.ActiveFile = paths[0].relPOSIX
		}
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
			if normVis, vErr := NormalizeVisibility(meta.Visibility); vErr == nil {
				meta.Visibility = normVis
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

func (s *WorkspaceStore) materializeTemplateToDisk(wsID, customTitle, ownerID string, tmpl WorkspaceTemplate) (WorkspaceMeta, error) {
	wsDir, err := s.resolveWorkspaceDir(wsID)
	if err != nil {
		return WorkspaceMeta{}, err
	}
	if err := os.MkdirAll(wsDir, 0o755); err != nil {
		return WorkspaceMeta{}, err
	}

	for _, relPath := range tmpl.Files {
		rawBytes, readErr := s.readTemplateFile(relPath)
		if readErr != nil {
			return WorkspaceMeta{}, readErr
		}
		if err := s.writeWorkspaceFile(wsDir, relPath, string(rawBytes), nil, true); err != nil {
			return WorkspaceMeta{}, err
		}
	}

	title := strings.TrimSpace(customTitle)
	if title == "" {
		title = tmpl.Title
	}
	if ownerID == "" {
		ownerID = OwnerLocal
	}
	meta := WorkspaceMeta{
		ID:          wsID,
		Title:       title,
		Description: tmpl.Description,
		TemplateID:  tmpl.ID,
		OwnerID:     ownerID,
		Visibility:  VisibilityPrivate,
		ActiveFile:  tmpl.ActiveFile,
		FileCount:   len(tmpl.Files),
		UpdatedAt:   time.Now().UTC().Format(time.RFC3339),
	}
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		return WorkspaceMeta{}, err
	}
	return meta, nil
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
	for _, ext := range lean.SupportedExtensions() {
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
		if !inIdx && !inRes {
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
	normRel, err := lean.NormalizeWorkspacePath(relPath)
	if err != nil {
		return "", "", err
	}
	full := filepath.Clean(filepath.Join(wsDir, filepath.FromSlash(normRel)))
	prefix := filepath.Clean(wsDir) + string(filepath.Separator)
	if !strings.HasPrefix(full, prefix) {
		return "", "", errors.New("file path escapes workspace directory")
	}
	if info, err := os.Lstat(full); err == nil && (info.Mode()&os.ModeSymlink != 0) {
		return "", "", errors.New("symlinks inside workspace are disallowed")
	}
	return normRel, full, nil
}

// SidecarRelPathForSource returns the `.proof-forest.json` sidecar path for a normalized source path.
func SidecarRelPathForSource(normSrcPath string) string {
	ext := path.Ext(normSrcPath)
	return strings.TrimSuffix(normSrcPath, ext) + SidecarExt
}

// SourceMapFromEntries builds a `path -> source` map from workspace file entries.
func SourceMapFromEntries(files []WorkspaceFileEntry) map[string]string {
	out := make(map[string]string, len(files))
	for _, f := range files {
		out[f.Path] = f.Source
	}
	return out
}

func (s *WorkspaceStore) writeWorkspaceFile(wsDir, rawSrcPath, source string, layout *lean.SidecarLayout, updateLayout bool) error {
	normSrc, err := lean.NormalizeSourceWorkspacePath(rawSrcPath)
	if err != nil {
		return err
	}
	_, fullSrc, err := resolveSafeFileInWorkspace(wsDir, normSrc)
	if err != nil {
		return err
	}

	drv := lean.DriverForFilename(normSrc)
	if updateLayout && layout == nil {
		layout = drv.ExtractEmbeddedLayout(source)
	}
	cleanSrc := drv.StripEmbeddedLayout(source)

	if err := os.MkdirAll(filepath.Dir(fullSrc), 0o755); err != nil {
		return err
	}
	if err := atomicWriteFile(fullSrc, []byte(cleanSrc)); err != nil {
		return err
	}

	if !updateLayout {
		return nil
	}

	scRel := SidecarRelPathForSource(normSrc)
	_, fullSidecar, err := resolveSafeFileInWorkspace(wsDir, scRel)
	if err != nil {
		return err
	}
	if layout.HasContent() {
		scBytes, mErr := json.MarshalIndent(layout, "", "  ")
		if mErr != nil {
			return mErr
		}
		if err := atomicWriteFile(fullSidecar, append(scBytes, '\n')); err != nil {
			return err
		}
	} else {
		if err := os.Remove(fullSidecar); err != nil && !os.IsNotExist(err) {
			return err
		}
	}
	return nil
}

func atomicWriteFile(targetPath string, content []byte) error {
	dir := filepath.Dir(targetPath)
	tmp, err := os.CreateTemp(dir, ".proof-forest-tmp-*")
	if err != nil {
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
	if rErr := os.Rename(tmpName, targetPath); rErr != nil {
		_ = os.Remove(tmpName)
		return os.WriteFile(targetPath, content, 0o644)
	}
	return nil
}

type diskProjectMeta struct {
	ID          string `json:"id"`
	Title       string `json:"title"`
	Description string `json:"description,omitempty"`
	TemplateID  string `json:"templateId,omitempty"`
	OwnerID     string `json:"ownerId,omitempty"`
	Visibility  string `json:"visibility,omitempty"`
	ActiveFile  string `json:"activeFile"`
	FileCount   int    `json:"fileCount"`
	UpdatedAt   string `json:"updatedAt"`
}

func readProjectMetaFile(wsDir, wsID string) WorkspaceMeta {
	metaPath := filepath.Join(wsDir, projectMetaFilename)
	var raw diskProjectMeta
	if b, err := os.ReadFile(metaPath); err == nil {
		_ = json.Unmarshal(b, &raw)
	}
	title := strings.TrimSpace(raw.Title)
	if title == "" {
		title = wsID
	}
	vis := raw.Visibility
	if vis == "" {
		vis = VisibilityPrivate
	}
	return WorkspaceMeta{
		ID:          wsID,
		Title:       title,
		Description: raw.Description,
		TemplateID:  raw.TemplateID,
		OwnerID:     strings.TrimSpace(raw.OwnerID),
		Visibility:  vis,
		ActiveFile:  raw.ActiveFile,
		FileCount:   raw.FileCount,
		UpdatedAt:   raw.UpdatedAt,
	}
}

func writeProjectMetaFile(wsDir string, meta WorkspaceMeta) error {
	metaPath := filepath.Join(wsDir, projectMetaFilename)
	vis, err := NormalizeVisibility(meta.Visibility)
	if err != nil {
		vis = VisibilityPrivate
	}
	disk := diskProjectMeta{
		ID:          meta.ID,
		Title:       meta.Title,
		Description: meta.Description,
		TemplateID:  meta.TemplateID,
		OwnerID:     strings.TrimSpace(meta.OwnerID),
		Visibility:  vis,
		ActiveFile:  meta.ActiveFile,
		FileCount:   meta.FileCount,
		UpdatedAt:   meta.UpdatedAt,
	}
	b, err := json.MarshalIndent(disk, "", "  ")
	if err != nil {
		return err
	}
	return atomicWriteFile(metaPath, append(b, '\n'))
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
		if !lean.HasSupportedExtension(name) {
			return nil
		}

		relOS, rErr := filepath.Rel(wsDir, curPath)
		if rErr != nil {
			return nil
		}
		relPOSIX, nErr := lean.NormalizeSourceWorkspacePath(filepath.ToSlash(relOS))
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
	files := make([]WorkspaceFileEntry, 0, len(paths))
	for _, item := range paths {
		rawBytes, readErr := os.ReadFile(item.fullPath)
		if readErr != nil {
			continue
		}
		rawStr := string(rawBytes)
		drv := lean.DriverForFilename(item.relPOSIX)
		var layout *lean.SidecarLayout

		scRel := SidecarRelPathForSource(item.relPOSIX)
		if _, scFull, scErr := resolveSafeFileInWorkspace(wsDir, scRel); scErr == nil {
			if scBytes, sErr := os.ReadFile(scFull); sErr == nil {
				var parsed lean.SidecarLayout
				if json.Unmarshal(scBytes, &parsed) == nil {
					layout = &parsed
				}
			}
		}
		if layout == nil {
			layout = drv.ExtractEmbeddedLayout(rawStr)
		}
		cleanSrc := drv.StripEmbeddedLayout(rawStr)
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
		drv := lean.DriverForFilename(item.relPOSIX)
		out[item.relPOSIX] = drv.StripEmbeddedLayout(string(rawBytes))
	}
	return out, nil
}

func (s *WorkspaceStore) ListWorkspaces(p Principal) ([]WorkspaceMeta, error) {
	if !s.sharedMode {
		s.indexMu.RLock()
		out := make([]WorkspaceMeta, 0, len(s.metaIndex))
		for _, meta := range s.metaIndex {
			out = append(out, AnnotateMetaForPrincipal(meta, p))
		}
		s.indexMu.RUnlock()

		sort.Slice(out, func(i, j int) bool {
			return out[i].ID < out[j].ID
		})
		return out, nil
	}

	var owned []WorkspaceMeta
	if p.Authenticated && p.UserID != "" {
		s.indexMu.RLock()
		for _, meta := range s.metaIndex {
			if meta.OwnerID == p.UserID {
				owned = append(owned, AnnotateMetaForPrincipal(meta, p))
			}
		}
		s.indexMu.RUnlock()
		sort.Slice(owned, func(i, j int) bool {
			if owned[i].UpdatedAt != owned[j].UpdatedAt {
				return owned[i].UpdatedAt > owned[j].UpdatedAt
			}
			return owned[i].ID < owned[j].ID
		})
	}

	out := make([]WorkspaceMeta, 0, len(owned)+len(s.systemOrder))
	out = append(out, owned...)
	for _, slug := range s.systemOrder {
		if sysSnap, ok := s.systemSnaps[slug]; ok {
			out = append(out, AnnotateMetaForPrincipal(sysSnap.WorkspaceMeta, p))
		}
	}
	return out, nil
}

func (s *WorkspaceStore) CreateWorkspace(ownerID, title, templateID string) (*WorkspaceSnapshot, error) {
	if !s.sharedMode && ownerID == "" {
		ownerID = OwnerLocal
	}
	cleanTitle := strings.TrimSpace(title)
	if templateID != "" {
		for _, tmpl := range s.templates {
			if tmpl.ID == templateID || tmpl.Slug == templateID {
				if cleanTitle == "" {
					cleanTitle = tmpl.Title
				}
				wsID, wsDir, commit, abort, err := s.reserveNewWorkspaceLock(cleanTitle, ownerID)
				if err != nil {
					return nil, err
				}
				if _, mErr := s.materializeTemplateToDisk(wsID, cleanTitle, ownerID, tmpl); mErr != nil {
					abort()
					return nil, mErr
				}
				snap, lErr := s.loadWorkspaceFromDir(wsID, wsDir)
				if lErr != nil {
					abort()
					return nil, lErr
				}
				commit(snap.WorkspaceMeta)
				return snap, nil
			}
		}
		return nil, fmt.Errorf("unknown workspace template %q", templateID)
	}

	if cleanTitle == "" {
		cleanTitle = "New Proof Workspace"
	}
	wsID, wsDir, commit, abort, err := s.reserveNewWorkspaceLock(cleanTitle, ownerID)
	if err != nil {
		return nil, err
	}
	if err := os.MkdirAll(wsDir, 0o755); err != nil {
		abort()
		return nil, err
	}
	if err := s.writeWorkspaceFile(wsDir, "Main.lean", defaultStarterLeanSource, nil, true); err != nil {
		abort()
		return nil, err
	}

	meta := WorkspaceMeta{
		ID:         wsID,
		Title:      cleanTitle,
		OwnerID:    ownerID,
		Visibility: VisibilityPrivate,
		ActiveFile: "Main.lean",
		FileCount:  1,
		UpdatedAt:  time.Now().UTC().Format(time.RFC3339),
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
func (s *WorkspaceStore) ForkWorkspace(sourceWsID, newOwnerID, customTitle, activeFile string, overrides []BatchFileUpdate) (*WorkspaceSnapshot, error) {
	if s.readOnlyDisk {
		return nil, ErrWorkspaceReadOnly
	}
	if !s.sharedMode && newOwnerID == "" {
		newOwnerID = OwnerLocal
	}
	if len(overrides) > maxZipEntries {
		return nil, fmt.Errorf("too many override files in fork payload (max %d)", maxZipEntries)
	}

	srcSnap, err := s.LoadWorkspace(sourceWsID)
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
		normPath, nErr := lean.NormalizeSourceWorkspacePath(ov.Path)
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
	for _, relPath := range order {
		ent := mergedByPath[relPath]
		pw, pErr := buildProjectedFileWrite(ent.Path, ent.Source, ent.Layout, true)
		if pErr != nil {
			return nil, pErr
		}
		projected[relPath] = pw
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
		ent := mergedByPath[relPath]
		if err := s.writeWorkspaceFile(wsDir, ent.Path, ent.Source, ent.Layout, true); err != nil {
			abort()
			return nil, err
		}
	}

	chosenActive := srcSnap.ActiveFile
	if strings.TrimSpace(activeFile) != "" {
		if normAct, aErr := lean.NormalizeSourceWorkspacePath(activeFile); aErr == nil {
			if _, ok := mergedByPath[normAct]; ok {
				chosenActive = normAct
			}
		}
	}
	if _, ok := mergedByPath[chosenActive]; !ok && len(order) > 0 {
		chosenActive = order[0]
	}

	meta := WorkspaceMeta{
		ID:          newID,
		Title:       forkTitle,
		Description: srcSnap.Description,
		TemplateID:  srcSnap.TemplateID,
		OwnerID:     newOwnerID,
		Visibility:  VisibilityPrivate,
		ActiveFile:  chosenActive,
		FileCount:   len(order),
		UpdatedAt:   time.Now().UTC().Format(time.RFC3339),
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

func (s *WorkspaceStore) LoadWorkspace(wsID string) (*WorkspaceSnapshot, error) {
	if s.sharedMode {
		if sysSnap, ok := s.systemSnaps[wsID]; ok {
			return cloneWorkspaceSnapshot(sysSnap), nil
		}
	}
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, false)
	if err != nil {
		return nil, err
	}
	defer unlock()
	return s.loadWorkspaceFromDir(wsID, wsDir)
}

func (s *WorkspaceStore) loadWorkspaceFromDir(wsID, wsDir string) (*WorkspaceSnapshot, error) {
	files, err := s.scanWorkspaceFiles(wsDir)
	if err != nil {
		return nil, err
	}
	if len(files) == 0 {
		files = []WorkspaceFileEntry{{Path: "Main.lean", Source: defaultStarterLeanSource}}
	}

	meta := readProjectMetaFile(wsDir, wsID)
	if !s.sharedMode && meta.OwnerID == "" {
		meta.OwnerID = OwnerLocal
	}
	meta.FileCount = len(files)
	if !containsFilePath(files, meta.ActiveFile) {
		meta.ActiveFile = files[0].Path
	}

	return &WorkspaceSnapshot{
		WorkspaceMeta: meta,
		Files:         files,
	}, nil
}

func (s *WorkspaceStore) UpdateWorkspaceMeta(wsID, newTitle, activeFile, visibility string) (*WorkspaceSnapshot, error) {
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return nil, err
	}
	defer unlock()

	meta := readProjectMetaFile(wsDir, wsID)
	if strings.TrimSpace(newTitle) != "" {
		meta.Title = strings.TrimSpace(newTitle)
	}
	if strings.TrimSpace(visibility) != "" {
		normVis, vErr := NormalizeVisibility(visibility)
		if vErr != nil {
			return nil, vErr
		}
		meta.Visibility = normVis
	}
	if strings.TrimSpace(activeFile) != "" {
		norm, nErr := lean.NormalizeSourceWorkspacePath(activeFile)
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
	snap, err := s.loadWorkspaceFromDir(wsID, wsDir)
	if err != nil {
		return nil, err
	}
	s.setMetaIndex(wsID, snap.WorkspaceMeta)
	return snap, nil
}

func (s *WorkspaceStore) DeleteWorkspace(wsID string) error {
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return err
	}

	if err := os.RemoveAll(wsDir); err != nil {
		unlock()
		return err
	}

	s.indexMu.Lock()
	delete(s.metaIndex, wsID)
	delete(s.wsLocks, wsID)
	needReseed := !s.sharedMode && len(s.metaIndex) == 0 && len(s.reservedOwners) == 0 && len(s.templates) > 0
	s.indexMu.Unlock()
	unlock()

	if needReseed {
		tmpl := s.templates[0]
		s.indexMu.Lock()
		if len(s.metaIndex) == 0 && len(s.reservedOwners) == 0 {
			s.reservedOwners[tmpl.Slug] = OwnerLocal
			lk := &sync.RWMutex{}
			s.wsLocks[tmpl.Slug] = lk
			s.indexMu.Unlock()

			lk.Lock()
			if meta, mErr := s.materializeTemplateToDisk(tmpl.Slug, tmpl.Title, OwnerLocal, tmpl); mErr == nil {
				s.indexMu.Lock()
				delete(s.reservedOwners, tmpl.Slug)
				s.metaIndex[tmpl.Slug] = meta
				s.indexMu.Unlock()
			} else {
				s.indexMu.Lock()
				delete(s.reservedOwners, tmpl.Slug)
				delete(s.wsLocks, tmpl.Slug)
				s.indexMu.Unlock()
			}
			lk.Unlock()
		} else {
			s.indexMu.Unlock()
		}
	}
	return nil
}

// SaveSourceOnly persists mutated source code without touching or deleting an existing `.proof-forest.json` sidecar.
func (s *WorkspaceStore) SaveSourceOnly(wsID, relPath, source string, setActive bool) (*WorkspaceSnapshot, string, error) {
	snap, savedPaths, err := s.SaveFiles(wsID, []BatchFileUpdate{{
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
func (s *WorkspaceStore) SaveFiles(wsID string, updates []BatchFileUpdate, activeFile string, setActive bool) (*WorkspaceSnapshot, []string, error) {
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
		layout       *lean.SidecarLayout
		updateLayout bool
	}

	validated := make([]validatedItem, 0, len(updates))
	seen := make(map[string]int, len(updates))
	for _, u := range updates {
		normSrc, nErr := lean.NormalizeSourceWorkspacePath(u.Path)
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
		na, aErr := lean.NormalizeSourceWorkspacePath(activeFile)
		if aErr != nil {
			return nil, nil, aErr
		}
		if _, _, sErr := resolveSafeFileInWorkspace(wsDir, na); sErr != nil {
			return nil, nil, sErr
		}
		normActive = na
	}

	projected := make(map[string]projectedFileWrite, len(validated))
	for _, item := range validated {
		pw, pErr := buildProjectedFileWrite(item.normPath, item.source, item.layout, item.updateLayout)
		if pErr != nil {
			return nil, nil, pErr
		}
		projected[item.normPath] = pw
	}
	if err := s.checkProjectedWorkspaceLimits(wsDir, projected); err != nil {
		return nil, nil, err
	}

	savedPaths := make([]string, 0, len(validated))
	for _, item := range validated {
		if err := s.writeWorkspaceFile(wsDir, item.normPath, item.source, item.layout, item.updateLayout); err != nil {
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

	snap, err := s.loadWorkspaceFromDir(wsID, wsDir)
	if err != nil {
		return nil, nil, err
	}
	s.setMetaIndex(wsID, snap.WorkspaceMeta)
	return snap, savedPaths, nil
}

func (s *WorkspaceStore) RenameEntry(wsID, oldPath, newPath string) (*WorkspaceSnapshot, string, error) {
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return nil, "", err
	}
	defer unlock()

	normOld, fullOld, err := resolveSafeFileInWorkspace(wsDir, oldPath)
	if err != nil {
		return nil, "", err
	}
	info, err := os.Stat(fullOld)
	if err != nil {
		normOldSrc, nErr := lean.NormalizeSourceWorkspacePath(oldPath)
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
			snap, lErr := s.loadWorkspaceFromDir(wsID, wsDir)
			return snap, normNewDir, lErr
		}
		if strings.HasPrefix(normNewDir, normOld+"/") {
			return nil, "", fmt.Errorf("cannot move folder %q inside itself", normOld)
		}
		if _, existsErr := os.Stat(fullNewDir); existsErr == nil {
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
		normNewSrc, nErr := lean.NormalizeSourceWorkspacePath(newPath)
		if nErr != nil {
			return nil, "", nErr
		}
		_, fullNewSrc, fErr := resolveSafeFileInWorkspace(wsDir, normNewSrc)
		if fErr != nil {
			return nil, "", fErr
		}
		if normOld == normNewSrc {
			snap, lErr := s.loadWorkspaceFromDir(wsID, wsDir)
			return snap, normNewSrc, lErr
		}
		if _, existsErr := os.Stat(fullNewSrc); existsErr == nil {
			return nil, "", fmt.Errorf("file %q already exists", normNewSrc)
		}
		if err := os.MkdirAll(filepath.Dir(fullNewSrc), 0o755); err != nil {
			return nil, "", err
		}
		if err := os.Rename(fullOld, fullNewSrc); err != nil {
			return nil, "", err
		}

		oldScRel := SidecarRelPathForSource(normOld)
		newScRel := SidecarRelPathForSource(normNewSrc)
		if _, fullOldSc, sErr1 := resolveSafeFileInWorkspace(wsDir, oldScRel); sErr1 == nil {
			if _, fullNewSc, sErr2 := resolveSafeFileInWorkspace(wsDir, newScRel); sErr2 == nil {
				if _, stErr := os.Stat(fullOldSc); stErr == nil {
					_ = os.Rename(fullOldSc, fullNewSc)
				}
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
	snap, err := s.loadWorkspaceFromDir(wsID, wsDir)
	if err != nil {
		return nil, "", err
	}
	s.setMetaIndex(wsID, snap.WorkspaceMeta)
	return snap, resultingPath, nil
}

func (s *WorkspaceStore) DeleteEntry(wsID, targetPath string) (*WorkspaceSnapshot, error) {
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
		if lean.HasSupportedExtension(normTarget) {
			scRel := SidecarRelPathForSource(normTarget)
			if _, fullSc, sErr := resolveSafeFileInWorkspace(wsDir, scRel); sErr == nil {
				_ = os.Remove(fullSc)
			}
		}
	}
	cleanupEmptyParents(wsDir, filepath.Dir(fullTarget))

	paths, _ := s.scanWorkspaceFilePaths(wsDir)
	if len(paths) == 0 {
		_ = s.writeWorkspaceFile(wsDir, "Main.lean", defaultStarterLeanSource, nil, true)
		paths = []discoveredWorkspaceFile{{relPOSIX: "Main.lean", fullPath: filepath.Join(wsDir, "Main.lean")}}
	}

	meta := readProjectMetaFile(wsDir, wsID)
	if !containsDiscoveredPath(paths, meta.ActiveFile) && len(paths) > 0 {
		meta.ActiveFile = paths[0].relPOSIX
	}
	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		return nil, err
	}

	snap, err := s.loadWorkspaceFromDir(wsID, wsDir)
	if err != nil {
		return nil, err
	}
	s.setMetaIndex(wsID, snap.WorkspaceMeta)
	return snap, nil
}

func (s *WorkspaceStore) ReadSourceMap(wsID string) (map[string]string, error) {
	if s.sharedMode {
		if sysSnap, ok := s.systemSnaps[wsID]; ok {
			return SourceMapFromEntries(sysSnap.Files), nil
		}
	}
	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, false)
	if err != nil {
		return nil, err
	}
	defer unlock()
	return s.readWorkspaceSourcesOnly(wsDir)
}

// ImportEntries creates a new workspace (when `targetWsID == ""`) or merges files into an existing workspace.
func (s *WorkspaceStore) ImportEntries(ownerID, title, targetWsID string, entries []WorkspaceFileEntry) (*WorkspaceSnapshot, error) {
	if len(entries) == 0 {
		return nil, errors.New("no valid proof source files found to import")
	}
	if !s.sharedMode && ownerID == "" {
		ownerID = OwnerLocal
	}

	projected := make(map[string]projectedFileWrite, len(entries))
	for _, ent := range entries {
		normSrc, nErr := lean.NormalizeSourceWorkspacePath(ent.Path)
		if nErr != nil {
			continue
		}
		pw, pErr := buildProjectedFileWrite(normSrc, ent.Source, ent.Layout, true)
		if pErr != nil {
			return nil, pErr
		}
		projected[normSrc] = pw
	}
	if len(projected) == 0 {
		return nil, errors.New("no valid source paths in import payload")
	}

	wsID := strings.TrimSpace(targetWsID)
	if wsID == "" {
		if err := s.checkProjectedWorkspaceLimits("", projected); err != nil {
			return nil, err
		}
		cleanTitle := strings.TrimSpace(title)
		if cleanTitle == "" {
			base := path.Base(entries[0].Path)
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
		firstImportedPath, wErr := s.writeImportedEntriesToDir(wsDir, entries)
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

	if err := s.checkProjectedWorkspaceLimits(wsDir, projected); err != nil {
		return nil, err
	}

	firstImportedPath, wErr := s.writeImportedEntriesToDir(wsDir, entries)
	if wErr != nil {
		return nil, wErr
	}
	meta := readProjectMetaFile(wsDir, wsID)
	meta.ActiveFile = firstImportedPath
	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		return nil, err
	}
	snap, err := s.loadWorkspaceFromDir(wsID, wsDir)
	if err != nil {
		return nil, err
	}
	s.setMetaIndex(wsID, snap.WorkspaceMeta)
	return snap, nil
}

type projectedFileWrite struct {
	cleanBytes   int64
	sidecarBytes int64
	updateLayout bool
}

func buildProjectedFileWrite(normSrc, source string, layout *lean.SidecarLayout, updateLayout bool) (projectedFileWrite, error) {
	drv := lean.DriverForFilename(normSrc)
	if updateLayout && layout == nil {
		layout = drv.ExtractEmbeddedLayout(source)
	}
	cleanSrc := drv.StripEmbeddedLayout(source)
	var scBytes int64
	if updateLayout && layout.HasContent() {
		marshaled, err := json.MarshalIndent(layout, "", "  ")
		if err != nil {
			return projectedFileWrite{}, err
		}
		scBytes = int64(len(marshaled) + 1)
	}
	return projectedFileWrite{
		cleanBytes:   int64(len(cleanSrc)),
		sidecarBytes: scBytes,
		updateLayout: updateLayout,
	}, nil
}

func (s *WorkspaceStore) checkProjectedWorkspaceLimits(wsDir string, incoming map[string]projectedFileWrite) error {
	fileCount := len(incoming)
	var totalBytes int64
	for _, pw := range incoming {
		totalBytes += pw.cleanBytes + pw.sidecarBytes
	}

	if wsDir != "" {
		existingPaths, err := s.scanWorkspaceFilePaths(wsDir)
		if err != nil {
			return err
		}
		for _, item := range existingPaths {
			if pw, overwritten := incoming[item.relPOSIX]; overwritten {
				if !pw.updateLayout {
					scRel := SidecarRelPathForSource(item.relPOSIX)
					if _, scFull, sErr := resolveSafeFileInWorkspace(wsDir, scRel); sErr == nil {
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
			scRel := SidecarRelPathForSource(item.relPOSIX)
			if _, scFull, sErr := resolveSafeFileInWorkspace(wsDir, scRel); sErr == nil {
				if st, stErr := os.Stat(scFull); stErr == nil {
					totalBytes += st.Size()
				}
			}
		}
	}

	if fileCount > maxZipEntries {
		return fmt.Errorf("%w: workspace exceeds maximum of %d files", ErrWorkspaceSizeLimit, maxZipEntries)
	}
	if totalBytes > maxZipTotalBytes {
		return fmt.Errorf("%w: workspace exceeds 32 MiB limit", ErrWorkspaceSizeLimit)
	}
	return nil
}

func (s *WorkspaceStore) writeImportedEntriesToDir(wsDir string, entries []WorkspaceFileEntry) (string, error) {
	var firstImportedPath string
	for _, ent := range entries {
		normSrc, nErr := lean.NormalizeSourceWorkspacePath(ent.Path)
		if nErr != nil {
			continue
		}
		if err := s.writeWorkspaceFile(wsDir, normSrc, ent.Source, ent.Layout, true); err != nil {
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
	type cleanedRaw struct {
		segs    []string
		content string
	}
	var usable []cleanedRaw
	for _, rf := range rawFiles {
		norm, nErr := lean.NormalizeWorkspacePath(rf.Path)
		if nErr != nil {
			continue
		}
		lower := strings.ToLower(norm)
		if lean.HasSupportedExtension(norm) || strings.HasSuffix(lower, SidecarExt) {
			usable = append(usable, cleanedRaw{segs: strings.Split(norm, "/"), content: rf.Content})
		}
	}
	if len(usable) == 0 {
		return "", nil, errors.New("no supported proof source files found")
	}

	if len(usable[0].segs) >= 2 {
		candRoot := usable[0].segs[0]
		allShareRoot := true
		usesRootAsModulePrefix := false
		for _, u := range usable {
			if len(u.segs) < 2 || u.segs[0] != candRoot {
				allShareRoot = false
				break
			}
			if strings.HasSuffix(strings.ToLower(u.segs[len(u.segs)-1]), ".lean") {
				for _, imp := range lean.ParseLeanImportHeader(u.content) {
					if strings.HasPrefix(imp.Module, candRoot+".") {
						usesRootAsModulePrefix = true
						break
					}
				}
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
	sidecarByStem := map[string]*lean.SidecarLayout{}

	for _, u := range usable {
		rel := strings.Join(u.segs, "/")
		norm, nErr := lean.NormalizeWorkspacePath(rel)
		if nErr != nil {
			continue
		}
		lower := strings.ToLower(norm)
		if strings.HasSuffix(lower, SidecarExt) {
			stem := norm[:len(norm)-len(SidecarExt)]
			var sc lean.SidecarLayout
			if json.Unmarshal([]byte(u.content), &sc) == nil {
				sidecarByStem[stem] = &sc
			}
		} else if lean.HasSupportedExtension(norm) {
			srcByPath[norm] = u.content
		}
	}

	if len(srcByPath) == 0 {
		return "", nil, errors.New("no valid proof source files found")
	}

	paths := make([]string, 0, len(srcByPath))
	for p := range srcByPath {
		paths = append(paths, p)
	}
	sort.Strings(paths)

	for _, p := range paths {
		rawSrc := srcByPath[p]
		drv := lean.DriverForFilename(p)
		stem := strings.TrimSuffix(p, path.Ext(p))
		layout := sidecarByStem[stem]
		if layout == nil {
			layout = drv.ExtractEmbeddedLayout(rawSrc)
		}
		paired = append(paired, WorkspaceFileEntry{
			Path:   p,
			Source: drv.StripEmbeddedLayout(rawSrc),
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

	now := time.Now().UTC()
	for _, f := range files {
		normSrc, err := lean.NormalizeSourceWorkspacePath(f.Path)
		if err != nil {
			continue
		}
		drv := lean.DriverForFilename(normSrc)
		cleanSrc := drv.StripEmbeddedLayout(f.Source)
		outSrc := cleanSrc
		if mode == "embedded" && f.Layout.HasContent() {
			outSrc = drv.EmbedLayoutComment(cleanSrc, f.Layout)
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
				scHdr := &zip.FileHeader{
					Name:     prefix + SidecarRelPathForSource(normSrc),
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
// enforcing entry limits, uncompressed size limits, and strict Zip-Slip traversal checks.
func ParseZipArchive(zipBytes []byte) (string, []WorkspaceFileEntry, error) {
	if len(zipBytes) == 0 {
		return "", nil, errors.New("empty zip archive")
	}
	if len(zipBytes) > maxZipTotalBytes {
		return "", nil, errors.New("zip archive exceeds 32 MiB limit")
	}

	zr, err := zip.NewReader(bytes.NewReader(zipBytes), int64(len(zipBytes)))
	if err != nil {
		return "", nil, fmt.Errorf("invalid zip archive: %w", err)
	}
	if len(zr.File) > maxZipEntries {
		return "", nil, fmt.Errorf("zip archive contains too many entries (max %d)", maxZipEntries)
	}

	var totalRead int64
	var rawFiles []RawUploadFile

	for _, zf := range zr.File {
		if zf.FileInfo().IsDir() {
			continue
		}
		entryName := strings.ReplaceAll(zf.Name, "\\", "/")
		if strings.Contains(entryName, "..") {
			return "", nil, errors.New("unsafe relative path '..' rejected in zip archive")
		}
		lower := strings.ToLower(entryName)
		if !lean.HasSupportedExtension(entryName) && !strings.HasSuffix(lower, SidecarExt) {
			continue
		}

		rc, openErr := zf.Open()
		if openErr != nil {
			return "", nil, openErr
		}
		remain := maxZipTotalBytes - totalRead + 1
		data, readErr := io.ReadAll(io.LimitReader(rc, remain))
		_ = rc.Close()
		if readErr != nil {
			return "", nil, readErr
		}
		totalRead += int64(len(data))
		if totalRead > maxZipTotalBytes {
			return "", nil, errors.New("uncompressed zip contents exceed 32 MiB limit")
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

func containsDiscoveredPath(paths []discoveredWorkspaceFile, target string) bool {
	if target == "" {
		return false
	}
	for _, p := range paths {
		if p.relPOSIX == target {
			return true
		}
	}
	return false
}

func containsFilePath(files []WorkspaceFileEntry, target string) bool {
	if target == "" {
		return false
	}
	for _, f := range files {
		if f.Path == target {
			return true
		}
	}
	return false
}
