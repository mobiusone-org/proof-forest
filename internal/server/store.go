package server

import (
	"archive/zip"
	"bytes"
	"embed"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"sync"
	"time"

	"prfrst/internal/lean"
)

const (
	projectMetaFilename = ".prfrst-project.json"
	maxZipEntries       = 250
	maxZipTotalBytes    = 32 << 20 // 32 MiB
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
	Files  []WorkspaceFileEntry `json:"files"`
	Forest *lean.ProofForest    `json:"forest,omitempty"`
}

type RawUploadFile struct {
	Path    string `json:"path"`
	Content string `json:"content"`
}

type WorkspaceStore struct {
	mu         sync.RWMutex
	rootDir    string
	examplesFS embed.FS
	templates  []WorkspaceTemplate
}

func defaultTemplates() []WorkspaceTemplate {
	return []WorkspaceTemplate{
		{
			ID:          "logic",
			Slug:        "01-logic",
			Title:       "01 · Constructive Logic & Coupled ?m",
			Subtitle:    "Natural Deduction Forest",
			Description: "Forward `have` cuts, modus ponens lemma reuse, coupled existential witness `?w`, and an open `sorry` frontier.",
			ActiveFile:  "LogicForest.lean",
			Files:       []string{"LogicForest.lean"},
		},
		{
			ID:          "nat",
			Slug:        "02-nat",
			Title:       "02 · Peano Arithmetic & Macro Folding",
			Subtitle:    "Induction + Rewrite + omega",
			Description: "Structural `induction` with `zero`/`succ` scopes, equational `rw` chains, and collapsed `omega` macro leaves.",
			ActiveFile:  "NatArithmetic.lean",
			Files:       []string{"NatArithmetic.lean"},
		},
		{
			ID:          "topology",
			Slug:        "03-topology",
			Title:       "03 · Continuity & Preimage Forest",
			Subtitle:    "Set & Filter Reasoning",
			Description: "Multi-lemma topological proof forest linking open-set intersection preservation to continuous composition.",
			ActiveFile:  "TopologySets.lean",
			Files:       []string{"TopologySets.lean"},
		},
		{
			ID:          "modular",
			Slug:        "04-modular",
			Title:       "04 · Modular Multi-File Imports",
			Subtitle:    "Folder Hierarchy + import Modular.Basic",
			Description: "Two-file modular workspace demonstrating intra-project `import Modular.Basic` resolution and cross-file lemma suggestions.",
			ActiveFile:  "Modular/Main.lean",
			Files:       []string{"Modular/Basic.lean", "Modular/Main.lean"},
		},
		{
			ID:          "stress",
			Slug:        "05-stress",
			Title:       "05 · Large-Scale Benchmark (~1,400 Nodes)",
			Subtitle:    "1,400-Node Stress Forest",
			Description: "Auto-generated 29-theorem valid Lean 4 file (~1,400 derivation nodes) parsed through the standard pipeline.",
			ActiveFile:  "StressBenchmark.lean",
			Files:       []string{"StressBenchmark.lean"},
		},
	}
}

func NewWorkspaceStore(examplesFS embed.FS, rootDir string) (*WorkspaceStore, error) {
	if strings.TrimSpace(rootDir) == "" {
		tmp, err := os.MkdirTemp("", "prfrst-workspaces-*")
		if err != nil {
			return nil, err
		}
		rootDir = tmp
	}
	absRoot, err := filepath.Abs(rootDir)
	if err != nil {
		return nil, err
	}
	if err := os.MkdirAll(absRoot, 0o755); err != nil {
		return nil, err
	}

	st := &WorkspaceStore{
		rootDir:    absRoot,
		examplesFS: examplesFS,
		templates:  defaultTemplates(),
	}
	if err := st.ensureSeeded(); err != nil {
		return nil, err
	}
	return st, nil
}

func (s *WorkspaceStore) RootDir() string {
	return s.rootDir
}

func (s *WorkspaceStore) Templates() []WorkspaceTemplate {
	out := make([]WorkspaceTemplate, len(s.templates))
	copy(out, s.templates)
	return out
}

func (s *WorkspaceStore) ensureSeeded() error {
	s.mu.Lock()
	defer s.mu.Unlock()

	entries, err := os.ReadDir(s.rootDir)
	if err != nil {
		return err
	}
	hasAny := false
	for _, ent := range entries {
		if ent.IsDir() && !strings.HasPrefix(ent.Name(), ".") {
			hasAny = true
			break
		}
	}
	if hasAny {
		return nil
	}

	for _, tmpl := range s.templates {
		if _, err := s.materializeTemplateLocked(tmpl.Slug, tmpl.Title, tmpl); err != nil {
			return err
		}
	}
	return nil
}

func (s *WorkspaceStore) materializeTemplateLocked(wsID, customTitle string, tmpl WorkspaceTemplate) (WorkspaceMeta, error) {
	wsDir, err := s.resolveWorkspaceDirLocked(wsID)
	if err != nil {
		return WorkspaceMeta{}, err
	}
	if err := os.MkdirAll(wsDir, 0o755); err != nil {
		return WorkspaceMeta{}, err
	}

	for _, relPath := range tmpl.Files {
		rawBytes, readErr := s.examplesFS.ReadFile("examples/" + relPath)
		if readErr != nil {
			return WorkspaceMeta{}, fmt.Errorf("missing embedded template %s: %w", relPath, readErr)
		}
		if err := s.writeWorkspaceFileLocked(wsDir, relPath, string(rawBytes), nil); err != nil {
			return WorkspaceMeta{}, err
		}
	}

	title := strings.TrimSpace(customTitle)
	if title == "" {
		title = tmpl.Title
	}
	meta := WorkspaceMeta{
		ID:          wsID,
		Title:       title,
		Description: tmpl.Description,
		TemplateID:  tmpl.ID,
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
	s = strings.TrimSuffix(s, ".lean")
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

func (s *WorkspaceStore) uniqueWorkspaceIDLocked(preferred string) string {
	base := slugifyWorkspaceID(preferred)
	cand := base
	for i := 2; i < 500; i++ {
		wsDir := filepath.Join(s.rootDir, cand)
		if _, err := os.Stat(wsDir); os.IsNotExist(err) {
			return cand
		}
		cand = fmt.Sprintf("%s-%d", base, i)
	}
	return fmt.Sprintf("%s-%d", base, time.Now().Unix())
}

func (s *WorkspaceStore) resolveWorkspaceDirLocked(wsID string) (string, error) {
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

func sidecarRelPathForLean(normLeanPath string) string {
	ext := path.Ext(normLeanPath)
	return strings.TrimSuffix(normLeanPath, ext) + ".prfrst.json"
}

func hasMeaningfulLayout(layout *lean.SidecarLayout) bool {
	if layout == nil {
		return false
	}
	return len(layout.TreeOffsets) > 0 ||
		len(layout.NodeOffsets) > 0 ||
		len(layout.FoldedNodes) > 0 ||
		len(layout.Notes) > 0 ||
		strings.TrimSpace(layout.Title) != "" ||
		(layout.Orientation != "" && layout.Orientation != "gentzen")
}

func (s *WorkspaceStore) writeWorkspaceFileLocked(wsDir, rawLeanPath, source string, layout *lean.SidecarLayout) error {
	normLean, err := lean.NormalizeLeanWorkspacePath(rawLeanPath)
	if err != nil {
		return err
	}
	_, fullLean, err := resolveSafeFileInWorkspace(wsDir, normLean)
	if err != nil {
		return err
	}

	drv := lean.DriverForFilename(normLean)
	if layout == nil {
		layout = drv.ExtractEmbeddedLayout(source)
	}
	cleanLean := drv.StripEmbeddedLayout(source)

	if err := os.MkdirAll(filepath.Dir(fullLean), 0o755); err != nil {
		return err
	}
	if err := atomicWriteFile(fullLean, []byte(cleanLean)); err != nil {
		return err
	}

	scRel := sidecarRelPathForLean(normLean)
	_, fullSidecar, err := resolveSafeFileInWorkspace(wsDir, scRel)
	if err != nil {
		return err
	}
	if hasMeaningfulLayout(layout) {
		scBytes, mErr := json.MarshalIndent(layout, "", "  ")
		if mErr == nil {
			_ = atomicWriteFile(fullSidecar, append(scBytes, '\n'))
		}
	} else {
		_ = os.Remove(fullSidecar)
	}
	return nil
}

func atomicWriteFile(targetPath string, content []byte) error {
	dir := filepath.Dir(targetPath)
	tmp, err := os.CreateTemp(dir, ".prfrst-tmp-*")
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

func readProjectMetaFile(wsDir, wsID string) WorkspaceMeta {
	metaPath := filepath.Join(wsDir, projectMetaFilename)
	var meta WorkspaceMeta
	if b, err := os.ReadFile(metaPath); err == nil {
		_ = json.Unmarshal(b, &meta)
	}
	meta.ID = wsID
	if strings.TrimSpace(meta.Title) == "" {
		meta.Title = wsID
	}
	return meta
}

func writeProjectMetaFile(wsDir string, meta WorkspaceMeta) error {
	metaPath := filepath.Join(wsDir, projectMetaFilename)
	b, err := json.MarshalIndent(meta, "", "  ")
	if err != nil {
		return err
	}
	return atomicWriteFile(metaPath, append(b, '\n'))
}

func (s *WorkspaceStore) scanWorkspaceFilesLocked(wsDir string) ([]WorkspaceFileEntry, error) {
	var files []WorkspaceFileEntry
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
		if !strings.HasSuffix(strings.ToLower(name), ".lean") {
			return nil
		}
		if strings.EqualFold(name, "lakefile.lean") {
			return nil
		}

		relOS, rErr := filepath.Rel(wsDir, curPath)
		if rErr != nil {
			return nil
		}
		relPOSIX, nErr := lean.NormalizeLeanWorkspacePath(filepath.ToSlash(relOS))
		if nErr != nil {
			return nil
		}

		rawBytes, readErr := os.ReadFile(curPath)
		if readErr != nil {
			return nil
		}
		rawStr := string(rawBytes)
		drv := lean.DriverForFilename(relPOSIX)
		var layout *lean.SidecarLayout

		scRel := sidecarRelPathForLean(relPOSIX)
		if _, scFull, scErr := resolveSafeFileInWorkspace(wsDir, scRel); scErr == nil {
			if scBytes, err := os.ReadFile(scFull); err == nil {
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
			Path:   relPOSIX,
			Source: cleanSrc,
			Layout: layout,
		})
		return nil
	})
	if err != nil {
		return nil, err
	}

	sort.Slice(files, func(i, j int) bool {
		return files[i].Path < files[j].Path
	})
	return files, nil
}

func (s *WorkspaceStore) ListWorkspaces() ([]WorkspaceMeta, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()

	entries, err := os.ReadDir(s.rootDir)
	if err != nil {
		return nil, err
	}
	var out []WorkspaceMeta
	for _, ent := range entries {
		if !ent.IsDir() || strings.HasPrefix(ent.Name(), ".") {
			continue
		}
		wsID := ent.Name()
		wsDir, dErr := s.resolveWorkspaceDirLocked(wsID)
		if dErr != nil {
			continue
		}
		files, fErr := s.scanWorkspaceFilesLocked(wsDir)
		if fErr != nil || len(files) == 0 {
			continue
		}
		meta := readProjectMetaFile(wsDir, wsID)
		meta.FileCount = len(files)
		if !containsFilePath(files, meta.ActiveFile) {
			meta.ActiveFile = files[0].Path
		}
		if meta.UpdatedAt == "" {
			if info, iErr := ent.Info(); iErr == nil {
				meta.UpdatedAt = info.ModTime().UTC().Format(time.RFC3339)
			}
		}
		out = append(out, meta)
	}

	sort.Slice(out, func(i, j int) bool {
		return out[i].ID < out[j].ID
	})
	return out, nil
}

func (s *WorkspaceStore) CreateWorkspace(title, templateID string) (*WorkspaceSnapshot, error) {
	s.mu.Lock()
	defer s.mu.Unlock()

	cleanTitle := strings.TrimSpace(title)
	if templateID != "" {
		for _, tmpl := range s.templates {
			if tmpl.ID == templateID || tmpl.Slug == templateID {
				if cleanTitle == "" {
					cleanTitle = tmpl.Title
				}
				wsID := s.uniqueWorkspaceIDLocked(cleanTitle)
				if _, err := s.materializeTemplateLocked(wsID, cleanTitle, tmpl); err != nil {
					return nil, err
				}
				return s.loadWorkspaceLocked(wsID)
			}
		}
		return nil, fmt.Errorf("unknown workspace template %q", templateID)
	}

	if cleanTitle == "" {
		cleanTitle = "New Proof Workspace"
	}
	wsID := s.uniqueWorkspaceIDLocked(cleanTitle)
	wsDir, err := s.resolveWorkspaceDirLocked(wsID)
	if err != nil {
		return nil, err
	}
	if err := os.MkdirAll(wsDir, 0o755); err != nil {
		return nil, err
	}

	starterSource := "-- Lean 4 Proof Forest Workspace\n\ntheorem starter_goal (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  sorry\n"
	if err := s.writeWorkspaceFileLocked(wsDir, "Main.lean", starterSource, nil); err != nil {
		return nil, err
	}

	meta := WorkspaceMeta{
		ID:         wsID,
		Title:      cleanTitle,
		ActiveFile: "Main.lean",
		FileCount:  1,
		UpdatedAt:  time.Now().UTC().Format(time.RFC3339),
	}
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		return nil, err
	}
	return s.loadWorkspaceLocked(wsID)
}

func (s *WorkspaceStore) LoadWorkspace(wsID string) (*WorkspaceSnapshot, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.loadWorkspaceLocked(wsID)
}

func (s *WorkspaceStore) loadWorkspaceLocked(wsID string) (*WorkspaceSnapshot, error) {
	wsDir, err := s.resolveWorkspaceDirLocked(wsID)
	if err != nil {
		return nil, err
	}
	info, err := os.Stat(wsDir)
	if err != nil || !info.IsDir() {
		return nil, fmt.Errorf("workspace %q not found", wsID)
	}

	files, err := s.scanWorkspaceFilesLocked(wsDir)
	if err != nil {
		return nil, err
	}
	if len(files) == 0 {
		starter := "-- Empty workspace\n"
		_ = s.writeWorkspaceFileLocked(wsDir, "Main.lean", starter, nil)
		files = []WorkspaceFileEntry{{Path: "Main.lean", Source: starter}}
	}

	meta := readProjectMetaFile(wsDir, wsID)
	meta.FileCount = len(files)
	if !containsFilePath(files, meta.ActiveFile) {
		meta.ActiveFile = files[0].Path
	}

	return &WorkspaceSnapshot{
		WorkspaceMeta: meta,
		Files:         files,
	}, nil
}

func (s *WorkspaceStore) UpdateWorkspaceMeta(wsID, newTitle, activeFile string) (*WorkspaceSnapshot, error) {
	s.mu.Lock()
	defer s.mu.Unlock()

	wsDir, err := s.resolveWorkspaceDirLocked(wsID)
	if err != nil {
		return nil, err
	}
	if _, err := os.Stat(wsDir); err != nil {
		return nil, fmt.Errorf("workspace %q not found", wsID)
	}

	meta := readProjectMetaFile(wsDir, wsID)
	if strings.TrimSpace(newTitle) != "" {
		meta.Title = strings.TrimSpace(newTitle)
	}
	if strings.TrimSpace(activeFile) != "" {
		if norm, nErr := lean.NormalizeLeanWorkspacePath(activeFile); nErr == nil {
			meta.ActiveFile = norm
		}
	}
	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := writeProjectMetaFile(wsDir, meta); err != nil {
		return nil, err
	}
	return s.loadWorkspaceLocked(wsID)
}

func (s *WorkspaceStore) DeleteWorkspace(wsID string) error {
	s.mu.Lock()
	defer s.mu.Unlock()

	wsDir, err := s.resolveWorkspaceDirLocked(wsID)
	if err != nil {
		return err
	}
	if _, err := os.Stat(wsDir); err != nil {
		return fmt.Errorf("workspace %q not found", wsID)
	}
	if err := os.RemoveAll(wsDir); err != nil {
		return err
	}

	// Ensure server never ends up with zero workspaces
	entries, _ := os.ReadDir(s.rootDir)
	hasRemaining := false
	for _, ent := range entries {
		if ent.IsDir() && !strings.HasPrefix(ent.Name(), ".") {
			hasRemaining = true
			break
		}
	}
	if !hasRemaining && len(s.templates) > 0 {
		_, _ = s.materializeTemplateLocked(s.templates[0].Slug, s.templates[0].Title, s.templates[0])
	}
	return nil
}

func (s *WorkspaceStore) SaveFile(wsID, relPath, source string, layout *lean.SidecarLayout, setActive bool) (*WorkspaceSnapshot, string, error) {
	s.mu.Lock()
	defer s.mu.Unlock()

	wsDir, err := s.resolveWorkspaceDirLocked(wsID)
	if err != nil {
		return nil, "", err
	}
	if _, err := os.Stat(wsDir); err != nil {
		return nil, "", fmt.Errorf("workspace %q not found", wsID)
	}

	normLean, err := lean.NormalizeLeanWorkspacePath(relPath)
	if err != nil {
		return nil, "", err
	}
	if err := s.writeWorkspaceFileLocked(wsDir, normLean, source, layout); err != nil {
		return nil, "", err
	}

	meta := readProjectMetaFile(wsDir, wsID)
	if setActive || meta.ActiveFile == "" {
		meta.ActiveFile = normLean
	}
	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	_ = writeProjectMetaFile(wsDir, meta)

	snap, err := s.loadWorkspaceLocked(wsID)
	return snap, normLean, err
}

func (s *WorkspaceStore) RenameEntry(wsID, oldPath, newPath string) (*WorkspaceSnapshot, string, error) {
	s.mu.Lock()
	defer s.mu.Unlock()

	wsDir, err := s.resolveWorkspaceDirLocked(wsID)
	if err != nil {
		return nil, "", err
	}
	normOld, fullOld, err := resolveSafeFileInWorkspace(wsDir, oldPath)
	if err != nil {
		return nil, "", err
	}
	info, err := os.Stat(fullOld)
	if err != nil {
		// Try with `.lean` suffix if caller omitted extension
		normOldLean, nErr := lean.NormalizeLeanWorkspacePath(oldPath)
		if nErr != nil {
			return nil, "", fmt.Errorf("source path %q not found", oldPath)
		}
		normOld, fullOld, err = resolveSafeFileInWorkspace(wsDir, normOldLean)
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
		normNewLean, nErr := lean.NormalizeLeanWorkspacePath(newPath)
		if nErr != nil {
			return nil, "", nErr
		}
		_, fullNewLean, fErr := resolveSafeFileInWorkspace(wsDir, normNewLean)
		if fErr != nil {
			return nil, "", fErr
		}
		if normOld == normNewLean {
			snap, lErr := s.loadWorkspaceLocked(wsID)
			return snap, normNewLean, lErr
		}
		if _, existsErr := os.Stat(fullNewLean); existsErr == nil {
			return nil, "", fmt.Errorf("file %q already exists", normNewLean)
		}
		if err := os.MkdirAll(filepath.Dir(fullNewLean), 0o755); err != nil {
			return nil, "", err
		}
		if err := os.Rename(fullOld, fullNewLean); err != nil {
			return nil, "", err
		}

		// Move companion `.prfrst.json` sidecar if present
		oldScRel := sidecarRelPathForLean(normOld)
		newScRel := sidecarRelPathForLean(normNewLean)
		if _, fullOldSc, sErr1 := resolveSafeFileInWorkspace(wsDir, oldScRel); sErr1 == nil {
			if _, fullNewSc, sErr2 := resolveSafeFileInWorkspace(wsDir, newScRel); sErr2 == nil {
				if _, stErr := os.Stat(fullOldSc); stErr == nil {
					_ = os.Rename(fullOldSc, fullNewSc)
				}
			}
		}

		cleanupEmptyParents(wsDir, filepath.Dir(fullOld))
		if meta.ActiveFile == normOld {
			meta.ActiveFile = normNewLean
		}
		resultingPath = normNewLean
	}

	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	_ = writeProjectMetaFile(wsDir, meta)
	snap, err := s.loadWorkspaceLocked(wsID)
	return snap, resultingPath, err
}

func (s *WorkspaceStore) DeleteEntry(wsID, targetPath string) (*WorkspaceSnapshot, error) {
	s.mu.Lock()
	defer s.mu.Unlock()

	wsDir, err := s.resolveWorkspaceDirLocked(wsID)
	if err != nil {
		return nil, err
	}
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
		if strings.HasSuffix(strings.ToLower(normTarget), ".lean") {
			scRel := sidecarRelPathForLean(normTarget)
			if _, fullSc, sErr := resolveSafeFileInWorkspace(wsDir, scRel); sErr == nil {
				_ = os.Remove(fullSc)
			}
		}
	}
	cleanupEmptyParents(wsDir, filepath.Dir(fullTarget))

	// Ensure workspace always keeps at least one `.lean` file
	files, _ := s.scanWorkspaceFilesLocked(wsDir)
	if len(files) == 0 {
		starter := "-- Lean 4 Proof Forest Workspace\n\ntheorem scratch_goal (P : Prop) (hp : P) : P := by\n  exact hp\n"
		_ = s.writeWorkspaceFileLocked(wsDir, "Main.lean", starter, nil)
	}

	meta := readProjectMetaFile(wsDir, wsID)
	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	_ = writeProjectMetaFile(wsDir, meta)

	return s.loadWorkspaceLocked(wsID)
}

func (s *WorkspaceStore) ReadSourceMap(wsID string) (map[string]string, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()

	wsDir, err := s.resolveWorkspaceDirLocked(wsID)
	if err != nil {
		return nil, err
	}
	files, err := s.scanWorkspaceFilesLocked(wsDir)
	if err != nil {
		return nil, err
	}
	out := make(map[string]string, len(files))
	for _, f := range files {
		out[f.Path] = f.Source
	}
	return out, nil
}

// ImportEntries creates a new workspace (when `targetWsID == ""`) or merges files into an existing workspace.
func (s *WorkspaceStore) ImportEntries(title, targetWsID string, entries []WorkspaceFileEntry) (*WorkspaceSnapshot, error) {
	if len(entries) == 0 {
		return nil, errors.New("no valid .lean files found to import")
	}

	s.mu.Lock()
	defer s.mu.Unlock()

	wsID := strings.TrimSpace(targetWsID)
	var wsDir string
	var err error
	isNew := false

	if wsID == "" {
		isNew = true
		cleanTitle := strings.TrimSpace(title)
		if cleanTitle == "" {
			cleanTitle = strings.TrimSuffix(path.Base(entries[0].Path), ".lean")
		}
		wsID = s.uniqueWorkspaceIDLocked(cleanTitle)
		wsDir, err = s.resolveWorkspaceDirLocked(wsID)
		if err != nil {
			return nil, err
		}
		if err := os.MkdirAll(wsDir, 0o755); err != nil {
			return nil, err
		}
	} else {
		wsDir, err = s.resolveWorkspaceDirLocked(wsID)
		if err != nil {
			return nil, err
		}
		if _, stErr := os.Stat(wsDir); stErr != nil {
			return nil, fmt.Errorf("target workspace %q not found", wsID)
		}
	}

	var firstImportedPath string
	for _, ent := range entries {
		normLean, nErr := lean.NormalizeLeanWorkspacePath(ent.Path)
		if nErr != nil {
			continue
		}
		if err := s.writeWorkspaceFileLocked(wsDir, normLean, ent.Source, ent.Layout); err != nil {
			return nil, err
		}
		if firstImportedPath == "" {
			firstImportedPath = normLean
		}
	}
	if firstImportedPath == "" {
		return nil, errors.New("no valid .lean paths in import payload")
	}

	meta := readProjectMetaFile(wsDir, wsID)
	if isNew && strings.TrimSpace(title) != "" {
		meta.Title = strings.TrimSpace(title)
	}
	meta.ActiveFile = firstImportedPath
	meta.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	_ = writeProjectMetaFile(wsDir, meta)

	return s.loadWorkspaceLocked(wsID)
}

// PairRawUploadFiles pairs `<Stem>.lean` files with `<Stem>.prfrst.json` sidecar files
// and strips any shared single root folder prefix (e.g. from `webkitdirectory` or `.zip`).
func PairRawUploadFiles(rawFiles []RawUploadFile) (suggestedTitle string, paired []WorkspaceFileEntry, err error) {
	type cleanedRaw struct {
		segs    []string
		content string
	}
	var usable []cleanedRaw
	for _, rf := range rawFiles {
		p := strings.TrimSpace(strings.ReplaceAll(rf.Path, "\\", "/"))
		p = strings.TrimLeft(p, "/")
		if p == "" || strings.Contains(p, "..") {
			continue
		}
		segs := strings.Split(p, "/")
		skip := false
		cleanSegs := make([]string, 0, len(segs))
		for _, sg := range segs {
			sg = strings.TrimSpace(sg)
			if sg == "" || sg == "." {
				continue
			}
			lower := strings.ToLower(sg)
			if strings.HasPrefix(sg, ".") || lower == "__macosx" || lower == "build" || lower == "node_modules" {
				skip = true
				break
			}
			cleanSegs = append(cleanSegs, sg)
		}
		if skip || len(cleanSegs) == 0 {
			continue
		}
		lastLower := strings.ToLower(cleanSegs[len(cleanSegs)-1])
		if lastLower == "lakefile.lean" {
			continue
		}
		if strings.HasSuffix(lastLower, ".lean") || strings.HasSuffix(lastLower, ".prfrst.json") {
			usable = append(usable, cleanedRaw{segs: cleanSegs, content: rf.Content})
		}
	}
	if len(usable) == 0 {
		return "", nil, errors.New("no .lean files found")
	}

	// Strip common outer wrapper directory if every uploaded file sits under the same top folder
	// (e.g. `my-project/Modular/Basic.lean` -> title `my-project`, path `Modular/Basic.lean`).
	// Wait: only strip if ALL files have >= 2 segments and share `segs[0]`, AND check whether `import <segs[0]>...` is used!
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

	leanByPath := map[string]string{}
	sidecarByStem := map[string]*lean.SidecarLayout{}

	for _, u := range usable {
		rel := strings.Join(u.segs, "/")
		norm, nErr := lean.NormalizeWorkspacePath(rel)
		if nErr != nil {
			continue
		}
		lower := strings.ToLower(norm)
		if strings.HasSuffix(lower, ".prfrst.json") {
			stem := norm[:len(norm)-len(".prfrst.json")]
			var sc lean.SidecarLayout
			if json.Unmarshal([]byte(u.content), &sc) == nil {
				sidecarByStem[stem] = &sc
			}
		} else if strings.HasSuffix(lower, ".lean") {
			leanByPath[norm] = u.content
		}
	}

	if len(leanByPath) == 0 {
		return "", nil, errors.New("no valid .lean source files found")
	}

	paths := make([]string, 0, len(leanByPath))
	for p := range leanByPath {
		paths = append(paths, p)
	}
	sort.Strings(paths)

	for _, p := range paths {
		rawSrc := leanByPath[p]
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
		suggestedTitle = strings.TrimSuffix(path.Base(paired[0].Path), ".lean")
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
		normLean, err := lean.NormalizeLeanWorkspacePath(f.Path)
		if err != nil {
			continue
		}
		drv := lean.DriverForFilename(normLean)
		cleanLean := drv.StripEmbeddedLayout(f.Source)
		outLean := cleanLean
		if mode == "embedded" && hasMeaningfulLayout(f.Layout) {
			outLean = drv.EmbedLayoutComment(cleanLean, f.Layout)
		}

		hdr := &zip.FileHeader{
			Name:     prefix + normLean,
			Method:   zip.Deflate,
			Modified: now,
		}
		w, err := zw.CreateHeader(hdr)
		if err != nil {
			_ = zw.Close()
			return nil, err
		}
		if _, err := w.Write([]byte(outLean)); err != nil {
			_ = zw.Close()
			return nil, err
		}

		if mode != "embedded" && hasMeaningfulLayout(f.Layout) {
			scBytes, mErr := json.MarshalIndent(f.Layout, "", "  ")
			if mErr == nil {
				scHdr := &zip.FileHeader{
					Name:     prefix + sidecarRelPathForLean(normLean),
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

// ParseZipArchive safely extracts `.lean` and `.prfrst.json` files from a `.zip` archive,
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
		if !strings.HasSuffix(lower, ".lean") && !strings.HasSuffix(lower, ".prfrst.json") {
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
