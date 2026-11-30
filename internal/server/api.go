package server

import (
	"embed"
	"encoding/json"
	"fmt"
	"io"
	"io/fs"
	"net/http"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"

	"prfrst/internal/lean"
)

type PresetMeta struct {
	ID          string `json:"id"`
	Title       string `json:"title"`
	Subtitle    string `json:"subtitle"`
	Filename    string `json:"filename"`
	Description string `json:"description"`
}

type Server struct {
	examplesFS embed.FS
	workDir    string
	store      *WorkspaceStore
	presets    []PresetMeta
}

func New(examplesFS embed.FS, workDir string) *Server {
	var wsRoot string
	if strings.TrimSpace(workDir) != "" {
		wsRoot = filepath.Join(workDir, "workspaces")
	}
	return NewWithWorkspaces(examplesFS, workDir, wsRoot)
}

func NewWithWorkspaces(examplesFS embed.FS, workDir, workspacesDir string) *Server {
	store, err := NewWorkspaceStore(examplesFS, workspacesDir)
	if err != nil {
		// Fall back to an ephemeral temp workspace store if preferred directory is unwritable
		store, _ = NewWorkspaceStore(examplesFS, "")
	}

	return &Server{
		examplesFS: examplesFS,
		workDir:    workDir,
		store:      store,
		presets: []PresetMeta{
			{
				ID:          "logic",
				Title:       "01 // Constructive Logic & Coupled ?m",
				Subtitle:    "Natural Deduction Forest",
				Filename:    "LogicForest.lean",
				Description: "Forward `have` cuts, modus ponens lemma reuse, coupled existential witness `?w`, and an open `sorry` frontier.",
			},
			{
				ID:          "nat",
				Title:       "02 // Peano Arithmetic & Macro Folding",
				Subtitle:    "Induction + Rewrite + omega",
				Filename:    "NatArithmetic.lean",
				Description: "Structural `induction` with `zero`/`succ` scopes, equational `rw` chains, and collapsed `omega`/`simp` macro leaves.",
			},
			{
				ID:          "topology",
				Title:       "03 // Continuity & Preimage Forest",
				Subtitle:    "Set & Filter Reasoning",
				Filename:    "TopologySets.lean",
				Description: "Multi-lemma topological proof forest linking open-set intersection preservation to continuous composition.",
			},
			{
				ID:          "stress",
				Title:       "04 // Large-Scale Benchmark (~1,400 Nodes)",
				Subtitle:    "1,400-Node Stress Forest",
				Filename:    "StressBenchmark.lean",
				Description: "Auto-generated 29-theorem valid Lean 4 file (~1,400 derivation nodes) parsed through the standard pipeline.",
			},
		},
	}
}

func (s *Server) RegisterRoutes(mux *http.ServeMux, webFS fs.FS) {
	mux.HandleFunc("GET /api/status", s.handleStatus)
	mux.HandleFunc("GET /api/presets", s.handlePresets)
	mux.HandleFunc("GET /api/preset/{id}", s.handleLoadPreset)
	mux.HandleFunc("POST /api/elaborate", s.handleElaborate)
	mux.HandleFunc("POST /api/mutate", s.handleMutate)
	mux.HandleFunc("GET /api/stress", s.handleStress)
	mux.HandleFunc("POST /api/export", s.handleExport)
	mux.HandleFunc("POST /api/export-zip", s.handleExportZip)

	// Server-Backed Cloud Workspace & Project Directory Endpoints
	mux.HandleFunc("GET /api/workspaces", s.handleListWorkspaces)
	mux.HandleFunc("POST /api/workspaces", s.handleCreateWorkspace)
	mux.HandleFunc("POST /api/workspaces/import", s.handleImportWorkspace)
	mux.HandleFunc("GET /api/workspaces/{ws}", s.handleGetWorkspace)
	mux.HandleFunc("PATCH /api/workspaces/{ws}", s.handleUpdateWorkspace)
	mux.HandleFunc("DELETE /api/workspaces/{ws}", s.handleDeleteWorkspace)
	mux.HandleFunc("PUT /api/workspaces/{ws}/file", s.handleSaveWorkspaceFile)
	mux.HandleFunc("POST /api/workspaces/{ws}/rename", s.handleRenameWorkspaceEntry)
	mux.HandleFunc("DELETE /api/workspaces/{ws}/file", s.handleDeleteWorkspaceEntry)
	mux.HandleFunc("GET /api/workspaces/{ws}/export-zip", s.handleExportWorkspaceZip)

	mux.Handle("/", http.FileServer(http.FS(webFS)))
}

func (s *Server) handleStatus(w http.ResponseWriter, r *http.Request) {
	st := lean.DetectLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
	writeJSON(w, http.StatusOK, st)
}

func (s *Server) handlePresets(w http.ResponseWriter, r *http.Request) {
	writeJSON(w, http.StatusOK, map[string]any{
		"presets":   s.presets,
		"templates": s.store.Templates(),
	})
}

func (s *Server) handleLoadPreset(w http.ResponseWriter, r *http.Request) {
	id := r.PathValue("id")
	var chosen *PresetMeta
	for i := range s.presets {
		if s.presets[i].ID == id {
			chosen = &s.presets[i]
			break
		}
	}
	if chosen == nil {
		writeError(w, http.StatusNotFound, "unknown preset id")
		return
	}

	b, err := s.examplesFS.ReadFile("examples/" + chosen.Filename)
	if err != nil {
		writeError(w, http.StatusInternalServerError, "missing embedded preset")
		return
	}
	forest := lean.ElaborateLeanSource(chosen.Filename, string(b), nil)
	writeJSON(w, http.StatusOK, forest)
}

func (s *Server) mergedWorkspaceSources(workspaceID string, overrides map[string]string) map[string]string {
	var merged map[string]string
	if strings.TrimSpace(workspaceID) != "" && s.store != nil {
		if diskMap, err := s.store.ReadSourceMap(workspaceID); err == nil {
			merged = diskMap
		}
	}
	if len(overrides) > 0 {
		if merged == nil {
			merged = make(map[string]string, len(overrides))
		}
		for k, v := range overrides {
			merged[k] = v
		}
	}
	return merged
}

func (s *Server) handleElaborate(w http.ResponseWriter, r *http.Request) {
	var req struct {
		WorkspaceID    string              `json:"workspaceId,omitempty"`
		WorkspaceFiles map[string]string   `json:"workspaceFiles,omitempty"`
		Filename       string              `json:"filename"`
		Source         string              `json:"source"`
		Layout         *lean.SidecarLayout `json:"layout,omitempty"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid JSON payload")
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = "Scratchpad.lean"
	}
	wsFiles := s.mergedWorkspaceSources(req.WorkspaceID, req.WorkspaceFiles)
	drv := lean.DriverForFilename(req.Filename)
	forest := drv.Elaborate(req.Filename, req.Source, req.Layout, wsFiles)
	writeJSON(w, http.StatusOK, forest)
}

func (s *Server) handleMutate(w http.ResponseWriter, r *http.Request) {
	var req lean.MutateRequest
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid JSON mutation payload")
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = "Scratchpad.lean"
	}
	req.WorkspaceFiles = s.mergedWorkspaceSources(req.WorkspaceID, req.WorkspaceFiles)

	drv := lean.DriverForFilename(req.Filename)
	res, err := drv.Mutate(req)
	if err != nil {
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}

	// Persist mutated source & updated layout directly into the server workspace when workspaceId is provided
	if strings.TrimSpace(req.WorkspaceID) != "" && s.store != nil && res.Forest != nil {
		persistedLayout := extractLayoutFromForest(res.Forest, req.Layout)
		_, _, _ = s.store.SaveFile(req.WorkspaceID, req.Filename, res.Forest.Source, persistedLayout, true)
	}

	writeJSON(w, http.StatusOK, res)
}

func extractLayoutFromForest(forest *lean.ProofForest, base *lean.SidecarLayout) *lean.SidecarLayout {
	out := &lean.SidecarLayout{
		Version:     1,
		Orientation: "gentzen",
		TreeOffsets: map[string]lean.Vec2{},
		NodeOffsets: map[string]lean.Vec2{},
		FoldedNodes: map[string]bool{},
	}
	if base != nil {
		if base.Orientation != "" {
			out.Orientation = base.Orientation
		}
		if base.Title != "" {
			out.Title = base.Title
		}
	}
	if forest == nil {
		return out
	}
	if len(forest.Notes) > 0 {
		out.Notes = append([]lean.BoardNote{}, forest.Notes...)
	}
	for _, t := range forest.Trees {
		if t.RootOffset != nil {
			out.TreeOffsets[t.Name] = *t.RootOffset
		}
		for _, n := range t.Nodes {
			if n.PinOffset != nil {
				out.NodeOffsets[n.ID] = *n.PinOffset
			}
			if n.Folded {
				out.FoldedNodes[n.ID] = true
			}
		}
	}
	return out
}

func (s *Server) handleStress(w http.ResponseWriter, r *http.Request) {
	nodes := 1400
	if raw := r.URL.Query().Get("nodes"); raw != "" {
		if parsed, err := strconv.Atoi(raw); err == nil {
			nodes = parsed
		}
	}
	forest := lean.GenerateStressForest(nodes)
	writeJSON(w, http.StatusOK, forest)
}

func (s *Server) handleExport(w http.ResponseWriter, r *http.Request) {
	var req struct {
		Filename string              `json:"filename"`
		Source   string              `json:"source"`
		Mode     string              `json:"mode"` // sidecar | embedded
		Layout   *lean.SidecarLayout `json:"layout"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid export payload")
		return
	}

	baseName := filepath.Base(req.Filename)
	if baseName == "." || baseName == "/" || baseName == "" {
		baseName = "ExportedProof.lean"
	}
	if !strings.HasSuffix(strings.ToLower(baseName), ".lean") {
		baseName += ".lean"
	}

	drv := lean.DriverForFilename(baseName)
	cleanLean := drv.StripEmbeddedLayout(req.Source)
	sidecarName := strings.TrimSuffix(baseName, filepath.Ext(baseName)) + ".prfrst.json"
	sidecarBytes, _ := json.MarshalIndent(req.Layout, "", "  ")

	outLean := cleanLean
	if req.Mode == "embedded" {
		outLean = drv.EmbedLayoutComment(cleanLean, req.Layout)
	}

	writeJSON(w, http.StatusOK, map[string]any{
		"filename":    baseName,
		"sidecarName": sidecarName,
		"leanContent": outLean,
		"sidecarJson": string(sidecarBytes),
	})
}

func (s *Server) handleExportZip(w http.ResponseWriter, r *http.Request) {
	var req struct {
		WorkspaceName string               `json:"workspaceName"`
		Mode          string               `json:"mode"` // sidecar | embedded
		Files         []WorkspaceFileEntry `json:"files"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid export-zip payload")
		return
	}
	if len(req.Files) == 0 {
		writeError(w, http.StatusBadRequest, "no files provided for zip export")
		return
	}
	wsName := strings.TrimSpace(req.WorkspaceName)
	if wsName == "" {
		wsName = "proof-forest-workspace"
	}
	zipBytes, err := BuildZipArchive(req.Files, wsName, req.Mode)
	if err != nil {
		writeError(w, http.StatusInternalServerError, err.Error())
		return
	}
	dlName := slugifyWorkspaceID(wsName) + ".zip"
	w.Header().Set("Content-Type", "application/zip")
	w.Header().Set("Content-Disposition", fmt.Sprintf("attachment; filename=%q", dlName))
	w.WriteHeader(http.StatusOK)
	_, _ = w.Write(zipBytes)
}

// ============================================================================
// Server-Backed Cloud Workspace Handlers
// ============================================================================

func (s *Server) elaborateActiveSnapshot(snap *WorkspaceSnapshot) {
	if snap == nil || len(snap.Files) == 0 {
		return
	}
	wsMap := make(map[string]string, len(snap.Files))
	var activeEntry *WorkspaceFileEntry
	for i := range snap.Files {
		f := &snap.Files[i]
		wsMap[f.Path] = f.Source
		if f.Path == snap.ActiveFile {
			activeEntry = f
		}
	}
	if activeEntry == nil {
		activeEntry = &snap.Files[0]
		snap.ActiveFile = activeEntry.Path
	}
	drv := lean.DriverForFilename(activeEntry.Path)
	snap.Forest = drv.Elaborate(activeEntry.Path, activeEntry.Source, activeEntry.Layout, wsMap)
}

func (s *Server) handleListWorkspaces(w http.ResponseWriter, r *http.Request) {
	list, err := s.store.ListWorkspaces()
	if err != nil {
		writeError(w, http.StatusInternalServerError, err.Error())
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"workspaces": list,
		"templates":  s.store.Templates(),
	})
}

func (s *Server) handleCreateWorkspace(w http.ResponseWriter, r *http.Request) {
	var req struct {
		Title      string `json:"title"`
		TemplateID string `json:"templateId"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid JSON payload")
		return
	}
	snap, err := s.store.CreateWorkspace(req.Title, req.TemplateID)
	if err != nil {
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}
	s.elaborateActiveSnapshot(snap)
	writeJSON(w, http.StatusCreated, snap)
}

func (s *Server) handleGetWorkspace(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	snap, err := s.store.LoadWorkspace(wsID)
	if err != nil {
		writeError(w, http.StatusNotFound, err.Error())
		return
	}
	if target := strings.TrimSpace(r.URL.Query().Get("file")); target != "" {
		if containsFilePath(snap.Files, target) {
			snap.ActiveFile = target
		}
	}
	s.elaborateActiveSnapshot(snap)
	writeJSON(w, http.StatusOK, snap)
}

func (s *Server) handleUpdateWorkspace(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	var req struct {
		Title      string `json:"title"`
		ActiveFile string `json:"activeFile"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid JSON payload")
		return
	}
	snap, err := s.store.UpdateWorkspaceMeta(wsID, req.Title, req.ActiveFile)
	if err != nil {
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}
	writeJSON(w, http.StatusOK, snap)
}

func (s *Server) handleDeleteWorkspace(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	if err := s.store.DeleteWorkspace(wsID); err != nil {
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}
	list, _ := s.store.ListWorkspaces()
	writeJSON(w, http.StatusOK, map[string]any{
		"deleted":    wsID,
		"workspaces": list,
	})
}

func (s *Server) handleSaveWorkspaceFile(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	var req struct {
		Path      string              `json:"path"`
		Source    string              `json:"source"`
		Layout    *lean.SidecarLayout `json:"layout,omitempty"`
		Elaborate bool                `json:"elaborate"`
		SetActive bool                `json:"setActive"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid file payload")
		return
	}
	snap, normPath, err := s.store.SaveFile(wsID, req.Path, req.Source, req.Layout, req.SetActive)
	if err != nil {
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}

	var forest *lean.ProofForest
	if req.Elaborate {
		wsMap := make(map[string]string, len(snap.Files))
		for _, f := range snap.Files {
			wsMap[f.Path] = f.Source
		}
		drv := lean.DriverForFilename(normPath)
		forest = drv.Elaborate(normPath, req.Source, req.Layout, wsMap)
	}

	writeJSON(w, http.StatusOK, map[string]any{
		"savedPath": normPath,
		"workspace": snap,
		"forest":    forest,
	})
}

func (s *Server) handleRenameWorkspaceEntry(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	var req struct {
		OldPath string `json:"oldPath"`
		NewPath string `json:"newPath"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid rename payload")
		return
	}
	snap, newPath, err := s.store.RenameEntry(wsID, req.OldPath, req.NewPath)
	if err != nil {
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}
	s.elaborateActiveSnapshot(snap)
	writeJSON(w, http.StatusOK, map[string]any{
		"newPath":   newPath,
		"workspace": snap,
	})
}

func (s *Server) handleDeleteWorkspaceEntry(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	targetPath := strings.TrimSpace(r.URL.Query().Get("path"))
	if targetPath == "" {
		var body struct {
			Path string `json:"path"`
		}
		_ = json.NewDecoder(r.Body).Decode(&body)
		targetPath = strings.TrimSpace(body.Path)
	}
	if targetPath == "" {
		writeError(w, http.StatusBadRequest, "missing path parameter")
		return
	}
	snap, err := s.store.DeleteEntry(wsID, targetPath)
	if err != nil {
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}
	s.elaborateActiveSnapshot(snap)
	writeJSON(w, http.StatusOK, snap)
}

func (s *Server) handleImportWorkspace(w http.ResponseWriter, r *http.Request) {
	ct := strings.ToLower(r.Header.Get("Content-Type"))
	targetWs := strings.TrimSpace(r.URL.Query().Get("targetWs"))
	customTitle := strings.TrimSpace(r.URL.Query().Get("title"))

	if strings.HasPrefix(ct, "application/zip") || strings.HasPrefix(ct, "application/octet-stream") {
		zipBytes, err := io.ReadAll(io.LimitReader(r.Body, maxZipTotalBytes+1024))
		if err != nil {
			writeError(w, http.StatusBadRequest, "failed to read zip stream")
			return
		}
		suggestedTitle, entries, err := ParseZipArchive(zipBytes)
		if err != nil {
			writeError(w, http.StatusBadRequest, err.Error())
			return
		}
		if customTitle == "" {
			customTitle = suggestedTitle
		}
		snap, err := s.store.ImportEntries(customTitle, targetWs, entries)
		if err != nil {
			writeError(w, http.StatusBadRequest, err.Error())
			return
		}
		s.elaborateActiveSnapshot(snap)
		writeJSON(w, http.StatusCreated, snap)
		return
	}

	if strings.HasPrefix(ct, "multipart/form-data") {
		if err := r.ParseMultipartForm(maxZipTotalBytes); err != nil {
			writeError(w, http.StatusBadRequest, "failed to parse multipart upload")
			return
		}
		if v := strings.TrimSpace(r.FormValue("targetWs")); v != "" {
			targetWs = v
		}
		if v := strings.TrimSpace(r.FormValue("title")); v != "" {
			customTitle = v
		}
		file, hdr, err := r.FormFile("archive")
		if err != nil {
			writeError(w, http.StatusBadRequest, "missing 'archive' file field")
			return
		}
		defer file.Close()
		zipBytes, err := io.ReadAll(io.LimitReader(file, maxZipTotalBytes+1024))
		if err != nil {
			writeError(w, http.StatusBadRequest, "failed to read archive")
			return
		}
		suggestedTitle, entries, err := ParseZipArchive(zipBytes)
		if err != nil {
			writeError(w, http.StatusBadRequest, err.Error())
			return
		}
		if customTitle == "" {
			if suggestedTitle != "" {
				customTitle = suggestedTitle
			} else {
				customTitle = strings.TrimSuffix(hdr.Filename, ".zip")
			}
		}
		snap, err := s.store.ImportEntries(customTitle, targetWs, entries)
		if err != nil {
			writeError(w, http.StatusBadRequest, err.Error())
			return
		}
		s.elaborateActiveSnapshot(snap)
		writeJSON(w, http.StatusCreated, snap)
		return
	}

	// Default: JSON batch import (`{ title, targetWorkspaceId, files: [{ path, content }] }`)
	var req struct {
		Title             string          `json:"title"`
		TargetWorkspaceID string          `json:"targetWorkspaceId,omitempty"`
		Files             []RawUploadFile `json:"files"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid JSON import payload")
		return
	}
	if req.TargetWorkspaceID != "" {
		targetWs = req.TargetWorkspaceID
	}
	if req.Title != "" {
		customTitle = req.Title
	}
	suggestedTitle, entries, err := PairRawUploadFiles(req.Files)
	if err != nil {
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}
	if customTitle == "" {
		customTitle = suggestedTitle
	}
	snap, err := s.store.ImportEntries(customTitle, targetWs, entries)
	if err != nil {
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}
	s.elaborateActiveSnapshot(snap)
	writeJSON(w, http.StatusCreated, snap)
}

func (s *Server) handleExportWorkspaceZip(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	mode := r.URL.Query().Get("mode")
	if mode != "embedded" {
		mode = "sidecar"
	}
	snap, err := s.store.LoadWorkspace(wsID)
	if err != nil {
		writeError(w, http.StatusNotFound, err.Error())
		return
	}
	zipBytes, err := BuildZipArchive(snap.Files, snap.ID, mode)
	if err != nil {
		writeError(w, http.StatusInternalServerError, err.Error())
		return
	}
	dlName := snap.ID + ".zip"
	w.Header().Set("Content-Type", "application/zip")
	w.Header().Set("Content-Disposition", fmt.Sprintf("attachment; filename=%q", dlName))
	w.WriteHeader(http.StatusOK)
	_, _ = w.Write(zipBytes)
}

func writeJSON(w http.ResponseWriter, status int, payload any) {
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(payload)
}

func writeError(w http.ResponseWriter, status int, msg string) {
	writeJSON(w, status, map[string]string{"error": msg})
}
