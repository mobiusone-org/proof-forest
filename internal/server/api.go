package server

import (
	"embed"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"net"
	"net/http"
	"net/url"
	"path/filepath"
	"runtime"
	"strings"

	"prfrst/internal/lean"
)

const (
	maxJSONRequestBytes   = 8 << 20                  // 8 MiB
	maxImportRequestBytes = maxZipTotalBytes + 1<<20 // 33 MiB
)

type Server struct {
	examplesFS  embed.FS
	workDir     string
	store       *WorkspaceStore
	allowedHost string
}

// New creates an ephemeral Server backed by a temporary workspace directory (used in tests).
func New(examplesFS embed.FS, workDir string) (*Server, error) {
	var wsRoot string
	if strings.TrimSpace(workDir) != "" {
		wsRoot = filepath.Join(workDir, "workspaces")
	}
	return NewWithWorkspaces(examplesFS, workDir, wsRoot)
}

// NewWithWorkspaces initializes a Server backed by workspacesDir.
// Unlike before, if workspacesDir is explicitly configured and cannot be created or written,
// it returns an error immediately instead of silently falling back to an ephemeral temp directory.
func NewWithWorkspaces(examplesFS embed.FS, workDir, workspacesDir string) (*Server, error) {
	store, err := NewWorkspaceStore(examplesFS, workspacesDir)
	if err != nil {
		return nil, err
	}
	return &Server{
		examplesFS: examplesFS,
		workDir:    workDir,
		store:      store,
	}, nil
}

// SetAllowedHost registers the host component of `-addr` so non-loopback explicit bindings work
// while cross-site / DNS-rebinding requests to arbitrary Host headers are rejected.
func (s *Server) SetAllowedHost(listenAddr string) {
	host, _, err := net.SplitHostPort(strings.TrimSpace(listenAddr))
	if err != nil {
		host = strings.TrimSpace(listenAddr)
	}
	host = strings.Trim(host, "[]")
	if host != "" && host != "0.0.0.0" && host != "::" {
		s.allowedHost = strings.ToLower(host)
	}
}

func (s *Server) RegisterRoutes(mux *http.ServeMux, webFS fs.FS) {
	api := func(pattern string, h http.HandlerFunc) {
		mux.HandleFunc(pattern, s.guardAPI(h))
	}

	api("GET /api/status", s.handleStatus)
	api("POST /api/elaborate", s.handleElaborate)
	api("POST /api/mutate", s.handleMutate)
	api("POST /api/export", s.handleExport)

	api("GET /api/workspaces", s.handleListWorkspaces)
	api("POST /api/workspaces", s.handleCreateWorkspace)
	api("POST /api/workspaces/import", s.handleImportWorkspace)
	api("GET /api/workspaces/{ws}", s.handleGetWorkspace)
	api("PATCH /api/workspaces/{ws}", s.handleUpdateWorkspace)
	api("DELETE /api/workspaces/{ws}", s.handleDeleteWorkspace)
	api("PUT /api/workspaces/{ws}/file", s.handleSaveWorkspaceFile)
	api("POST /api/workspaces/{ws}/rename", s.handleRenameWorkspaceEntry)
	api("DELETE /api/workspaces/{ws}/file", s.handleDeleteWorkspaceEntry)
	api("GET /api/workspaces/{ws}/export-zip", s.handleExportWorkspaceZip)

	mux.Handle("/", http.FileServer(http.FS(webFS)))
}

// guardAPI enforces same-origin / loopback boundaries, Content-Type checks, and body size caps
// across every `/api/` route in a single place.
func (s *Server) guardAPI(next http.HandlerFunc) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		if !s.isAllowedRequestHost(r.Host) {
			writeError(w, http.StatusForbidden, "forbidden Host header")
			return
		}

		if origin := strings.TrimSpace(r.Header.Get("Origin")); origin != "" {
			u, err := url.Parse(origin)
			if err != nil || !strings.EqualFold(u.Host, r.Host) {
				writeError(w, http.StatusForbidden, "cross-origin API request rejected")
				return
			}
		}

		isImport := r.URL.Path == "/api/workspaces/import"
		maxBytes := int64(maxJSONRequestBytes)
		if isImport {
			maxBytes = int64(maxImportRequestBytes)
		}
		if r.Body != nil {
			r.Body = http.MaxBytesReader(w, r.Body, maxBytes)
		}

		switch r.Method {
		case http.MethodPost, http.MethodPut, http.MethodPatch:
			ct := strings.ToLower(strings.TrimSpace(r.Header.Get("Content-Type")))
			if isImport {
				if !strings.HasPrefix(ct, "application/json") &&
					!strings.HasPrefix(ct, "application/zip") &&
					!strings.HasPrefix(ct, "application/octet-stream") &&
					!strings.HasPrefix(ct, "multipart/form-data") {
					writeError(w, http.StatusUnsupportedMediaType, "unsupported Content-Type for workspace import")
					return
				}
			} else if !strings.HasPrefix(ct, "application/json") {
				writeError(w, http.StatusUnsupportedMediaType, "Content-Type must be application/json")
				return
			}
		case http.MethodDelete:
			if r.ContentLength > 0 {
				ct := strings.ToLower(strings.TrimSpace(r.Header.Get("Content-Type")))
				if !strings.HasPrefix(ct, "application/json") {
					writeError(w, http.StatusUnsupportedMediaType, "Content-Type must be application/json")
					return
				}
			}
		}

		next(w, r)
	}
}

func (s *Server) isAllowedRequestHost(rawHost string) bool {
	h := strings.TrimSpace(rawHost)
	if h == "" {
		return false
	}
	if splitH, _, err := net.SplitHostPort(h); err == nil {
		h = splitH
	}
	h = strings.ToLower(strings.Trim(h, "[]"))
	switch h {
	case "127.0.0.1", "localhost", "::1":
		return true
	}
	if s.allowedHost != "" && h == s.allowedHost {
		return true
	}
	return false
}

func (s *Server) handleStatus(w http.ResponseWriter, r *http.Request) {
	st := lean.DetectLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
	writeJSON(w, http.StatusOK, st)
}

func (s *Server) readDiskSources(workspaceID string) map[string]string {
	wsID := strings.TrimSpace(workspaceID)
	if wsID == "" || s.store == nil {
		return nil
	}
	m, err := s.store.ReadSourceMap(wsID)
	if err != nil {
		return nil
	}
	return m
}

func (s *Server) handleElaborate(w http.ResponseWriter, r *http.Request) {
	var req struct {
		WorkspaceID string `json:"workspaceId,omitempty"`
		Filename    string `json:"filename"`
		Source      string `json:"source"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid JSON payload")
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = "Scratchpad.lean"
	}
	wsFiles := s.readDiskSources(req.WorkspaceID)
	drv := lean.DriverForFilename(req.Filename)
	forest := drv.Elaborate(req.Filename, req.Source, wsFiles)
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
	wsFiles := s.readDiskSources(req.WorkspaceID)

	drv := lean.DriverForFilename(req.Filename)
	res, err := drv.Mutate(req, wsFiles)
	if err != nil {
		if errors.Is(err, lean.ErrStaleSourceHash) {
			writeError(w, http.StatusConflict, err.Error())
			return
		}
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}

	if strings.TrimSpace(req.WorkspaceID) != "" && s.store != nil && res.Forest != nil {
		if _, _, saveErr := s.store.SaveSourceOnly(req.WorkspaceID, req.Filename, res.Forest.Source, true); saveErr != nil {
			writeError(w, http.StatusInternalServerError, "failed to save mutated file: "+saveErr.Error())
			return
		}
	}

	writeJSON(w, http.StatusOK, res)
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
	if !lean.HasSupportedExtension(baseName) {
		baseName += ".lean"
	}

	drv := lean.DriverForFilename(baseName)
	cleanSrc := drv.StripEmbeddedLayout(req.Source)
	sidecarName := strings.TrimSuffix(baseName, filepath.Ext(baseName)) + ".prfrst.json"
	sidecarBytes, _ := json.MarshalIndent(req.Layout, "", "  ")

	outSrc := cleanSrc
	if req.Mode == "embedded" {
		outSrc = drv.EmbedLayoutComment(cleanSrc, req.Layout)
	}

	writeJSON(w, http.StatusOK, map[string]any{
		"filename":    baseName,
		"sidecarName": sidecarName,
		"leanContent": outSrc,
		"sidecarJson": string(sidecarBytes),
	})
}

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
	snap.Forest = drv.Elaborate(activeEntry.Path, activeEntry.Source, wsMap)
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
	list, err := s.store.ListWorkspaces()
	if err != nil {
		writeError(w, http.StatusInternalServerError, err.Error())
		return
	}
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
		writeError(w, http.StatusInternalServerError, err.Error())
		return
	}

	var forest *lean.ProofForest
	if req.Elaborate {
		wsMap := make(map[string]string, len(snap.Files))
		for _, f := range snap.Files {
			wsMap[f.Path] = f.Source
		}
		drv := lean.DriverForFilename(normPath)
		forest = drv.Elaborate(normPath, req.Source, wsMap)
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
	if targetPath == "" && r.ContentLength > 0 {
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
