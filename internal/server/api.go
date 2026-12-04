package server

import (
	"crypto/sha256"
	"embed"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"net"
	"net/http"
	"net/url"
	"path"
	"path/filepath"
	"strings"
	"sync"
	"time"

	"proof-forest/internal/lean"
)

const (
	maxJSONRequestBytes   = 8 << 20                  // 8 MiB
	maxImportRequestBytes = maxZipTotalBytes + 1<<20 // 33 MiB
	defaultWebCSP         = "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self' data: blob:; font-src 'self'; connect-src 'self'; object-src 'none'; base-uri 'none'; frame-ancestors 'none'; form-action 'self'"
)

type Server struct {
	store        *WorkspaceStore
	allowedHosts []string
}

// NewWithWorkspaces initializes a Server backed by workspacesDir.
// If workspacesDir is explicitly configured and cannot be created or written,
// it returns an error immediately instead of silently falling back to an ephemeral temp directory.
func NewWithWorkspaces(examplesFS embed.FS, workspacesDir string) (*Server, error) {
	store, err := NewWorkspaceStore(examplesFS, workspacesDir)
	if err != nil {
		return nil, err
	}
	return &Server{
		store: store,
	}, nil
}

// SetAllowedHost registers the host component of `-addr` so non-loopback explicit bindings work
// while cross-site / DNS-rebinding requests to arbitrary Host headers are rejected.
func (s *Server) SetAllowedHost(listenAddr string) {
	s.AddAllowedHosts(listenAddr)
}

// AddAllowedHosts registers comma-separated exact hosts/IPs (e.g. "192.168.1.10,macbook.local")
// or leading-dot domain suffixes (e.g. ".local,.ts.net") permitted in incoming Host headers.
func (s *Server) AddAllowedHosts(rawCSV string) {
	for _, item := range strings.Split(rawCSV, ",") {
		entry := normalizeAllowedHostEntry(item)
		if entry == "" {
			continue
		}
		dup := false
		for _, existing := range s.allowedHosts {
			if existing == entry {
				dup = true
				break
			}
		}
		if !dup {
			s.allowedHosts = append(s.allowedHosts, entry)
		}
	}
}

func normalizeAllowedHostEntry(raw string) string {
	h := strings.TrimSpace(raw)
	if h == "" {
		return ""
	}
	if strings.Contains(h, "://") {
		if u, err := url.Parse(h); err == nil && u.Host != "" {
			h = u.Host
		}
	}
	h = strings.TrimRight(h, "/")

	if strings.HasPrefix(h, ".") {
		if idx := strings.IndexByte(h, ':'); idx > 0 {
			h = h[:idx]
		}
		h = strings.ToLower(strings.TrimSpace(h))
		if len(h) <= 1 || strings.HasSuffix(h, ".") {
			return ""
		}
		return h
	}

	h, _ = splitNormalizedHostPort(h)
	if h == "" || h == "0.0.0.0" || h == "::" || h == "*" {
		return ""
	}
	return h
}

func splitNormalizedHostPort(raw string) (host, port string) {
	h := strings.TrimSpace(raw)
	if h == "" {
		return "", ""
	}
	if splitH, splitP, err := net.SplitHostPort(h); err == nil {
		h = splitH
		port = splitP
	}
	return strings.ToLower(strings.Trim(h, "[]")), port
}

func isLoopbackHost(h string) bool {
	switch strings.ToLower(strings.Trim(h, "[]")) {
	case "127.0.0.1", "localhost", "::1":
		return true
	default:
		return false
	}
}

// ValidateServerModeConfig enforces that `--lean-mode=full` is restricted to single-user loopback
// bindings and never combined with non-loopback `allowedHosts` or non-loopback local `-addr`.
func ValidateServerModeConfig(rawMode, listenAddr, allowedHostsCSV, remoteWorkerURL string) (string, error) {
	mode, err := lean.NormalizeLeanMode(rawMode)
	if err != nil {
		return "", err
	}
	if mode != lean.LeanModeFull {
		return mode, nil
	}

	for _, item := range strings.Split(allowedHostsCSV, ",") {
		if strings.TrimSpace(item) == "" {
			continue
		}
		entry := normalizeAllowedHostEntry(item)
		if entry == "" || strings.HasPrefix(entry, ".") || !isLoopbackHost(entry) {
			return "", fmt.Errorf("full Lean mode is single-user only and cannot be combined with non-loopback allowed host %q", strings.TrimSpace(item))
		}
	}

	if strings.TrimSpace(remoteWorkerURL) == "" {
		bindHost, _ := splitNormalizedHostPort(listenAddr)
		if !isLoopbackHost(bindHost) {
			return "", fmt.Errorf("full Lean mode on local host requires a loopback -addr (got %q); use proof-only mode for shared bindings", listenAddr)
		}
	}

	return mode, nil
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
	api("PUT /api/workspaces/{ws}/files", s.handleSaveWorkspaceFiles)
	api("POST /api/workspaces/{ws}/rename", s.handleRenameWorkspaceEntry)
	api("DELETE /api/workspaces/{ws}/file", s.handleDeleteWorkspaceEntry)
	api("GET /api/workspaces/{ws}/export-zip", s.handleExportWorkspaceZip)

	staticETags := computeStaticAssetETags(webFS)
	fileSrv := http.FileServer(http.FS(webFS))
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("X-Content-Type-Options", "nosniff")
		w.Header().Set("X-Frame-Options", "DENY")
		w.Header().Set("Referrer-Policy", "strict-origin-when-cross-origin")
		w.Header().Set("Content-Security-Policy", defaultWebCSP)
		w.Header().Set("Cache-Control", "no-cache")
		if (r.Method == http.MethodGet || r.Method == http.MethodHead) && !strings.HasSuffix(r.URL.Path, "/index.html") {
			lookupPath := strings.TrimPrefix(path.Clean("/"+r.URL.Path), "/")
			if lookupPath == "" {
				lookupPath = "index.html"
			}
			if etag, ok := staticETags[lookupPath]; ok {
				w.Header().Set("ETag", etag)
			}
		}
		fileSrv.ServeHTTP(w, r)
	})
}

func computeStaticAssetETags(webFS fs.FS) map[string]string {
	etags := make(map[string]string)
	if webFS == nil {
		return etags
	}
	_ = fs.WalkDir(webFS, ".", func(p string, d fs.DirEntry, err error) error {
		if err != nil || d == nil || d.IsDir() {
			return nil
		}
		data, rerr := fs.ReadFile(webFS, p)
		if rerr != nil {
			return nil
		}
		sum := sha256.Sum256(data)
		etags[p] = `"` + hex.EncodeToString(sum[:16]) + `"`
		return nil
	})
	return etags
}

// guardAPI enforces same-origin / loopback boundaries, Content-Type checks, and body size caps
// across every `/api/` route in a single place.
func (s *Server) guardAPI(next http.HandlerFunc) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("X-Content-Type-Options", "nosniff")
		w.Header().Set("Vary", "Sec-Fetch-Site, Origin")

		if isRemoteWorkerPeerAddr(r.RemoteAddr) {
			writeError(w, http.StatusForbidden, "API access from worker sandbox network is forbidden")
			return
		}

		if !s.isAllowedRequestHost(r.Host) {
			writeError(w, http.StatusForbidden, "forbidden Host header")
			return
		}

		if strings.EqualFold(strings.TrimSpace(r.Header.Get("Sec-Fetch-Site")), "cross-site") {
			writeError(w, http.StatusForbidden, "cross-site API request rejected")
			return
		}

		if origin := strings.TrimSpace(r.Header.Get("Origin")); origin != "" {
			u, err := url.Parse(origin)
			if err != nil || !sameOriginHost(u, r.Host) {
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

var (
	workerPeerCacheMu   sync.Mutex
	workerPeerCacheHost string
	workerPeerCacheIPs  []net.IP
	workerPeerCacheExp  time.Time
)

func resolveWorkerPeerIPs(host string) []net.IP {
	if ip := net.ParseIP(host); ip != nil {
		return []net.IP{ip}
	}
	now := time.Now()
	workerPeerCacheMu.Lock()
	if host == workerPeerCacheHost && now.Before(workerPeerCacheExp) {
		ips := workerPeerCacheIPs
		workerPeerCacheMu.Unlock()
		return ips
	}
	workerPeerCacheMu.Unlock()

	ips, err := net.LookupIP(host)
	if err != nil {
		return nil
	}
	workerPeerCacheMu.Lock()
	workerPeerCacheHost = host
	workerPeerCacheIPs = ips
	workerPeerCacheExp = now.Add(15 * time.Second)
	workerPeerCacheMu.Unlock()
	return ips
}

func isRemoteWorkerPeerAddr(remoteAddr string) bool {
	if strings.TrimSpace(remoteAddr) == "" {
		return false
	}
	peerHost, _ := splitNormalizedHostPort(remoteAddr)
	if peerHost == "" || isLoopbackHost(peerHost) {
		return false
	}
	peerIP := net.ParseIP(peerHost)
	if peerIP == nil {
		return false
	}
	workerURL := lean.GetRemoteWorkerURL()
	if workerURL == "" {
		return false
	}
	u, err := url.Parse(workerURL)
	if err != nil || u.Hostname() == "" || isLoopbackHost(u.Hostname()) {
		return false
	}
	for _, cand := range resolveWorkerPeerIPs(u.Hostname()) {
		if peerIP.Equal(cand) {
			return true
		}
	}
	return false
}

func sameOriginHost(u *url.URL, rawReqHost string) bool {
	if u == nil || u.Host == "" || (u.Scheme != "http" && u.Scheme != "https") {
		return false
	}
	defaultPort := "80"
	if strings.EqualFold(u.Scheme, "https") {
		defaultPort = "443"
	}
	oHost := strings.ToLower(strings.Trim(u.Hostname(), "[]"))
	oPort := u.Port()
	if oPort == "" {
		oPort = defaultPort
	}

	rHost, rPort := splitNormalizedHostPort(rawReqHost)
	if rPort == "" {
		rPort = defaultPort
	}
	return oHost != "" && oHost == rHost && oPort == rPort
}

func (s *Server) isAllowedRequestHost(rawHost string) bool {
	h, _ := splitNormalizedHostPort(rawHost)
	if h == "" {
		return false
	}
	switch h {
	case "127.0.0.1", "localhost", "::1":
		return true
	}
	for _, allowed := range s.allowedHosts {
		if strings.HasPrefix(allowed, ".") {
			if len(h) > len(allowed) && strings.HasSuffix(h, allowed) {
				return true
			}
		} else if h == allowed {
			return true
		}
	}
	return false
}

func (s *Server) handleStatus(w http.ResponseWriter, r *http.Request) {
	st := lean.DetectLeanToolchain("")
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

func decodeJSONBody(w http.ResponseWriter, r *http.Request, dst any, invalidMsg string) bool {
	if err := json.NewDecoder(r.Body).Decode(dst); err != nil {
		var maxErr *http.MaxBytesError
		if errors.As(err, &maxErr) {
			writeError(w, http.StatusRequestEntityTooLarge, "request body exceeds size limit")
			return false
		}
		writeError(w, http.StatusBadRequest, invalidMsg)
		return false
	}
	return true
}

func writeStoreError(w http.ResponseWriter, err error) {
	if errors.Is(err, ErrWorkspaceNotFound) {
		writeError(w, http.StatusNotFound, err.Error())
		return
	}
	writeError(w, http.StatusBadRequest, err.Error())
}

func (s *Server) handleElaborate(w http.ResponseWriter, r *http.Request) {
	var req struct {
		WorkspaceID string `json:"workspaceId,omitempty"`
		Filename    string `json:"filename"`
		Source      string `json:"source"`
	}
	if !decodeJSONBody(w, r, &req, "invalid JSON payload") {
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = lean.DefaultLeanFilename
	}
	wsFiles := s.readDiskSources(req.WorkspaceID)
	drv := lean.DriverForFilename(req.Filename)
	forest := drv.Elaborate(req.Filename, req.Source, wsFiles)
	writeJSON(w, http.StatusOK, forest)
}

func (s *Server) handleMutate(w http.ResponseWriter, r *http.Request) {
	var req lean.MutateRequest
	if !decodeJSONBody(w, r, &req, "invalid JSON mutation payload") {
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = lean.DefaultLeanFilename
	}
	if strings.TrimSpace(req.WorkspaceID) != "" {
		normPath, nErr := lean.NormalizeSourceWorkspacePath(req.Filename)
		if nErr != nil {
			writeError(w, http.StatusBadRequest, nErr.Error())
			return
		}
		req.Filename = normPath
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
			writeStoreError(w, saveErr)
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
	if !decodeJSONBody(w, r, &req, "invalid export payload") {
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
	sidecarName := SidecarRelPathForSource(baseName)
	layoutToMarshal := req.Layout
	if layoutToMarshal == nil {
		layoutToMarshal = &lean.SidecarLayout{Version: 1}
	}
	sidecarBytes, _ := json.MarshalIndent(layoutToMarshal, "", "  ")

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
	wsMap := SourceMapFromEntries(snap.Files)
	var activeEntry *WorkspaceFileEntry
	for i := range snap.Files {
		f := &snap.Files[i]
		if f.Path == snap.ActiveFile {
			activeEntry = f
			break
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
	if !decodeJSONBody(w, r, &req, "invalid JSON payload") {
		return
	}
	snap, err := s.store.CreateWorkspace(req.Title, req.TemplateID)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	s.elaborateActiveSnapshot(snap)
	writeJSON(w, http.StatusCreated, snap)
}

func (s *Server) handleGetWorkspace(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	snap, err := s.store.LoadWorkspace(wsID)
	if err != nil {
		writeStoreError(w, err)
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
	if !decodeJSONBody(w, r, &req, "invalid JSON payload") {
		return
	}
	snap, err := s.store.UpdateWorkspaceMeta(wsID, req.Title, req.ActiveFile)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	writeJSON(w, http.StatusOK, snap)
}

func (s *Server) handleDeleteWorkspace(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	if err := s.store.DeleteWorkspace(wsID); err != nil {
		writeStoreError(w, err)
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
	if !decodeJSONBody(w, r, &req, "invalid file payload") {
		return
	}
	snap, normPath, err := s.store.SaveFile(wsID, req.Path, req.Source, req.Layout, req.SetActive)
	if err != nil {
		writeStoreError(w, err)
		return
	}

	var forest *lean.ProofForest
	if req.Elaborate {
		wsMap := SourceMapFromEntries(snap.Files)
		drv := lean.DriverForFilename(normPath)
		forest = drv.Elaborate(normPath, req.Source, wsMap)
	}

	writeJSON(w, http.StatusOK, map[string]any{
		"savedPath": normPath,
		"workspace": snap,
		"forest":    forest,
	})
}

func (s *Server) handleSaveWorkspaceFiles(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	var req struct {
		Files      []BatchFileUpdate `json:"files"`
		ActiveFile string            `json:"activeFile,omitempty"`
		Elaborate  bool              `json:"elaborate"`
		SetActive  bool              `json:"setActive"`
	}
	if !decodeJSONBody(w, r, &req, "invalid batch files payload") {
		return
	}
	snap, savedPaths, err := s.store.SaveFiles(wsID, req.Files, req.ActiveFile, req.SetActive)
	if err != nil {
		writeStoreError(w, err)
		return
	}

	var forest *lean.ProofForest
	if req.Elaborate && len(snap.Files) > 0 {
		targetPath := snap.ActiveFile
		if strings.TrimSpace(req.ActiveFile) != "" {
			if normTarget, nErr := lean.NormalizeSourceWorkspacePath(req.ActiveFile); nErr == nil && containsFilePath(snap.Files, normTarget) {
				targetPath = normTarget
			}
		}
		var targetSource string
		for i := range snap.Files {
			if snap.Files[i].Path == targetPath {
				targetSource = snap.Files[i].Source
				break
			}
		}
		wsMap := SourceMapFromEntries(snap.Files)
		drv := lean.DriverForFilename(targetPath)
		forest = drv.Elaborate(targetPath, targetSource, wsMap)
	}

	writeJSON(w, http.StatusOK, map[string]any{
		"savedPaths": savedPaths,
		"workspace":  snap,
		"forest":     forest,
	})
}

func (s *Server) handleRenameWorkspaceEntry(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	var req struct {
		OldPath string `json:"oldPath"`
		NewPath string `json:"newPath"`
	}
	if !decodeJSONBody(w, r, &req, "invalid rename payload") {
		return
	}
	snap, newPath, err := s.store.RenameEntry(wsID, req.OldPath, req.NewPath)
	if err != nil {
		writeStoreError(w, err)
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
		if !decodeJSONBody(w, r, &body, "invalid delete payload") {
			return
		}
		targetPath = strings.TrimSpace(body.Path)
	}
	if targetPath == "" {
		writeError(w, http.StatusBadRequest, "missing path parameter")
		return
	}
	snap, err := s.store.DeleteEntry(wsID, targetPath)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	s.elaborateActiveSnapshot(snap)
	writeJSON(w, http.StatusOK, snap)
}

func readBoundedStream(w http.ResponseWriter, reader io.Reader, badMsg string) ([]byte, bool) {
	data, err := io.ReadAll(io.LimitReader(reader, maxZipTotalBytes+1024))
	if err != nil {
		var maxErr *http.MaxBytesError
		if errors.As(err, &maxErr) {
			writeError(w, http.StatusRequestEntityTooLarge, "upload archive exceeds size limit")
			return nil, false
		}
		writeError(w, http.StatusBadRequest, badMsg)
		return nil, false
	}
	return data, true
}

func (s *Server) finalizeWorkspaceImport(w http.ResponseWriter, customTitle, targetWs string, entries []WorkspaceFileEntry) {
	snap, err := s.store.ImportEntries(customTitle, targetWs, entries)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	s.elaborateActiveSnapshot(snap)
	writeJSON(w, http.StatusCreated, snap)
}

func (s *Server) handleImportWorkspace(w http.ResponseWriter, r *http.Request) {
	ct := strings.ToLower(r.Header.Get("Content-Type"))
	targetWs := strings.TrimSpace(r.URL.Query().Get("targetWs"))
	customTitle := strings.TrimSpace(r.URL.Query().Get("title"))

	if strings.HasPrefix(ct, "application/zip") || strings.HasPrefix(ct, "application/octet-stream") {
		zipBytes, ok := readBoundedStream(w, r.Body, "failed to read zip stream")
		if !ok {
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
		s.finalizeWorkspaceImport(w, customTitle, targetWs, entries)
		return
	}

	if strings.HasPrefix(ct, "multipart/form-data") {
		if err := r.ParseMultipartForm(maxZipTotalBytes); err != nil {
			var maxErr *http.MaxBytesError
			if errors.As(err, &maxErr) {
				writeError(w, http.StatusRequestEntityTooLarge, "multipart upload exceeds size limit")
				return
			}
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
		zipBytes, ok := readBoundedStream(w, file, "failed to read archive")
		if !ok {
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
		s.finalizeWorkspaceImport(w, customTitle, targetWs, entries)
		return
	}

	var req struct {
		Title             string          `json:"title"`
		TargetWorkspaceID string          `json:"targetWorkspaceId,omitempty"`
		Files             []RawUploadFile `json:"files"`
	}
	if !decodeJSONBody(w, r, &req, "invalid JSON import payload") {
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
	s.finalizeWorkspaceImport(w, customTitle, targetWs, entries)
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
