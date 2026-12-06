package server

import (
	"context"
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
	"strconv"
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

// ServerOption customizes internal Server dependencies (`Store`, `StoreConfig`, `Authenticator`, `ActorResolver`, `WorkerDispatcher`, or `QueueConfig`).
type ServerOption func(*serverBuildOptions)

type serverBuildOptions struct {
	store      Store
	storeCfg   *StoreConfig
	auth       Authenticator
	actors     ActorResolver
	dispatcher lean.WorkerDispatcher
	queueCfg   *QueueConfig
}

// WithStore overrides the backing workspace `Store` implementation.
func WithStore(store Store) ServerOption {
	return func(o *serverBuildOptions) { o.store = store }
}

// WithStoreConfig customizes the default `WorkspaceStore` constructed when `WithStore` is not provided.
func WithStoreConfig(cfg StoreConfig) ServerOption {
	return func(o *serverBuildOptions) { o.storeCfg = &cfg }
}

// WithAuthenticator sets the `Authenticator` implementation (and default `ActorResolver`).
func WithAuthenticator(auth Authenticator) ServerOption {
	return func(o *serverBuildOptions) { o.auth = auth }
}

// WithActorResolver overrides request actor resolution independently of `Authenticator` (used by queue tests).
func WithActorResolver(actors ActorResolver) ServerOption {
	return func(o *serverBuildOptions) { o.actors = actors }
}

// WithWorkerDispatcher overrides the `lean.WorkerDispatcher` directly.
func WithWorkerDispatcher(dispatcher lean.WorkerDispatcher) ServerOption {
	return func(o *serverBuildOptions) { o.dispatcher = dispatcher }
}

// WithQueueConfig customizes the API server's centralized `FairQueueDispatcher`.
func WithQueueConfig(cfg QueueConfig) ServerOption {
	return func(o *serverBuildOptions) { o.queueCfg = &cfg }
}

// RouteAuthPolicy declares the coarse authorization class enforced on an `/api/*` route.
type RouteAuthPolicy string

const (
	PolicyPublicStatus   RouteAuthPolicy = "public_status"
	PolicyExecute        RouteAuthPolicy = "execute"
	PolicyPersist        RouteAuthPolicy = "persist"
	PolicyWorkspaceRead  RouteAuthPolicy = "workspace_read"
	PolicyWorkspaceFork  RouteAuthPolicy = "workspace_fork"
	PolicyWorkspaceOwner RouteAuthPolicy = "workspace_owner"
)

// APIRouteSpec describes a registered `/api/*` route and its mandatory authorization policy.
type APIRouteSpec struct {
	Pattern string
	Policy  RouteAuthPolicy
}

type Server struct {
	store            Store
	auth             Authenticator
	actors           ActorResolver
	dispatcher       lean.WorkerDispatcher
	leanDriver       lean.ProverDriver
	allowedHosts     []string
	registeredRoutes []APIRouteSpec
}

// NewWithWorkspaces initializes a Server backed by workspacesDir (unless overridden via `WithStore`).
// If workspacesDir is explicitly configured and cannot be created or written,
// it returns an error immediately instead of silently falling back to an ephemeral temp directory.
func NewWithWorkspaces(examplesFS embed.FS, workspacesDir string, opts ...ServerOption) (*Server, error) {
	var cfg serverBuildOptions
	for _, opt := range opts {
		if opt != nil {
			opt(&cfg)
		}
	}

	auth := cfg.auth
	if auth == nil {
		defaultAuth, aErr := NewAuthenticator(AuthConfig{Mode: AuthModeNone})
		if aErr != nil {
			return nil, aErr
		}
		auth = defaultAuth
	}

	store := cfg.store
	if store == nil {
		sCfg := StoreConfigFromEnv(auth.Mode())
		if cfg.storeCfg != nil {
			sCfg = *cfg.storeCfg
		}
		wsStore, err := NewWorkspaceStoreWithOptions(examplesFS, workspacesDir, sCfg)
		if err != nil {
			return nil, err
		}
		store = wsStore
	}

	actors := cfg.actors
	if actors == nil {
		actors = auth
	}

	dispatcher := cfg.dispatcher
	if dispatcher == nil {
		qCfg := QueueConfig{}
		if cfg.queueCfg != nil {
			qCfg = *cfg.queueCfg
		}
		dispatcher = NewFairQueueDispatcher(qCfg, lean.DefaultWorkerDispatcher())
	} else if cfg.queueCfg != nil {
		dispatcher = NewFairQueueDispatcher(*cfg.queueCfg, dispatcher)
	}

	return &Server{
		store:      store,
		auth:       auth,
		actors:     actors,
		dispatcher: dispatcher,
		leanDriver: &lean.LeanDriver{Dispatcher: dispatcher},
	}, nil
}

// RegisteredAPIRoutes returns a copy of all `/api/*` routes registered on this `Server`.
func (s *Server) RegisteredAPIRoutes() []APIRouteSpec {
	out := make([]APIRouteSpec, len(s.registeredRoutes))
	copy(out, s.registeredRoutes)
	return out
}

func (s *Server) driverForFilename(filename string) lean.ProverDriver {
	drv := lean.DriverForFilename(filename)
	if _, isLean := drv.(*lean.LeanDriver); isLean && s.leanDriver != nil {
		return s.leanDriver
	}
	return drv
}

func (s *Server) dispatchContext(r *http.Request, workspaceID string) lean.DispatchContext {
	actorKey := "ip:loopback"
	if s.actors != nil {
		if a := strings.TrimSpace(s.actors.ResolveActor(r).Key); a != "" {
			actorKey = a
		}
	}
	return lean.DispatchContext{
		ActorKey:    actorKey,
		WorkspaceID: strings.TrimSpace(workspaceID),
	}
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
	trimmed := strings.ToLower(strings.Trim(h, "[]"))
	if trimmed == "localhost" {
		return true
	}
	if ip := net.ParseIP(trimmed); ip != nil {
		return ip.IsLoopback()
	}
	return false
}

func inspectNonLoopbackExposure(listenAddr, allowedHostsCSV, remoteWorkerURL string) (nonLoopbackAllowedHost string, nonLoopbackBindAddr bool) {
	for _, item := range strings.Split(allowedHostsCSV, ",") {
		if strings.TrimSpace(item) == "" {
			continue
		}
		entry := normalizeAllowedHostEntry(item)
		if entry == "" || strings.HasPrefix(entry, ".") || !isLoopbackHost(entry) {
			return strings.TrimSpace(item), false
		}
	}
	if strings.TrimSpace(remoteWorkerURL) == "" {
		bindHost, _ := splitNormalizedHostPort(listenAddr)
		if !isLoopbackHost(bindHost) {
			return "", true
		}
	}
	return "", false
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

	badHost, badBind := inspectNonLoopbackExposure(listenAddr, allowedHostsCSV, remoteWorkerURL)
	if badHost != "" {
		return "", fmt.Errorf("full Lean mode is single-user only and cannot be combined with non-loopback allowed host %q", badHost)
	}
	if badBind {
		return "", fmt.Errorf("full Lean mode on local host requires a loopback -addr (got %q); use proof-only mode for shared bindings", listenAddr)
	}

	return mode, nil
}

func (s *Server) RegisterRoutes(mux *http.ServeMux, webFS fs.FS) {
	s.registeredRoutes = nil
	api := func(pattern string, policy RouteAuthPolicy, h http.HandlerFunc) {
		s.registeredRoutes = append(s.registeredRoutes, APIRouteSpec{
			Pattern: pattern,
			Policy:  policy,
		})
		mux.HandleFunc(pattern, s.guardAPI(policy, h))
	}

	api("GET /api/status", PolicyPublicStatus, s.handleStatus)
	api("POST /api/elaborate", PolicyExecute, s.handleElaborate)
	api("POST /api/mutate", PolicyExecute, s.handleMutate)
	api("POST /api/export", PolicyExecute, s.handleExport)

	api("GET /api/workspaces", PolicyExecute, s.handleListWorkspaces)
	api("POST /api/workspaces", PolicyPersist, s.handleCreateWorkspace)
	api("POST /api/workspaces/import", PolicyPersist, s.handleImportWorkspace)
	api("GET /api/workspaces/{ws}", PolicyWorkspaceRead, s.handleGetWorkspace)
	api("POST /api/workspaces/{ws}/fork", PolicyWorkspaceFork, s.handleForkWorkspace)
	api("PATCH /api/workspaces/{ws}", PolicyWorkspaceOwner, s.handleUpdateWorkspace)
	api("DELETE /api/workspaces/{ws}", PolicyWorkspaceOwner, s.handleDeleteWorkspace)
	api("PUT /api/workspaces/{ws}/file", PolicyWorkspaceOwner, s.handleSaveWorkspaceFile)
	api("PUT /api/workspaces/{ws}/files", PolicyWorkspaceOwner, s.handleSaveWorkspaceFiles)
	api("POST /api/workspaces/{ws}/rename", PolicyWorkspaceOwner, s.handleRenameWorkspaceEntry)
	api("DELETE /api/workspaces/{ws}/file", PolicyWorkspaceOwner, s.handleDeleteWorkspaceEntry)
	api("GET /api/workspaces/{ws}/export-zip", PolicyWorkspaceRead, s.handleExportWorkspaceZip)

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

type principalContextKey struct{}

func principalFromContext(ctx context.Context) Principal {
	if p, ok := ctx.Value(principalContextKey{}).(Principal); ok {
		return p
	}
	return localOwnerPrincipal()
}

func (s *Server) writePersistenceDenied(w http.ResponseWriter, p Principal) {
	if !p.Authenticated && s.auth != nil && s.auth.Mode() != AuthModePublic {
		writeError(w, http.StatusUnauthorized, ErrAuthRequired.Error())
		return
	}
	writeError(w, http.StatusForbidden, "workspace persistence is disabled for this session")
}

// authorizeWorkspaceAccess enforces Read (`needWrite == false`) or Owner (`needWrite == true`)
// permissions on `wsID` before touching disk, returning `404` whenever the workspace does not exist
// or is another user's `private` workspace so private workspace IDs are never leaked.
func (s *Server) authorizeWorkspaceAccess(w http.ResponseWriter, p Principal, wsID string, needWrite bool) (WorkspaceMeta, bool) {
	cleanID := strings.TrimSpace(wsID)
	if s.store == nil {
		writeError(w, http.StatusNotFound, ErrWorkspaceNotFound.Error())
		return WorkspaceMeta{}, false
	}
	meta, exists := s.store.GetWorkspaceMeta(cleanID)
	if !exists || !CanReadWorkspace(meta, p) {
		writeError(w, http.StatusNotFound, ErrWorkspaceNotFound.Error())
		return WorkspaceMeta{}, false
	}
	if needWrite && !CanWriteWorkspace(meta, p) {
		writeError(w, http.StatusForbidden, ErrWorkspaceReadOnly.Error())
		return WorkspaceMeta{}, false
	}
	return meta, true
}

// guardAPI enforces same-origin / loopback boundaries, Content-Type checks, body size caps,
// authentication resolution, and coarse route authorization across every `/api/` route.
func (s *Server) guardAPI(policy RouteAuthPolicy, next http.HandlerFunc) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("X-Content-Type-Options", "nosniff")
		w.Header().Set("Cache-Control", "no-store")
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

		p := localOwnerPrincipal()
		if s.auth != nil {
			resolved, aErr := s.auth.ResolvePrincipal(r)
			if aErr != nil {
				writeError(w, http.StatusForbidden, aErr.Error())
				return
			}
			p = resolved
		}

		switch policy {
		case PolicyPublicStatus:
			// Allowed for all peers passing proxy/TLS checks above.
		case PolicyExecute:
			if !p.CanExecute {
				writeError(w, http.StatusUnauthorized, ErrAuthRequired.Error())
				return
			}
		case PolicyPersist:
			if !p.CanPersist {
				s.writePersistenceDenied(w, p)
				return
			}
		case PolicyWorkspaceRead:
			if !p.CanExecute {
				writeError(w, http.StatusUnauthorized, ErrAuthRequired.Error())
				return
			}
			if _, ok := s.authorizeWorkspaceAccess(w, p, r.PathValue("ws"), false); !ok {
				return
			}
		case PolicyWorkspaceFork:
			if !p.CanPersist {
				s.writePersistenceDenied(w, p)
				return
			}
			if _, ok := s.authorizeWorkspaceAccess(w, p, r.PathValue("ws"), false); !ok {
				return
			}
		case PolicyWorkspaceOwner:
			if !p.CanExecute {
				writeError(w, http.StatusUnauthorized, ErrAuthRequired.Error())
				return
			}
			if _, ok := s.authorizeWorkspaceAccess(w, p, r.PathValue("ws"), true); !ok {
				return
			}
		default:
			writeError(w, http.StatusForbidden, "unconfigured API authorization policy")
			return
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
			} else if policy == PolicyWorkspaceFork && r.ContentLength == 0 && ct == "" {
				// Permit bodyless `POST /api/workspaces/{ws}/fork` without requiring a Content-Type header.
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

		next(w, r.WithContext(context.WithValue(r.Context(), principalContextKey{}, p)))
	}
}

type peerCacheEntry struct {
	ips []net.IP
	exp time.Time
}

var (
	workerPeerCacheMu sync.Mutex
	workerPeerCache   = map[string]peerCacheEntry{}
)

func resolveWorkerPeerIPs(host string) []net.IP {
	if ip := net.ParseIP(host); ip != nil {
		return []net.IP{ip}
	}
	now := time.Now()
	workerPeerCacheMu.Lock()
	if ent, ok := workerPeerCache[host]; ok && now.Before(ent.exp) {
		ips := ent.ips
		workerPeerCacheMu.Unlock()
		return ips
	}
	workerPeerCacheMu.Unlock()

	ips, err := net.LookupIP(host)
	if err != nil {
		return nil
	}
	workerPeerCacheMu.Lock()
	workerPeerCache[host] = peerCacheEntry{
		ips: ips,
		exp: now.Add(15 * time.Second),
	}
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
	workerURLs := lean.GetRemoteWorkerURLs()
	if len(workerURLs) == 0 {
		return false
	}
	for _, workerURL := range workerURLs {
		u, err := url.Parse(workerURL)
		if err != nil || u.Hostname() == "" || isLoopbackHost(u.Hostname()) {
			continue
		}
		for _, cand := range resolveWorkerPeerIPs(u.Hostname()) {
			if peerIP.Equal(cand) {
				return true
			}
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

// StatusResponse extends `lean.RuntimeStatus` with active authentication mode and caller capabilities.
type StatusResponse struct {
	lean.RuntimeStatus
	AuthMode      string `json:"authMode"`
	Authenticated bool   `json:"authenticated"`
	UserID        string `json:"userId,omitempty"`
	CanPersist    bool   `json:"canPersist"`
	CanExecute    bool   `json:"canExecute"`
}

func (s *Server) handleStatus(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	mode := AuthModeNone
	if s.auth != nil {
		mode = s.auth.Mode()
	}
	userID := p.UserID
	if mode == AuthModeNone {
		userID = ""
	}
	st := StatusResponse{
		RuntimeStatus: lean.DetectLeanToolchain(),
		AuthMode:      mode,
		Authenticated: p.Authenticated,
		UserID:        userID,
		CanPersist:    p.CanPersist,
		CanExecute:    p.CanExecute,
	}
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
	if errors.Is(err, ErrWorkspaceReadOnly) || errors.Is(err, ErrWorkspaceQuotaExceeded) {
		writeError(w, http.StatusForbidden, err.Error())
		return
	}
	writeError(w, http.StatusBadRequest, err.Error())
}

func writeDispatchOrMutateError(w http.ResponseWriter, r *http.Request, err error) {
	if errors.Is(err, context.Canceled) && r.Context().Err() != nil {
		return
	}
	var cdErr *CooldownError
	if errors.As(err, &cdErr) {
		w.Header().Set("Retry-After", strconv.Itoa(cdErr.RetryAfterSeconds()))
		writeError(w, http.StatusTooManyRequests, cdErr.Error())
		return
	}
	if errors.Is(err, ErrActorCooldown) || errors.Is(err, ErrActorQueueLimit) {
		w.Header().Set("Retry-After", "1")
		writeError(w, http.StatusTooManyRequests, err.Error())
		return
	}
	if errors.Is(err, ErrQueueFull) {
		w.Header().Set("Retry-After", "1")
		writeError(w, http.StatusServiceUnavailable, err.Error())
		return
	}
	if errors.Is(err, context.DeadlineExceeded) {
		writeError(w, http.StatusGatewayTimeout, err.Error())
		return
	}
	if errors.Is(err, lean.ErrStaleSourceHash) {
		writeError(w, http.StatusConflict, err.Error())
		return
	}
	writeError(w, http.StatusBadRequest, err.Error())
}

func mergePlaygroundOverlaySources(base, overlay map[string]string, allowOverlay bool) (map[string]string, error) {
	if !allowOverlay || len(overlay) == 0 {
		return base, nil
	}
	if len(overlay) > maxZipEntries {
		return nil, fmt.Errorf("too many workspaceFiles entries (max %d)", maxZipEntries)
	}
	merged := make(map[string]string, len(base)+len(overlay))
	for k, v := range base {
		merged[k] = v
	}
	for rawPath, src := range overlay {
		normPath, err := lean.NormalizeSourceWorkspacePath(rawPath)
		if err != nil {
			return nil, err
		}
		drv := lean.DriverForFilename(normPath)
		merged[normPath] = drv.StripEmbeddedLayout(src)
	}
	return merged, nil
}

func (s *Server) handleElaborate(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	var req struct {
		WorkspaceID    string            `json:"workspaceId,omitempty"`
		WorkspaceFiles map[string]string `json:"workspaceFiles,omitempty"`
		Filename       string            `json:"filename"`
		Source         string            `json:"source"`
	}
	if !decodeJSONBody(w, r, &req, "invalid JSON payload") {
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = lean.DefaultLeanFilename
	}
	wsID := strings.TrimSpace(req.WorkspaceID)
	var wsFiles map[string]string
	isOwnerWritable := false
	if wsID != "" {
		meta, ok := s.authorizeWorkspaceAccess(w, p, wsID, false)
		if !ok {
			return
		}
		wsFiles = s.readDiskSources(wsID)
		isOwnerWritable = CanWriteWorkspace(meta, p)
	}
	mergedFiles, mErr := mergePlaygroundOverlaySources(wsFiles, req.WorkspaceFiles, !isOwnerWritable)
	if mErr != nil {
		writeError(w, http.StatusBadRequest, mErr.Error())
		return
	}
	drv := s.driverForFilename(req.Filename)
	forest, err := drv.Elaborate(r.Context(), s.dispatchContext(r, wsID), req.Filename, req.Source, mergedFiles)
	if err != nil {
		writeDispatchOrMutateError(w, r, err)
		return
	}
	if r.Context().Err() != nil {
		return
	}
	writeJSON(w, http.StatusOK, forest)
}

func (s *Server) handleMutate(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	var req lean.MutateRequest
	if !decodeJSONBody(w, r, &req, "invalid JSON mutation payload") {
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = lean.DefaultLeanFilename
	}
	wsID := strings.TrimSpace(req.WorkspaceID)
	var wsFiles map[string]string
	shouldPersist := false
	if wsID != "" {
		meta, ok := s.authorizeWorkspaceAccess(w, p, wsID, false)
		if !ok {
			return
		}
		normPath, nErr := lean.NormalizeSourceWorkspacePath(req.Filename)
		if nErr != nil {
			writeError(w, http.StatusBadRequest, nErr.Error())
			return
		}
		req.Filename = normPath
		wsFiles = s.readDiskSources(wsID)
		shouldPersist = CanWriteWorkspace(meta, p)
	}
	mergedFiles, mErr := mergePlaygroundOverlaySources(wsFiles, req.WorkspaceFiles, !shouldPersist)
	if mErr != nil {
		writeError(w, http.StatusBadRequest, mErr.Error())
		return
	}

	drv := s.driverForFilename(req.Filename)
	res, err := drv.Mutate(r.Context(), s.dispatchContext(r, wsID), req, mergedFiles)
	if err != nil {
		writeDispatchOrMutateError(w, r, err)
		return
	}

	if r.Context().Err() != nil {
		return
	}

	if shouldPersist && s.store != nil && res.Forest != nil {
		if _, _, saveErr := s.store.SaveSourceOnly(wsID, req.Filename, res.Forest.Source, true); saveErr != nil {
			writeStoreError(w, saveErr)
			return
		}
		res.Persisted = true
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

func (s *Server) elaborateActiveSnapshot(r *http.Request, snap *WorkspaceSnapshot) {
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
	drv := s.driverForFilename(activeEntry.Path)
	forest, err := drv.Elaborate(r.Context(), s.dispatchContext(r, snap.ID), activeEntry.Path, activeEntry.Source, wsMap)
	if err != nil {
		snap.Forest = lean.NewDiagnosticForest(activeEntry.Path, activeEntry.Source, err.Error())
		return
	}
	snap.Forest = forest
}

func (s *Server) handleListWorkspaces(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	list, err := s.store.ListWorkspacesFor(p)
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
	p := principalFromContext(r.Context())
	var req struct {
		Title      string `json:"title"`
		TemplateID string `json:"templateId"`
	}
	if !decodeJSONBody(w, r, &req, "invalid JSON payload") {
		return
	}
	snap, err := s.store.CreateWorkspaceFor(p.UserID, req.Title, req.TemplateID)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	AnnotateSnapshotForPrincipal(snap, p)
	s.elaborateActiveSnapshot(r, snap)
	writeJSON(w, http.StatusCreated, snap)
}

func (s *Server) handleForkWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	var req struct {
		Title      string            `json:"title,omitempty"`
		ActiveFile string            `json:"activeFile,omitempty"`
		Files      []BatchFileUpdate `json:"files,omitempty"`
	}
	if r.Body != nil && r.ContentLength != 0 {
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil && !errors.Is(err, io.EOF) {
			var maxErr *http.MaxBytesError
			if errors.As(err, &maxErr) {
				writeError(w, http.StatusRequestEntityTooLarge, "request body exceeds size limit")
				return
			}
			writeError(w, http.StatusBadRequest, "invalid JSON fork payload")
			return
		}
	}
	snap, err := s.store.ForkWorkspace(wsID, p.UserID, req.Title, req.ActiveFile, req.Files)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	AnnotateSnapshotForPrincipal(snap, p)
	s.elaborateActiveSnapshot(r, snap)
	writeJSON(w, http.StatusCreated, snap)
}

func (s *Server) handleGetWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	snap, err := s.store.LoadWorkspace(wsID)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	AnnotateSnapshotForPrincipal(snap, p)
	if target := strings.TrimSpace(r.URL.Query().Get("file")); target != "" {
		if containsFilePath(snap.Files, target) {
			snap.ActiveFile = target
		}
	}
	s.elaborateActiveSnapshot(r, snap)
	if r.Context().Err() != nil {
		return
	}
	writeJSON(w, http.StatusOK, snap)
}

func (s *Server) handleUpdateWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	var req struct {
		Title      string `json:"title"`
		ActiveFile string `json:"activeFile"`
		Visibility string `json:"visibility"`
	}
	if !decodeJSONBody(w, r, &req, "invalid JSON payload") {
		return
	}
	snap, err := s.store.UpdateWorkspaceMeta(wsID, req.Title, req.ActiveFile, req.Visibility)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	AnnotateSnapshotForPrincipal(snap, p)
	writeJSON(w, http.StatusOK, snap)
}

func (s *Server) handleDeleteWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	if err := s.store.DeleteWorkspace(wsID); err != nil {
		writeStoreError(w, err)
		return
	}
	list, err := s.store.ListWorkspacesFor(p)
	if err != nil {
		writeError(w, http.StatusInternalServerError, err.Error())
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"deleted":    wsID,
		"workspaces": list,
	})
}

func (s *Server) saveBatchAndElaborate(r *http.Request, wsID string, updates []BatchFileUpdate, activeFile string, setActive, elaborate bool) (*WorkspaceSnapshot, []string, *lean.ProofForest, error) {
	p := principalFromContext(r.Context())
	snap, savedPaths, err := s.store.SaveFiles(wsID, updates, activeFile, setActive)
	if err != nil {
		return nil, nil, nil, err
	}
	AnnotateSnapshotForPrincipal(snap, p)
	var forest *lean.ProofForest
	if elaborate && len(snap.Files) > 0 {
		targetPath := snap.ActiveFile
		if strings.TrimSpace(activeFile) != "" {
			if normTarget, nErr := lean.NormalizeSourceWorkspacePath(activeFile); nErr == nil && containsFilePath(snap.Files, normTarget) {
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
		drv := s.driverForFilename(targetPath)
		elabForest, elabErr := drv.Elaborate(r.Context(), s.dispatchContext(r, wsID), targetPath, targetSource, wsMap)
		if elabErr != nil {
			forest = lean.NewDiagnosticForest(targetPath, targetSource, elabErr.Error())
		} else {
			forest = elabForest
		}
	}
	return snap, savedPaths, forest, nil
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
	snap, savedPaths, forest, err := s.saveBatchAndElaborate(r, wsID, []BatchFileUpdate{{
		Path:         req.Path,
		Source:       req.Source,
		Layout:       req.Layout,
		UpdateLayout: true,
	}}, req.Path, req.SetActive, req.Elaborate)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"savedPath": savedPaths[0],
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
	snap, savedPaths, forest, err := s.saveBatchAndElaborate(r, wsID, req.Files, req.ActiveFile, req.SetActive, req.Elaborate)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"savedPaths": savedPaths,
		"workspace":  snap,
		"forest":     forest,
	})
}

func (s *Server) handleRenameWorkspaceEntry(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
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
	AnnotateSnapshotForPrincipal(snap, p)
	s.elaborateActiveSnapshot(r, snap)
	writeJSON(w, http.StatusOK, map[string]any{
		"newPath":   newPath,
		"workspace": snap,
	})
}

func (s *Server) handleDeleteWorkspaceEntry(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	targetPath := strings.TrimSpace(r.URL.Query().Get("path"))
	if targetPath == "" {
		writeError(w, http.StatusBadRequest, "missing path parameter")
		return
	}
	snap, err := s.store.DeleteEntry(wsID, targetPath)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	AnnotateSnapshotForPrincipal(snap, p)
	s.elaborateActiveSnapshot(r, snap)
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

func (s *Server) finalizeWorkspaceImport(w http.ResponseWriter, r *http.Request, customTitle, targetWs string, entries []WorkspaceFileEntry) {
	p := principalFromContext(r.Context())
	cleanTarget := strings.TrimSpace(targetWs)
	if cleanTarget != "" {
		if _, ok := s.authorizeWorkspaceAccess(w, p, cleanTarget, true); !ok {
			return
		}
	}
	snap, err := s.store.ImportEntriesFor(p.UserID, customTitle, cleanTarget, entries)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	AnnotateSnapshotForPrincipal(snap, p)
	s.elaborateActiveSnapshot(r, snap)
	writeJSON(w, http.StatusCreated, snap)
}

func (s *Server) handleImportWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	ct := strings.ToLower(r.Header.Get("Content-Type"))
	targetWs := strings.TrimSpace(r.URL.Query().Get("targetWs"))
	customTitle := strings.TrimSpace(r.URL.Query().Get("title"))
	if targetWs != "" {
		if _, ok := s.authorizeWorkspaceAccess(w, p, targetWs, true); !ok {
			return
		}
	}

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
		s.finalizeWorkspaceImport(w, r, customTitle, targetWs, entries)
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
	s.finalizeWorkspaceImport(w, r, customTitle, targetWs, entries)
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
