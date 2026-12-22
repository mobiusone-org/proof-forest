package server

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"net"
	"net/http"
	"net/url"
	"os"
	"path"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/prover"
	"github.com/mobiusone-org/proof-forest/internal/vcs"
)

const (
	maxJSONRequestBytes        = prover.MaxWorkerRequestBytes // 40 MiB (covers 32 MiB workspace + JSON framing)
	maxImportRequestBytes      = prover.MaxWorkerRequestBytes // 40 MiB for JSON imports; raw ZIP streams enforce 32 MiB in readBoundedStream
	maxUnauthStaticReadsGlobal = 16
	maxUnauthStaticReadsPerIP  = 4
	maxWarmPublicFiles         = 12
	defaultWebCSP              = "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self' data: blob:; font-src 'self'; connect-src 'self'; object-src 'none'; base-uri 'none'; frame-ancestors 'none'; form-action 'self'"
)

// StatusDecoratorFunc optionally decorates `/api/status` responses per request
// (for example, attaching declarative `UIPolicy`, session badges, or environment restrictions).
type StatusDecoratorFunc func(r *http.Request, p Principal, st *StatusResponse)

// ServerOption customizes internal Server dependencies (`Store`, `StoreConfig`, `Authenticator`, `prover.Registry`, `vcs.Vault`, or `QueueConfig`).
type ServerOption func(*serverBuildOptions)

type serverBuildOptions struct {
	workspacesDir   *string
	store           Store
	storeCfg        *StoreConfig
	auth            Authenticator
	registry        *prover.Registry
	adapter         prover.Adapter
	enableCache     *bool
	queueCfg        *QueueConfig
	vcsCfg          *VCSConfig
	vcsVault        vcs.Vault
	uiExtensionURL  string
	statusDecorator StatusDecoratorFunc
}

// WithWorkspacesDir overrides the filesystem root directory used when constructing the default
// `WorkspaceStore` and default `vcs.FileVault` location.
func WithWorkspacesDir(dir string) ServerOption {
	return func(o *serverBuildOptions) {
		d := dir
		o.workspacesDir = &d
	}
}

// WithStore overrides the backing workspace `Store` implementation.
func WithStore(store Store) ServerOption {
	return func(o *serverBuildOptions) { o.store = store }
}

// WithStoreConfig customizes the default `WorkspaceStore` constructed when `WithStore` is not provided.
func WithStoreConfig(cfg StoreConfig) ServerOption {
	return func(o *serverBuildOptions) { o.storeCfg = &cfg }
}

// WithAuthenticator sets the `Authenticator` implementation (and scheduling `ActorResolver`).
func WithAuthenticator(auth Authenticator) ServerOption {
	return func(o *serverBuildOptions) { o.auth = auth }
}

// WithProverRegistry configures the multi-engine `prover.Registry` backing `/api/status`, `/api/elaborate`, and `/api/mutate`.
func WithProverRegistry(reg *prover.Registry) ServerOption {
	return func(o *serverBuildOptions) {
		o.registry = reg
		o.adapter = nil
	}
}

// WithProverAdapter registers a single `prover.Adapter` in a fresh `prover.Registry` (convenient for unit tests).
func WithProverAdapter(ad prover.Adapter) ServerOption {
	return func(o *serverBuildOptions) {
		o.adapter = ad
		o.registry = nil
	}
}

// WithEnableForestCache explicitly enables or disables the server-level ProofForest LRU cache.
func WithEnableForestCache(enable bool) ServerOption {
	return func(o *serverBuildOptions) { o.enableCache = &enable }
}

// WithQueueConfig customizes the API server's centralized `FairQueueScheduler`.
func WithQueueConfig(cfg QueueConfig) ServerOption {
	return func(o *serverBuildOptions) { o.queueCfg = &cfg }
}

// WithUIExtensionURL configures an optional same-origin ES module path exposed in `/api/status` (`uiExtensionUrl`).
func WithUIExtensionURL(rawURL string) ServerOption {
	return func(o *serverBuildOptions) { o.uiExtensionURL = rawURL }
}

// WithStatusDecorator configures an optional per-request callback to decorate `/api/status` responses.
func WithStatusDecorator(fn StatusDecoratorFunc) ServerOption {
	return func(o *serverBuildOptions) { o.statusDecorator = fn }
}

// RouteAuthPolicy declares the coarse authorization class enforced on an `/api/*` route.
type RouteAuthPolicy string

const (
	PolicyPublicStatus         RouteAuthPolicy = "public_status"
	PolicyExecute              RouteAuthPolicy = "execute"
	PolicyPersist              RouteAuthPolicy = "persist"
	PolicyWorkspaceRead        RouteAuthPolicy = "workspace_read"
	PolicyWorkspaceExecuteRead RouteAuthPolicy = "workspace_execute_read"
	PolicyWorkspaceFork        RouteAuthPolicy = "workspace_fork"
	PolicyWorkspaceOwner       RouteAuthPolicy = "workspace_owner"
)

type apiRouteSpec struct {
	Pattern string
	Policy  RouteAuthPolicy
}

type Server struct {
	store            Store
	auth             Authenticator
	registry         *prover.Registry
	queue            *FairQueueScheduler
	cache            *prover.ForestCache
	useCache         bool
	vcsEngine        *vcs.Engine
	vcsBroker        *vcs.CredentialBroker
	uiExtensionURL   string
	statusDecorator  StatusDecoratorFunc
	allowedHosts     []string
	registeredRoutes []apiRouteSpec
	unauthReadMu     sync.Mutex
	unauthReadTotal  int
	unauthReadByIP   map[string]int
}

// NewWithWorkspaces initializes a Server backed by workspacesDir (unless overridden via `WithStore`).
func NewWithWorkspaces(examplesFS fs.FS, workspacesDir string, opts ...ServerOption) (*Server, error) {
	var cfg serverBuildOptions
	for _, opt := range opts {
		if opt != nil {
			opt(&cfg)
		}
	}
	if cfg.workspacesDir != nil {
		workspacesDir = *cfg.workspacesDir
	}

	auth := cfg.auth
	if auth == nil {
		defaultAuth, aErr := NewAuthenticator(AuthConfig{Mode: AuthModeNone})
		if aErr != nil {
			return nil, aErr
		}
		auth = defaultAuth
	}

	sCfg := DefaultStoreConfig(auth.Mode())
	if cfg.storeCfg != nil {
		sCfg = *cfg.storeCfg
	}

	store := cfg.store
	if store == nil {
		wsStore, err := NewWorkspaceStore(examplesFS, workspacesDir, sCfg)
		if err != nil {
			return nil, err
		}
		store = wsStore
	}

	reg := cfg.registry
	useCache := true
	if reg == nil {
		reg = prover.NewRegistry()
		if cfg.adapter != nil {
			reg.RegisterLocalAdapter(cfg.adapter)
			useCache = false
		}
	}
	if cfg.enableCache != nil {
		useCache = *cfg.enableCache
	}

	vcsEngine, vcsBroker, vErr := initServerVCS(workspacesDir, auth.Mode(), sCfg.ReadOnlyDisk, cfg.vcsCfg, cfg.vcsVault, reg.RemoteWorkerURLs())
	if vErr != nil {
		return nil, vErr
	}

	uiExtURL, uErr := ValidateUIExtensionURL(cfg.uiExtensionURL)
	if uErr != nil {
		return nil, uErr
	}

	qCfg := QueueConfig{}
	if cfg.queueCfg != nil {
		qCfg = *cfg.queueCfg
	}
	if qCfg.CapacityFunc == nil {
		qCfg.CapacityFunc = reg.EffectiveCapacity
	}
	queue := NewFairQueueScheduler(qCfg)

	return &Server{
		store:           store,
		auth:            auth,
		registry:        reg,
		queue:           queue,
		cache:           prover.NewForestCache(prover.DefaultForestCacheMaxEntries, prover.DefaultForestCacheMaxBytes),
		useCache:        useCache,
		vcsEngine:       vcsEngine,
		vcsBroker:       vcsBroker,
		uiExtensionURL:  uiExtURL,
		statusDecorator: cfg.statusDecorator,
	}, nil
}

// Registry returns the underlying prover environment registry managed by this Server.
func (s *Server) Registry() *prover.Registry {
	return s.registry
}

func (s *Server) dispatchContext(r *http.Request, workspaceID, environmentID string) prover.DispatchContext {
	actorKey := "ip:loopback"
	if s.auth != nil {
		if a := strings.TrimSpace(s.auth.ResolveActor(r).Key); a != "" {
			actorKey = a
		}
	}
	return prover.DispatchContext{
		ActorKey:      actorKey,
		WorkspaceID:   strings.TrimSpace(workspaceID),
		EnvironmentID: strings.TrimSpace(environmentID),
	}
}

// AddAllowedHosts registers comma-separated exact hosts/IPs (e.g. "192.168.1.10,macbook.local")
// or leading-dot domain suffixes (e.g. ".local,.ts.net") permitted in incoming Host headers.
func (s *Server) AddAllowedHosts(rawCSVs ...string) {
	for _, rawCSV := range rawCSVs {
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

func inspectNonLoopbackExposure(effectiveBindAddr, allowedHostsCSV string) (nonLoopbackAllowedHost string, nonLoopbackBindAddr bool) {
	for _, item := range strings.Split(allowedHostsCSV, ",") {
		if strings.TrimSpace(item) == "" {
			continue
		}
		entry := normalizeAllowedHostEntry(item)
		if entry == "" || strings.HasPrefix(entry, ".") || !isLoopbackHost(entry) {
			return strings.TrimSpace(item), false
		}
	}
	bindHost, _ := splitNormalizedHostPort(effectiveBindAddr)
	if !isLoopbackHost(bindHost) {
		return "", true
	}
	return "", false
}

// validateServerModeConfig enforces that `--lean-mode=full` is restricted to single-user loopback
// bindings and never combined with non-loopback `allowedHosts` or non-loopback bind addresses.
func validateServerModeConfig(rawMode, effectiveBindAddr, allowedHostsCSV string) (string, error) {
	mode, err := normalizeExecutionMode(rawMode)
	if err != nil {
		return "", err
	}
	if mode != "full" {
		return mode, nil
	}

	badHost, badBind := inspectNonLoopbackExposure(effectiveBindAddr, allowedHostsCSV)
	if badHost != "" {
		return "", fmt.Errorf("full mode is single-user only and cannot be combined with non-loopback allowed host %q", badHost)
	}
	if badBind {
		return "", fmt.Errorf("full mode requires a loopback bind address (got %q); use proof-only mode for shared bindings", effectiveBindAddr)
	}

	return mode, nil
}

func (s *Server) RegisterRoutes(mux *http.ServeMux, webFS fs.FS) {
	s.registeredRoutes = nil
	api := func(pattern string, policy RouteAuthPolicy, h http.HandlerFunc) {
		s.registeredRoutes = append(s.registeredRoutes, apiRouteSpec{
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
	api("POST /api/workspaces/clone", PolicyPersist, s.handleCloneWorkspace)
	api("GET /api/user/workspace-prefs", PolicyPersist, s.handleGetUserWorkspacePrefs)
	api("PUT /api/user/workspace-prefs", PolicyPersist, s.handleUpdateUserWorkspacePrefs)
	api("GET /api/workspaces/{ws}", PolicyWorkspaceRead, s.handleGetWorkspace)
	api("POST /api/workspaces/{ws}/fork", PolicyWorkspaceFork, s.handleForkWorkspace)
	api("PATCH /api/workspaces/{ws}", PolicyWorkspaceOwner, s.handleUpdateWorkspace)
	api("DELETE /api/workspaces/{ws}", PolicyWorkspaceOwner, s.handleDeleteWorkspace)
	api("PUT /api/workspaces/{ws}/files", PolicyWorkspaceOwner, s.handleSaveWorkspaceFiles)
	api("POST /api/workspaces/{ws}/rename", PolicyWorkspaceOwner, s.handleRenameWorkspaceEntry)
	api("DELETE /api/workspaces/{ws}/file", PolicyWorkspaceOwner, s.handleDeleteWorkspaceEntry)
	api("GET /api/workspaces/{ws}/export-zip", PolicyWorkspaceRead, s.handleExportWorkspaceZip)

	api("GET /api/workspaces/{ws}/git/status", PolicyWorkspaceExecuteRead, s.handleWorkspaceGitStatus)
	api("POST /api/workspaces/{ws}/git/init", PolicyWorkspaceOwner, s.handleWorkspaceGitInit)
	api("POST /api/workspaces/{ws}/git/config", PolicyWorkspaceOwner, s.handleWorkspaceGitConfig)
	api("POST /api/workspaces/{ws}/git/deploy-key", PolicyWorkspaceOwner, s.handleWorkspaceGitDeployKey)
	api("POST /api/workspaces/{ws}/git/branch", PolicyWorkspaceOwner, s.handleWorkspaceGitBranch)
	api("POST /api/workspaces/{ws}/git/commit", PolicyWorkspaceOwner, s.handleWorkspaceGitCommit)
	api("POST /api/workspaces/{ws}/git/sync", PolicyWorkspaceOwner, s.handleWorkspaceGitSync)
	api("POST /api/workspaces/{ws}/git/discard", PolicyWorkspaceOwner, s.handleWorkspaceGitDiscard)

	api("GET /api/git/credentials", PolicyPersist, s.handleListGitCredentials)
	api("PUT /api/git/credentials", PolicyPersist, s.handleUpsertGitCredential)
	api("DELETE /api/git/credentials", PolicyPersist, s.handleDeleteGitCredential)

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
func (s *Server) authorizeWorkspaceAccess(w http.ResponseWriter, ctx context.Context, p Principal, wsID string, needWrite bool) (WorkspaceMeta, bool) {
	cleanID := strings.TrimSpace(wsID)
	if s.store == nil {
		writeError(w, http.StatusNotFound, ErrWorkspaceNotFound.Error())
		return WorkspaceMeta{}, false
	}
	meta, exists, err := s.store.GetWorkspaceMeta(ctx, cleanID)
	if err != nil {
		writeStoreError(w, err)
		return WorkspaceMeta{}, false
	}
	if !exists || !CanReadWorkspace(meta, p) {
		writeError(w, http.StatusNotFound, ErrWorkspaceNotFound.Error())
		return WorkspaceMeta{}, false
	}
	if !s.store.AllowPublicListing() && meta.OwnerID != OwnerSystem && !CanWriteWorkspace(meta, p) {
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

		if s.isRemoteWorkerPeerAddr(r.RemoteAddr) {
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
				cleanID := strings.TrimSpace(r.PathValue("ws"))
				var meta WorkspaceMeta
				exists := false
				allowListing := false
				if s.store != nil {
					var mErr error
					meta, exists, mErr = s.store.GetWorkspaceMeta(r.Context(), cleanID)
					if mErr != nil {
						writeStoreError(w, mErr)
						return
					}
					allowListing = s.store.AllowPublicListing()
				}
				if !exists || !CanStaticPublicReadWorkspace(meta, allowListing) {
					writeError(w, http.StatusUnauthorized, ErrAuthRequired.Error())
					return
				}
				releaseSlot, ok := s.acquireUnauthStaticReadSlot(w, r)
				if !ok {
					return
				}
				defer releaseSlot()
			} else {
				if _, ok := s.authorizeWorkspaceAccess(w, r.Context(), p, r.PathValue("ws"), false); !ok {
					return
				}
			}
		case PolicyWorkspaceExecuteRead:
			if !p.CanExecute {
				writeError(w, http.StatusUnauthorized, ErrAuthRequired.Error())
				return
			}
			if _, ok := s.authorizeWorkspaceAccess(w, r.Context(), p, r.PathValue("ws"), false); !ok {
				return
			}
		case PolicyWorkspaceFork:
			if !p.CanPersist {
				s.writePersistenceDenied(w, p)
				return
			}
			if _, ok := s.authorizeWorkspaceAccess(w, r.Context(), p, r.PathValue("ws"), false); !ok {
				return
			}
		case PolicyWorkspaceOwner:
			if !p.CanExecute {
				writeError(w, http.StatusUnauthorized, ErrAuthRequired.Error())
				return
			}
			if _, ok := s.authorizeWorkspaceAccess(w, r.Context(), p, r.PathValue("ws"), true); !ok {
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
					!strings.HasPrefix(ct, "application/octet-stream") {
					writeError(w, http.StatusUnsupportedMediaType, "unsupported Content-Type for workspace import")
					return
				}
			} else if policy == PolicyWorkspaceFork && r.ContentLength == 0 && ct == "" {
				// Permit bodyless `POST /api/workspaces/{ws}/fork` without requiring a Content-Type header.
			} else if !strings.HasPrefix(ct, "application/json") {
				writeError(w, http.StatusUnsupportedMediaType, "Content-Type must be application/json")
				return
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

func (s *Server) isRemoteWorkerPeerAddr(remoteAddr string) bool {
	if s == nil || s.registry == nil || strings.TrimSpace(remoteAddr) == "" {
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
	workerURLs := s.registry.RemoteWorkerURLs()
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
	if isLoopbackHost(h) {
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

// UIPolicy carries optional declarative UI capability flags in `/api/status`.
// Omitted fields default to `true` on the client so unconfigured deployments behave identically.
type UIPolicy struct {
	AllowPrivateVisibility    *bool `json:"allowPrivateVisibility,omitempty"`
	AllowMembersVisibility    *bool `json:"allowMembersVisibility,omitempty"`
	AllowPublicVisibility     *bool `json:"allowPublicVisibility,omitempty"`
	AllowManualGitCredentials *bool `json:"allowManualGitCredentials,omitempty"`
}

// StatusResponse exposes only UI-visible engine, environment catalog, and session capabilities without
// internal worker URLs, host filesystem paths, CPU architecture, or worker slot counts.
type StatusResponse struct {
	EngineMode           string                   `json:"engineMode,omitempty"`
	LeanMode             string                   `json:"leanMode,omitempty"`
	LeanDetected         bool                     `json:"leanDetected"`
	LeanVersion          string                   `json:"leanVersion,omitempty"`
	DefaultEnvironmentID string                   `json:"defaultEnvironmentId,omitempty"`
	Environments         []prover.EnvironmentInfo `json:"environments,omitempty"`
	GitDetected          bool                     `json:"gitDetected,omitempty"`
	GitAmbientEnabled    bool                     `json:"gitAmbientEnabled,omitempty"`
	AuthMode             string                   `json:"authMode"`
	Authenticated        bool                     `json:"authenticated"`
	UserID               string                   `json:"userId,omitempty"`
	DisplayLabel         string                   `json:"displayLabel,omitempty"`
	SessionBadge         string                   `json:"sessionBadge,omitempty"`
	SessionNote          string                   `json:"sessionNote,omitempty"`
	UIExtensionURL       string                   `json:"uiExtensionUrl,omitempty"`
	Policy               *UIPolicy                `json:"policy,omitempty"`
	CanPersist           bool                     `json:"canPersist"`
	CanExecute           bool                     `json:"canExecute"`
	AllowPublicListing   bool                     `json:"allowPublicListing"`
	AuthLoginURL         string                   `json:"authLoginUrl,omitempty"`
	AuthLogoutURL        string                   `json:"authLogoutUrl,omitempty"`
}

func (s *Server) handleStatus(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	mode := AuthModeNone
	if s.auth != nil {
		mode = s.auth.Mode()
	}
	userID := p.UserID
	displayLabel := ""
	if mode == AuthModeNone {
		userID = ""
	} else if mode == AuthModeProxy && p.Authenticated {
		displayLabel = p.DisplayLabel
	}
	st := StatusResponse{
		AuthMode:           mode,
		Authenticated:      p.Authenticated,
		UserID:             userID,
		DisplayLabel:       displayLabel,
		UIExtensionURL:     s.uiExtensionURL,
		CanPersist:         p.CanPersist,
		CanExecute:         p.CanExecute,
		AllowPublicListing: s.store == nil || s.store.AllowPublicListing(),
	}
	if mode == AuthModeProxy {
		if ep, ok := s.auth.(AuthEndpointProvider); ok {
			st.AuthLoginURL = ep.LoginURL()
			st.AuthLogoutURL = ep.LogoutURL()
		}
	}
	if p.CanExecute && s.registry != nil {
		snap := s.registry.Snapshot(r.Context())
		envs := snap.Environments
		defaultEnvID := snap.DefaultEnvID
		primaryMode := snap.PrimaryMode
		if !p.Authenticated {
			filtered := make([]prover.EnvironmentInfo, 0, len(envs))
			defaultStillAllowed := false
			for _, env := range envs {
				if env.ExecutionPolicy == prover.PolicyUnrestricted {
					continue
				}
				filtered = append(filtered, env)
				if env.ID == defaultEnvID {
					defaultStillAllowed = true
				}
			}
			envs = filtered
			if !defaultStillAllowed {
				defaultEnvID = ""
				primaryMode = "no-kernel"
				for _, env := range envs {
					if env.Available {
						defaultEnvID = env.ID
						primaryMode = env.EngineMode
						break
					}
				}
			}
		}
		st.EngineMode = primaryMode
		st.DefaultEnvironmentID = defaultEnvID
		st.Environments = envs
		for _, env := range envs {
			if env.Language == "lean4" && env.Available {
				st.LeanDetected = true
				if st.LeanVersion == "" {
					st.LeanVersion = env.EngineVersion
				}
				if st.LeanMode == "" {
					if env.ExecutionPolicy == prover.PolicyUnrestricted {
						st.LeanMode = "full"
					} else {
						st.LeanMode = prover.PolicyProofOnly
					}
				}
			}
		}
		if st.LeanMode == "" && len(envs) > 0 {
			for _, env := range envs {
				if env.Language == "lean4" {
					if env.ExecutionPolicy == prover.PolicyUnrestricted {
						st.LeanMode = "full"
					} else {
						st.LeanMode = prover.PolicyProofOnly
					}
					break
				}
			}
		}
	}
	if p.CanExecute && s.vcsEngine != nil {
		st.GitDetected = vcs.DetectGit()
	}
	if p.CanPersist && s.vcsEngine != nil && s.vcsBroker != nil {
		st.GitAmbientEnabled = s.vcsBroker.AllowAmbient()
	}
	if s.statusDecorator != nil {
		s.statusDecorator(r, p, &st)
	}
	writeJSON(w, http.StatusOK, st)
}

func (s *Server) readDiskSources(ctx context.Context, workspaceID string) map[string]string {
	wsID := strings.TrimSpace(workspaceID)
	if wsID == "" || s.store == nil {
		return nil
	}
	m, err := s.store.ReadSourceMap(ctx, wsID)
	if err != nil {
		return nil
	}
	return m
}

func decodeJSONBody(w http.ResponseWriter, r *http.Request, dst any, invalidMsg string) bool {
	return decodeJSONBodyMode(w, r, dst, invalidMsg, false)
}

func decodeOptionalJSONBody(w http.ResponseWriter, r *http.Request, dst any, invalidMsg string) bool {
	if r.Body == nil {
		return true
	}
	return decodeJSONBodyMode(w, r, dst, invalidMsg, true)
}

func decodeJSONBodyMode(w http.ResponseWriter, r *http.Request, dst any, invalidMsg string, allowEOF bool) bool {
	dec := json.NewDecoder(r.Body)
	if err := dec.Decode(dst); err != nil {
		if allowEOF && errors.Is(err, io.EOF) {
			return true
		}
		var maxErr *http.MaxBytesError
		if errors.As(err, &maxErr) {
			writeError(w, http.StatusRequestEntityTooLarge, "request body exceeds size limit")
			return false
		}
		writeError(w, http.StatusBadRequest, invalidMsg)
		return false
	}
	var trailing any
	if err := dec.Decode(&trailing); !errors.Is(err, io.EOF) {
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

func sanitizeStoreErrorMessage(err error) string {
	var pathErr *fs.PathError
	var linkErr *os.LinkError
	var sysErr *os.SyscallError
	if errors.As(err, &pathErr) || errors.As(err, &linkErr) || errors.As(err, &sysErr) {
		switch {
		case errors.Is(err, fs.ErrNotExist):
			return "requested workspace path does not exist"
		case errors.Is(err, fs.ErrExist):
			return "destination workspace path already exists"
		case errors.Is(err, fs.ErrPermission):
			return "workspace file permission denied"
		default:
			return "workspace file operation failed"
		}
	}
	return err.Error()
}

// APIError is a structured HTTP API error that custom `Store`, `vcs.Vault`, or `Authenticator`
// implementations may return (directly or wrapped) to specify an explicit HTTP status code,
// machine-readable `Code`, optional `RetryAfter` seconds, and optional remediation action
// (`ActionLabel` + `ActionURL`) serialized into `APIErrorResponse`.
type APIError struct {
	Status      int
	Message     string
	Code        string
	ActionLabel string
	ActionURL   string
	RetryAfter  int
	Cause       error
}

func (e *APIError) Error() string {
	if e == nil {
		return ""
	}
	if msg := strings.TrimSpace(e.Message); msg != "" {
		return msg
	}
	if e.Cause != nil {
		return e.Cause.Error()
	}
	if e.Status > 0 {
		if txt := http.StatusText(e.Status); txt != "" {
			return txt
		}
	}
	return "request failed"
}

func (e *APIError) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.Cause
}

// SanitizeActionURL validates an actionable error remediation link, permitting only same-origin
// relative paths (`/path` without `..` traversal, backslashes, or `//`), `https://` URLs,
// or loopback `http://` URLs.
func SanitizeActionURL(raw string) string {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return ""
	}
	if strings.HasPrefix(trimmed, "/") {
		rel, err := ValidateUIExtensionURL(trimmed)
		if err != nil {
			return ""
		}
		return rel
	}
	validated, err := ValidateAuthNavigationURL(trimmed, false)
	if err != nil {
		return ""
	}
	return validated
}

func writeStructuredAPIError(w http.ResponseWriter, apiErr *APIError) {
	status := apiErr.Status
	if status < 400 || status > 599 {
		status = http.StatusBadRequest
	}
	if apiErr.RetryAfter > 0 {
		w.Header().Set("Retry-After", strconv.Itoa(apiErr.RetryAfter))
	}
	actionURL := SanitizeActionURL(apiErr.ActionURL)
	actionLabel := strings.TrimSpace(apiErr.ActionLabel)
	if actionURL == "" || actionLabel == "" {
		actionURL = ""
		actionLabel = ""
	}
	msg := strings.TrimSpace(apiErr.Message)
	if msg == "" {
		msg = sanitizeStoreErrorMessage(apiErr)
	}
	writeJSON(w, status, APIErrorResponse{
		Error:       msg,
		Code:        strings.TrimSpace(apiErr.Code),
		ActionLabel: actionLabel,
		ActionURL:   actionURL,
	})
}

func writeStoreError(w http.ResponseWriter, err error) {
	var apiErr *APIError
	if errors.As(err, &apiErr) && apiErr != nil {
		writeStructuredAPIError(w, apiErr)
		return
	}
	if errors.Is(err, ErrAuthRequired) {
		writeError(w, http.StatusUnauthorized, ErrAuthRequired.Error())
		return
	}
	if errors.Is(err, ErrWorkspaceNotFound) {
		writeError(w, http.StatusNotFound, ErrWorkspaceNotFound.Error())
		return
	}
	if errors.Is(err, ErrWorkspaceReadOnly) || errors.Is(err, ErrWorkspaceQuotaExceeded) || errors.Is(err, ErrPublicListingDisabled) {
		writeError(w, http.StatusForbidden, err.Error())
		return
	}
	if errors.Is(err, ErrWorkspaceConflict) {
		writeError(w, http.StatusConflict, err.Error())
		return
	}
	if errors.Is(err, ErrWorkspaceSizeLimit) {
		writeError(w, http.StatusRequestEntityTooLarge, err.Error())
		return
	}
	if errors.Is(err, ErrStoreUnavailable) {
		writeError(w, http.StatusServiceUnavailable, err.Error())
		return
	}
	if errors.Is(err, context.DeadlineExceeded) {
		writeError(w, http.StatusGatewayTimeout, err.Error())
		return
	}
	writeError(w, http.StatusBadRequest, sanitizeStoreErrorMessage(err))
}

func writeDispatchOrMutateError(w http.ResponseWriter, r *http.Request, err error) {
	if errors.Is(err, context.Canceled) && r.Context().Err() != nil {
		return
	}
	var apiErr *APIError
	if errors.As(err, &apiErr) && apiErr != nil {
		writeStructuredAPIError(w, apiErr)
		return
	}
	if errors.Is(err, ErrAuthRequired) {
		writeError(w, http.StatusUnauthorized, ErrAuthRequired.Error())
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
	if errors.Is(err, ErrQueueFull) || errors.Is(err, prover.ErrWorkerBusy) || prover.IsDispatchRejection(err) {
		w.Header().Set("Retry-After", "1")
		writeError(w, http.StatusServiceUnavailable, err.Error())
		return
	}
	if errors.Is(err, context.DeadlineExceeded) || errors.Is(err, prover.ErrWorkerTimeout) {
		writeError(w, http.StatusGatewayTimeout, err.Error())
		return
	}
	if errors.Is(err, prover.ErrWorkerMemoryLimit) {
		writeError(w, http.StatusUnprocessableEntity, err.Error())
		return
	}
	if errors.Is(err, prover.ErrToolchainNotFound) || errors.Is(err, prover.ErrWorkerUnavailable) {
		writeError(w, http.StatusServiceUnavailable, err.Error())
		return
	}
	if errors.Is(err, prover.ErrStaleSourceHash) {
		writeError(w, http.StatusConflict, err.Error())
		return
	}
	if errors.Is(err, prover.ErrMutateUnsupported) {
		writeError(w, http.StatusNotImplemented, err.Error())
		return
	}
	writeError(w, http.StatusBadRequest, err.Error())
}

func mergePlaygroundOverlaySources(base, overlay map[string]string, allowOverlay bool) (map[string]string, error) {
	if !allowOverlay || len(overlay) == 0 {
		return base, nil
	}
	if len(overlay) > maxZipEntries {
		return nil, fmt.Errorf("%w: too many workspaceFiles entries (max %d)", ErrWorkspaceSizeLimit, maxZipEntries)
	}
	merged := make(map[string]string, len(base)+len(overlay))
	for k, v := range base {
		merged[k] = v
	}
	var overlayBytes int64
	for rawPath, src := range overlay {
		normPath, err := prover.NormalizeSourceWorkspacePath(rawPath)
		if err != nil {
			return nil, err
		}
		clean := prover.StripEmbeddedLayout(normPath, src)
		overlayBytes += int64(len(clean))
		if overlayBytes > maxZipTotalBytes {
			return nil, fmt.Errorf("%w: workspaceFiles overlay exceeds 32 MiB limit", ErrWorkspaceSizeLimit)
		}
		merged[normPath] = clean
	}
	return merged, nil
}

func (s *Server) resolveEnvironmentForPrincipal(ctx context.Context, requestedEnvID, filename string) (prover.Adapter, prover.EnvironmentInfo, error) {
	p := principalFromContext(ctx)
	cleanEnvID := strings.TrimSpace(requestedEnvID)
	ad, env, err := s.registry.Resolve(ctx, cleanEnvID, filename)
	if err != nil {
		return nil, prover.EnvironmentInfo{}, err
	}
	if p.Authenticated || env.ExecutionPolicy != prover.PolicyUnrestricted {
		return ad, env, nil
	}
	if cleanEnvID != "" {
		return nil, prover.EnvironmentInfo{}, ErrAuthRequired
	}
	// Anonymous public-playground fallback when the server's default environment is unrestricted:
	// pick the first available proof-only environment supporting `filename`.
	spec := prover.LanguageForFilename(filename)
	snap := s.registry.Snapshot(ctx)
	for _, cand := range snap.Environments {
		if !cand.Available || cand.ExecutionPolicy == prover.PolicyUnrestricted {
			continue
		}
		if cand.Language == spec.ID {
			return s.registry.Resolve(ctx, cand.ID, filename)
		}
	}
	return nil, prover.EnvironmentInfo{}, ErrAuthRequired
}

func (s *Server) elaborateSource(ctx context.Context, meta prover.DispatchContext, filename, source string, workspaceFiles map[string]string) (*prover.ProofForest, bool, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, false, err
	}

	spec := prover.LanguageForFilename(filename)
	ext := ".lean"
	if len(spec.Extensions) > 0 {
		ext = spec.Extensions[0]
	}
	clean := spec.Codec.Strip(source)
	sourceHash := prover.ComputeSourceHash(clean)

	finalize := func(forest *prover.ProofForest, env prover.EnvironmentInfo) *prover.ProofForest {
		if forest.EnvironmentID == "" && env.ID != "" && !strings.HasSuffix(env.ID, "-stub") {
			forest.EnvironmentID = env.ID
		}
		if forest.Language == "" {
			if env.Language != "" {
				forest.Language = env.Language
			} else {
				forest.Language = spec.ID
			}
		}
		if forest.FileExt == "" {
			forest.FileExt = ext
		}
		forest.Filename = filename
		forest.Source = clean
		forest.SourceHash = sourceHash
		if forest.EngineMode == "" {
			forest.EngineMode = env.EngineMode
		}
		if forest.EngineVersion == "" {
			forest.EngineVersion = env.EngineVersion
		}
		if forest.LeanVersion == "" && forest.Language == "lean4" && env.EngineVersion != "" {
			forest.LeanVersion = env.EngineVersion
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
		return forest
	}

	ad, env, rErr := s.resolveEnvironmentForPrincipal(ctx, meta.EnvironmentID, filename)
	if rErr != nil {
		if errors.Is(rErr, ErrAuthRequired) {
			return nil, false, rErr
		}
		return finalize(&prover.ProofForest{
			EnvironmentID: meta.EnvironmentID,
			EngineMode:    "no-kernel",
			Diagnostics: []prover.Diagnostic{{
				Line:     1,
				Column:   1,
				Severity: "error",
				Message:  fmt.Sprintf("Selected prover environment %q is not available on this server; choose an active environment in the workspace menu.", meta.EnvironmentID),
			}},
		}, prover.EnvironmentInfo{Language: spec.ID, EngineMode: "no-kernel"}), false, nil
	}

	if _, isStub := ad.(*prover.StubAdapter); isStub {
		f, err := ad.Elaborate(ctx, meta, prover.ElaborateInput{
			AffinityKey: meta.WorkspaceID,
			Filename:    filename,
			Source:      clean,
			Files:       workspaceFiles,
		})
		if err != nil {
			return nil, false, err
		}
		return finalize(f, env), false, nil
	}

	cacheKey := ""
	if s.useCache && s.cache != nil && env.Available && env.ExecutionPolicy != prover.PolicyUnrestricted {
		cacheKey = prover.BuildWorkspaceForestCacheKey(env.ID+":"+env.EngineMode, filename, clean, workspaceFiles)
		if cached := s.cache.Get(cacheKey); cached != nil {
			return cached, true, nil
		}
	}

	release, qErr := s.queue.Acquire(ctx, meta.ActorKey)
	if qErr != nil {
		return nil, false, qErr
	}

	forest, execErr := ad.Elaborate(ctx, meta, prover.ElaborateInput{
		AffinityKey: meta.WorkspaceID,
		Filename:    filename,
		Source:      clean,
		Files:       workspaceFiles,
	})
	release(execErr)

	if execErr != nil {
		if errors.Is(execErr, context.Canceled) || errors.Is(execErr, context.DeadlineExceeded) || prover.IsDispatchRejection(execErr) {
			return nil, false, execErr
		}
		engMode := env.EngineMode
		if engMode == "" || errors.Is(execErr, prover.ErrToolchainNotFound) {
			engMode = "no-kernel"
		}
		return finalize(&prover.ProofForest{
			EngineMode: engMode,
			Diagnostics: []prover.Diagnostic{{
				Line:     1,
				Column:   1,
				Severity: "error",
				Message:  execErr.Error(),
			}},
		}, env), false, nil
	}

	out := finalize(forest, env)
	if cacheKey != "" {
		s.cache.Put(cacheKey, out)
	}
	return out, true, nil
}

func (s *Server) mutateSource(ctx context.Context, meta prover.DispatchContext, req prover.MutateRequest, workspaceFiles map[string]string) (*prover.MutateResponse, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}

	clean := prover.StripEmbeddedLayout(req.Filename, req.Source)
	if strings.TrimSpace(req.SourceHash) != "" {
		if req.SourceHash != prover.ComputeSourceHash(clean) {
			return nil, prover.ErrStaleSourceHash
		}
	}

	ad, env, rErr := s.resolveEnvironmentForPrincipal(ctx, meta.EnvironmentID, req.Filename)
	if rErr != nil {
		return nil, rErr
	}
	if !env.Capabilities.Mutate {
		return nil, fmt.Errorf("%w: %s", prover.ErrMutateUnsupported, env.DisplayName)
	}

	release, qErr := s.queue.Acquire(ctx, meta.ActorKey)
	if qErr != nil {
		return nil, qErr
	}

	req.Source = clean
	res, execErr := ad.Mutate(ctx, meta, prover.MutateInput{
		AffinityKey: meta.WorkspaceID,
		Request:     req,
		Files:       workspaceFiles,
	})
	release(execErr)
	if execErr != nil {
		return nil, execErr
	}
	if res == nil || res.Forest == nil {
		return nil, prover.ErrWorkerUnavailable
	}
	if res.Forest.EnvironmentID == "" && env.ID != "" {
		res.Forest.EnvironmentID = env.ID
	}
	if s.useCache && s.cache != nil && env.Available && env.ExecutionPolicy != prover.PolicyUnrestricted {
		cacheKey := prover.BuildWorkspaceForestCacheKey(env.ID+":"+env.EngineMode, req.Filename, res.Forest.Source, workspaceFiles)
		s.cache.Put(cacheKey, res.Forest)
	}
	return res, nil
}

func (s *Server) handleElaborate(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	var req struct {
		WorkspaceID    string            `json:"workspaceId,omitempty"`
		EnvironmentID  string            `json:"environmentId,omitempty"`
		WorkspaceFiles map[string]string `json:"workspaceFiles,omitempty"`
		Filename       string            `json:"filename"`
		Source         string            `json:"source"`
	}
	if !decodeJSONBody(w, r, &req, "invalid JSON payload") {
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = prover.DefaultLeanFilename
	}
	wsID := strings.TrimSpace(req.WorkspaceID)
	envID := strings.TrimSpace(req.EnvironmentID)
	var wsFiles map[string]string
	isOwnerWritable := false
	var metaEnvID string
	if wsID != "" {
		meta, ok := s.authorizeWorkspaceAccess(w, r.Context(), p, wsID, false)
		if !ok {
			return
		}
		metaEnvID = meta.EnvironmentID
		if envID == "" {
			envID = meta.EnvironmentID
		}
		wsFiles = s.readDiskSources(r.Context(), wsID)
		isOwnerWritable = CanWriteWorkspace(meta, p)
	}
	mergedFiles, mErr := mergePlaygroundOverlaySources(wsFiles, req.WorkspaceFiles, !isOwnerWritable)
	if mErr != nil {
		writeStoreError(w, mErr)
		return
	}
	var diskCachePath, diskCacheSig string
	if isOwnerWritable && wsID != "" && len(req.WorkspaceFiles) == 0 && s.store != nil && strings.TrimSpace(envID) == strings.TrimSpace(metaEnvID) {
		if normPath, nErr := prover.NormalizeSourceWorkspacePath(req.Filename); nErr == nil {
			if diskSrc, exists := wsFiles[normPath]; exists {
				if prover.StripEmbeddedLayout(normPath, req.Source) == diskSrc {
					diskCachePath = normPath
					diskCacheSig = ComputeWorkspaceForestSignature(metaEnvID, normPath, diskSrc, wsFiles)
				}
			}
		}
	}
	forest, cacheable, err := s.elaborateSource(r.Context(), s.dispatchContext(r, wsID, envID), req.Filename, req.Source, mergedFiles)
	if err != nil {
		writeDispatchOrMutateError(w, r, err)
		return
	}
	if cacheable && diskCachePath != "" && forest != nil {
		_ = s.store.WriteCachedWorkspaceForest(r.Context(), wsID, metaEnvID, diskCachePath, diskCacheSig, forest)
	}
	if r.Context().Err() != nil {
		return
	}
	writeJSON(w, http.StatusOK, forest)
}

func (s *Server) handleMutate(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	var req prover.MutateRequest
	if !decodeJSONBody(w, r, &req, "invalid JSON mutation payload") {
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = prover.DefaultLeanFilename
	}
	wsID := strings.TrimSpace(req.WorkspaceID)
	envID := strings.TrimSpace(req.EnvironmentID)
	var wsFiles map[string]string
	shouldPersist := false
	if wsID != "" {
		meta, ok := s.authorizeWorkspaceAccess(w, r.Context(), p, wsID, false)
		if !ok {
			return
		}
		if envID == "" {
			envID = meta.EnvironmentID
		}
		normPath, nErr := prover.NormalizeSourceWorkspacePath(req.Filename)
		if nErr != nil {
			writeError(w, http.StatusBadRequest, nErr.Error())
			return
		}
		req.Filename = normPath
		wsFiles = s.readDiskSources(r.Context(), wsID)
		shouldPersist = CanWriteWorkspace(meta, p)
	}
	mergedFiles, mErr := mergePlaygroundOverlaySources(wsFiles, req.WorkspaceFiles, !shouldPersist)
	if mErr != nil {
		writeStoreError(w, mErr)
		return
	}

	res, err := s.mutateSource(r.Context(), s.dispatchContext(r, wsID, envID), req, mergedFiles)
	if err != nil {
		writeDispatchOrMutateError(w, r, err)
		return
	}

	if r.Context().Err() != nil {
		return
	}

	if shouldPersist && s.store != nil && res.Forest != nil {
		if len(res.UpdatedFiles) > 0 {
			updates := make([]BatchFileUpdate, 0, len(res.UpdatedFiles))
			for pathKey, srcVal := range res.UpdatedFiles {
				updates = append(updates, BatchFileUpdate{
					Path:         pathKey,
					Source:       srcVal,
					UpdateLayout: false,
				})
			}
			if _, _, saveErr := s.store.SaveFiles(r.Context(), wsID, updates, req.Filename, true); saveErr != nil {
				writeStoreError(w, saveErr)
				return
			}
		} else {
			if _, _, saveErr := s.store.SaveSourceOnly(r.Context(), wsID, req.Filename, res.Forest.Source, true); saveErr != nil {
				writeStoreError(w, saveErr)
				return
			}
		}
		res.Persisted = true
		s.syncOwnerDisplay(r.Context(), wsID, p, nil)
		if postMeta, ok, mErr := s.store.GetWorkspaceMeta(r.Context(), wsID); mErr == nil && ok && strings.TrimSpace(envID) == strings.TrimSpace(postMeta.EnvironmentID) {
			postFiles := s.readDiskSources(r.Context(), wsID)
			if diskSrc, exists := postFiles[req.Filename]; exists && prover.StripEmbeddedLayout(req.Filename, res.Forest.Source) == diskSrc {
				sig := ComputeWorkspaceForestSignature(postMeta.EnvironmentID, req.Filename, diskSrc, postFiles)
				_ = s.store.WriteCachedWorkspaceForest(r.Context(), wsID, postMeta.EnvironmentID, req.Filename, sig, res.Forest)
			}
			if normVis, vErr := NormalizeVisibility(postMeta.Visibility); vErr == nil && normVis == VisibilityPublic {
				if postSnap, lErr := s.store.LoadWorkspace(r.Context(), wsID); lErr == nil {
					AnnotateSnapshotForPrincipal(postSnap, p)
					s.warmPublicWorkspaceCache(r, postSnap)
				}
			}
		}
	}

	writeJSON(w, http.StatusOK, res)
}

func (s *Server) handleExport(w http.ResponseWriter, r *http.Request) {
	var req struct {
		Filename string                `json:"filename"`
		Source   string                `json:"source"`
		Mode     string                `json:"mode"` // sidecar | embedded
		Layout   *prover.SidecarLayout `json:"layout"`
	}
	if !decodeJSONBody(w, r, &req, "invalid export payload") {
		return
	}

	baseName := filepath.Base(req.Filename)
	if baseName == "." || baseName == "/" || baseName == "" {
		baseName = "ExportedProof.lean"
	}
	if !prover.HasSupportedExtension(baseName) {
		baseName += ".lean"
	}

	cleanSrc := prover.StripEmbeddedLayout(baseName, req.Source)
	sidecarName := SidecarRelPathForSource(baseName)
	layoutToMarshal := req.Layout
	if layoutToMarshal == nil {
		layoutToMarshal = &prover.SidecarLayout{Version: 1}
	}
	sidecarBytes, _ := json.MarshalIndent(layoutToMarshal, "", "  ")

	outSrc := cleanSrc
	if req.Mode == "embedded" {
		outSrc = prover.EmbedLayoutComment(baseName, cleanSrc, req.Layout)
	}

	writeJSON(w, http.StatusOK, map[string]any{
		"filename":    baseName,
		"sidecarName": sidecarName,
		"leanContent": outSrc,
		"sidecarJson": string(sidecarBytes),
	})
}

func (s *Server) elaborateSnapshotFile(r *http.Request, snap *WorkspaceSnapshot, preferredPath string) *prover.ProofForest {
	if snap == nil || len(snap.Files) == 0 {
		return nil
	}
	var targetEntry *WorkspaceFileEntry
	if preferredPath != "" {
		for i := range snap.Files {
			if snap.Files[i].Path == preferredPath {
				targetEntry = &snap.Files[i]
				break
			}
		}
	}
	if targetEntry == nil {
		for i := range snap.Files {
			if snap.Files[i].Path == snap.ActiveFile {
				targetEntry = &snap.Files[i]
				break
			}
		}
	}
	if targetEntry == nil {
		targetEntry = &snap.Files[0]
		if preferredPath == "" {
			snap.ActiveFile = targetEntry.Path
		}
	}
	wsMap := SourceMapFromEntries(snap.Files)
	cleanSrc := prover.StripEmbeddedLayout(targetEntry.Path, targetEntry.Source)
	var diskSig string
	if snap.CanWrite && s.store != nil && snap.OwnerID != OwnerSystem {
		diskSig = ComputeWorkspaceForestSignature(snap.EnvironmentID, targetEntry.Path, cleanSrc, wsMap)
	}
	forest, cacheable, err := s.elaborateSource(r.Context(), s.dispatchContext(r, snap.ID, snap.EnvironmentID), targetEntry.Path, targetEntry.Source, wsMap)
	if err != nil {
		if !errors.Is(err, context.Canceled) {
			snap.ElaborationSkipped = err.Error()
		}
		return nil
	}
	if cacheable && diskSig != "" && forest != nil {
		_ = s.store.WriteCachedWorkspaceForest(r.Context(), snap.ID, snap.EnvironmentID, targetEntry.Path, diskSig, forest)
	}
	return forest
}

func (s *Server) elaborateActiveSnapshot(r *http.Request, snap *WorkspaceSnapshot) {
	if forest := s.elaborateSnapshotFile(r, snap, ""); forest != nil {
		snap.Forest = forest
	}
}

func (s *Server) warmPublicWorkspaceCache(r *http.Request, snap *WorkspaceSnapshot) {
	if snap == nil || !snap.CanWrite || snap.Visibility != VisibilityPublic || s.store == nil || snap.OwnerID == OwnerSystem {
		return
	}
	limit := len(snap.Files)
	if limit > maxWarmPublicFiles {
		limit = maxWarmPublicFiles
	}
	for i := 0; i < limit; i++ {
		if r.Context().Err() != nil {
			return
		}
		p := snap.Files[i].Path
		if _, ok, _ := s.store.ReadCachedWorkspaceForest(r.Context(), snap.ID, p); ok {
			continue
		}
		_ = s.elaborateSnapshotFile(r, snap, p)
	}
}

func (s *Server) syncOwnerDisplay(ctx context.Context, wsID string, p Principal, snap *WorkspaceSnapshot) {
	if s == nil || s.store == nil || wsID == "" || !p.Authenticated || !p.CanPersist || p.UserID == "" || p.DisplayLabel == "" {
		return
	}
	if snap != nil && !CanWriteWorkspace(snap.WorkspaceMeta, p) {
		return
	}
	if lbl, err := s.store.SyncWorkspaceOwnerDisplay(ctx, wsID, p.UserID, p.DisplayLabel); err == nil && lbl != "" && snap != nil {
		snap.OwnerDisplay = lbl
	}
}

func (s *Server) annotateWriteSnapshot(ctx context.Context, snap *WorkspaceSnapshot, p Principal) {
	if snap == nil {
		return
	}
	s.syncOwnerDisplay(ctx, snap.ID, p, snap)
	AnnotateSnapshotForPrincipal(snap, p)
}

func (s *Server) touchUserRecentWorkspace(ctx context.Context, p Principal, wsID string) {
	if !p.Authenticated || !p.CanPersist || p.UserID == "" || s.store == nil || wsID == "" || wsID == OwnerSystem {
		return
	}
	if meta, ok, err := s.store.GetWorkspaceMeta(ctx, wsID); err == nil && ok && meta.OwnerID == OwnerSystem {
		return
	}
	_, _ = s.store.UpdateUserWorkspacePrefs(ctx, p.UserID, UserWorkspacePrefsUpdate{TouchRecentID: wsID})
}

func (s *Server) acquireUnauthStaticReadSlot(w http.ResponseWriter, r *http.Request) (func(), bool) {
	actorKey := directPeerActor(r).Key
	if s.auth != nil {
		if ak := strings.TrimSpace(s.auth.ResolveActor(r).Key); ak != "" {
			actorKey = ak
		}
	}
	s.unauthReadMu.Lock()
	if s.unauthReadByIP == nil {
		s.unauthReadByIP = make(map[string]int)
	}
	if s.unauthReadTotal >= maxUnauthStaticReadsGlobal || s.unauthReadByIP[actorKey] >= maxUnauthStaticReadsPerIP {
		s.unauthReadMu.Unlock()
		w.Header().Set("Retry-After", "1")
		writeError(w, http.StatusTooManyRequests, "too many concurrent public workspace requests")
		return nil, false
	}
	s.unauthReadTotal++
	s.unauthReadByIP[actorKey]++
	s.unauthReadMu.Unlock()

	return func() {
		s.unauthReadMu.Lock()
		if s.unauthReadTotal > 0 {
			s.unauthReadTotal--
		}
		if cur := s.unauthReadByIP[actorKey]; cur <= 1 {
			delete(s.unauthReadByIP, actorKey)
		} else {
			s.unauthReadByIP[actorKey] = cur - 1
		}
		s.unauthReadMu.Unlock()
	}, true
}

func (s *Server) handleGetUserWorkspacePrefs(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	prefs, err := s.store.GetUserWorkspacePrefs(r.Context(), p.UserID)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	writeJSON(w, http.StatusOK, prefs)
}

func (s *Server) handleUpdateUserWorkspacePrefs(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	var req UserWorkspacePrefsUpdate
	if !decodeJSONBody(w, r, &req, "invalid workspace preferences payload") {
		return
	}
	prefs, err := s.store.UpdateUserWorkspacePrefs(r.Context(), p.UserID, req)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	quickRes, _ := s.store.QueryWorkspaces(r.Context(), p, WorkspaceQueryOptions{Scope: "quick"})
	writeJSON(w, http.StatusOK, struct {
		UserWorkspacePrefs
		Quick *WorkspaceQueryResult `json:"quick,omitempty"`
	}{
		UserWorkspacePrefs: prefs,
		Quick:              quickRes,
	})
}

func (s *Server) handleListWorkspaces(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	q := r.URL.Query()
	limit, _ := strconv.Atoi(strings.TrimSpace(q.Get("limit")))
	offset, _ := strconv.Atoi(strings.TrimSpace(q.Get("offset")))
	res, err := s.store.QueryWorkspaces(r.Context(), p, WorkspaceQueryOptions{
		Scope:  q.Get("scope"),
		Query:  q.Get("q"),
		EnvID:  q.Get("env"),
		Sort:   q.Get("sort"),
		Limit:  limit,
		Offset: offset,
	})
	if err != nil {
		writeStoreError(w, err)
		return
	}
	writeJSON(w, http.StatusOK, res)
}

func (s *Server) handleCreateWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	var req struct {
		Title         string `json:"title"`
		EnvironmentID string `json:"environmentId,omitempty"`
	}
	if !decodeJSONBody(w, r, &req, "invalid JSON payload") {
		return
	}
	envID := strings.TrimSpace(req.EnvironmentID)
	starterPath := "Main.lean"
	starterSrc := defaultStarterLeanSource
	if envID != "" && s.registry != nil {
		if _, envInfo, rErr := s.registry.Resolve(r.Context(), envID, ""); rErr == nil {
			if spec, ok := prover.LanguageByID(envInfo.Language); ok && len(spec.Extensions) > 0 {
				starterPath = "Main" + spec.Extensions[0]
				if spec.StarterSource != "" {
					starterSrc = spec.StarterSource
				}
			}
		}
	}
	snap, err := s.store.CreateWorkspaceWithEnvironment(r.Context(), p.UserID, req.Title, envID, starterPath, starterSrc)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	s.touchUserRecentWorkspace(r.Context(), p, snap.ID)
	s.elaborateActiveSnapshot(r, snap)
	writeJSON(w, http.StatusCreated, snap)
}

func (s *Server) handleForkWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	var req struct {
		Title         string            `json:"title,omitempty"`
		ActiveFile    string            `json:"activeFile,omitempty"`
		EnvironmentID *string           `json:"environmentId,omitempty"`
		Files         []BatchFileUpdate `json:"files,omitempty"`
	}
	if !decodeOptionalJSONBody(w, r, &req, "invalid JSON fork payload") {
		return
	}
	snap, err := s.store.ForkWorkspace(r.Context(), wsID, p.UserID, req.Title, req.ActiveFile, req.Files)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	if req.EnvironmentID != nil {
		if updated, uErr := s.store.UpdateWorkspaceMetaWithEnvironment(r.Context(), snap.ID, "", "", "", req.EnvironmentID); uErr == nil && updated != nil {
			snap = updated
		}
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	s.touchUserRecentWorkspace(r.Context(), p, snap.ID)
	s.elaborateActiveSnapshot(r, snap)
	writeJSON(w, http.StatusCreated, snap)
}

func shouldElaborateWorkspaceQuery(r *http.Request) bool {
	switch strings.ToLower(strings.TrimSpace(r.URL.Query().Get("elaborate"))) {
	case "false", "0", "no", "off":
		return false
	default:
		return true
	}
}

func (s *Server) handleGetWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	snap, err := s.store.LoadWorkspace(r.Context(), wsID)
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
	if len(snap.Files) > 0 && !containsFilePath(snap.Files, snap.ActiveFile) {
		snap.ActiveFile = snap.Files[0].Path
	}
	if r.URL.Query().Get("touchRecent") != "false" {
		s.touchUserRecentWorkspace(r.Context(), p, snap.ID)
	}
	if !p.CanExecute {
		if shouldElaborateWorkspaceQuery(r) && snap.ActiveFile != "" {
			if rawForest, ok, cErr := s.store.ReadCachedWorkspaceForest(r.Context(), wsID, snap.ActiveFile); cErr == nil && ok {
				writeJSON(w, http.StatusOK, struct {
					*WorkspaceSnapshot
					Forest json.RawMessage `json:"forest,omitempty"`
				}{
					WorkspaceSnapshot: snap,
					Forest:            rawForest,
				})
				return
			}
			snap.ElaborationSkipped = "static-readonly"
		}
		writeJSON(w, http.StatusOK, snap)
		return
	}
	if shouldElaborateWorkspaceQuery(r) {
		s.elaborateActiveSnapshot(r, snap)
	}
	if r.Context().Err() != nil {
		return
	}
	writeJSON(w, http.StatusOK, snap)
}

func (s *Server) handleUpdateWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	var req struct {
		Title         string  `json:"title"`
		ActiveFile    string  `json:"activeFile"`
		Visibility    string  `json:"visibility"`
		EnvironmentID *string `json:"environmentId,omitempty"`
		Elaborate     bool    `json:"elaborate,omitempty"`
	}
	if !decodeJSONBody(w, r, &req, "invalid JSON payload") {
		return
	}
	snap, err := s.store.UpdateWorkspaceMetaWithEnvironment(r.Context(), wsID, req.Title, req.ActiveFile, req.Visibility, req.EnvironmentID)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	if req.Elaborate {
		s.elaborateActiveSnapshot(r, snap)
	}
	if snap.Visibility == VisibilityPublic {
		s.warmPublicWorkspaceCache(r, snap)
	}
	writeJSON(w, http.StatusOK, snap)
}

func (s *Server) handleDeleteWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	if err := s.store.DeleteWorkspace(r.Context(), wsID); err != nil {
		writeStoreError(w, err)
		return
	}
	if s.vcsBroker != nil {
		_ = s.vcsBroker.DeleteWorkspaceSecrets(r.Context(), wsID)
	}
	quickRes, err := s.store.QueryWorkspaces(r.Context(), p, WorkspaceQueryOptions{Scope: "quick"})
	if err != nil {
		writeStoreError(w, err)
		return
	}
	writeJSON(w, http.StatusOK, struct {
		Deleted string `json:"deleted"`
		*WorkspaceQueryResult
	}{
		Deleted:              wsID,
		WorkspaceQueryResult: quickRes,
	})
}

func (s *Server) saveBatchAndElaborate(r *http.Request, wsID string, updates []BatchFileUpdate, activeFile string, setActive, elaborate bool) (*WorkspaceSnapshot, []string, *prover.ProofForest, error) {
	p := principalFromContext(r.Context())
	snap, savedPaths, err := s.store.SaveFiles(r.Context(), wsID, updates, activeFile, setActive)
	if err != nil {
		return nil, nil, nil, err
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	var forest *prover.ProofForest
	if elaborate && len(snap.Files) > 0 {
		targetPath := snap.ActiveFile
		if strings.TrimSpace(activeFile) != "" {
			if normTarget, nErr := prover.NormalizeSourceWorkspacePath(activeFile); nErr == nil && containsFilePath(snap.Files, normTarget) {
				targetPath = normTarget
			}
		}
		forest = s.elaborateSnapshotFile(r, snap, targetPath)
	}
	if elaborate && snap.Visibility == VisibilityPublic {
		s.warmPublicWorkspaceCache(r, snap)
	}
	return snap, savedPaths, forest, nil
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
	resp := map[string]any{
		"savedPaths": savedPaths,
		"workspace":  snap,
		"forest":     forest,
	}
	if snap.ElaborationSkipped != "" {
		resp["elaborationSkipped"] = snap.ElaborationSkipped
	}
	writeJSON(w, http.StatusOK, resp)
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
	snap, newPath, err := s.store.RenameEntry(r.Context(), wsID, req.OldPath, req.NewPath)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	s.elaborateActiveSnapshot(r, snap)
	if snap.Visibility == VisibilityPublic {
		s.warmPublicWorkspaceCache(r, snap)
	}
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
	snap, err := s.store.DeleteEntry(r.Context(), wsID, targetPath)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	s.elaborateActiveSnapshot(r, snap)
	if snap.Visibility == VisibilityPublic {
		s.warmPublicWorkspaceCache(r, snap)
	}
	writeJSON(w, http.StatusOK, snap)
}

func readBoundedStream(w http.ResponseWriter, reader io.Reader, badMsg string) ([]byte, bool) {
	data, err := io.ReadAll(io.LimitReader(reader, maxZipTotalBytes+1))
	if err != nil {
		var maxErr *http.MaxBytesError
		if errors.As(err, &maxErr) {
			writeError(w, http.StatusRequestEntityTooLarge, "upload archive exceeds 32 MiB limit")
			return nil, false
		}
		writeError(w, http.StatusBadRequest, badMsg)
		return nil, false
	}
	if len(data) > maxZipTotalBytes {
		writeError(w, http.StatusRequestEntityTooLarge, "upload archive exceeds 32 MiB limit")
		return nil, false
	}
	return data, true
}

func (s *Server) finalizeWorkspaceImport(w http.ResponseWriter, r *http.Request, p Principal, customTitle, cleanTarget, preferredActive string, entries []WorkspaceFileEntry) {
	snap, err := s.store.ImportEntries(r.Context(), p.UserID, customTitle, cleanTarget, entries)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	if cleanTarget == "" && strings.TrimSpace(preferredActive) != "" {
		if updated, uErr := s.store.UpdateWorkspaceMeta(r.Context(), snap.ID, "", preferredActive, ""); uErr == nil && updated != nil {
			snap = updated
		}
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	if cleanTarget == "" {
		s.touchUserRecentWorkspace(r.Context(), p, snap.ID)
	}
	s.elaborateActiveSnapshot(r, snap)
	if snap.Visibility == VisibilityPublic {
		s.warmPublicWorkspaceCache(r, snap)
	}
	writeJSON(w, http.StatusCreated, snap)
}

func (s *Server) handleImportWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	ct := strings.ToLower(r.Header.Get("Content-Type"))
	queryTargetWs := strings.TrimSpace(r.URL.Query().Get("targetWs"))
	targetWs := queryTargetWs
	customTitle := strings.TrimSpace(r.URL.Query().Get("title"))
	if targetWs != "" {
		if _, ok := s.authorizeWorkspaceAccess(w, r.Context(), p, targetWs, true); !ok {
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
			writeStoreError(w, err)
			return
		}
		if customTitle == "" {
			customTitle = suggestedTitle
		}
		s.finalizeWorkspaceImport(w, r, p, customTitle, targetWs, "", entries)
		return
	}

	var req struct {
		Title             string          `json:"title"`
		TargetWorkspaceID string          `json:"targetWorkspaceId,omitempty"`
		ActiveFile        string          `json:"activeFile,omitempty"`
		PreservePaths     bool            `json:"preservePaths,omitempty"`
		Files             []RawUploadFile `json:"files"`
	}
	if !decodeJSONBody(w, r, &req, "invalid JSON import payload") {
		return
	}
	if bodyTarget := strings.TrimSpace(req.TargetWorkspaceID); bodyTarget != "" {
		if bodyTarget != queryTargetWs {
			if _, ok := s.authorizeWorkspaceAccess(w, r.Context(), p, bodyTarget, true); !ok {
				return
			}
		}
		targetWs = bodyTarget
	}
	if req.Title != "" {
		customTitle = req.Title
	}
	suggestedTitle, entries, err := PairRawUploadFilesWithOptions(req.Files, !req.PreservePaths)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	if customTitle == "" {
		customTitle = suggestedTitle
	}
	s.finalizeWorkspaceImport(w, r, p, customTitle, targetWs, req.ActiveFile, entries)
}

func (s *Server) handleExportWorkspaceZip(w http.ResponseWriter, r *http.Request) {
	wsID := r.PathValue("ws")
	mode := r.URL.Query().Get("mode")
	if mode != "embedded" {
		mode = "sidecar"
	}
	snap, err := s.store.LoadWorkspace(r.Context(), wsID)
	if err != nil {
		writeStoreError(w, err)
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

// APIErrorResponse is the JSON wire format for non-2xx API responses, optionally carrying
// a machine-readable `code` and a remediation navigation action (`actionLabel` + `actionUrl`).
type APIErrorResponse struct {
	Error       string `json:"error"`
	Code        string `json:"code,omitempty"`
	ActionLabel string `json:"actionLabel,omitempty"`
	ActionURL   string `json:"actionUrl,omitempty"`
}

func writeJSON(w http.ResponseWriter, status int, payload any) {
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(payload)
}

func writeError(w http.ResponseWriter, status int, msg string) {
	writeJSON(w, status, APIErrorResponse{Error: msg})
}
