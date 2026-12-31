// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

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
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/buildinfo"
	"github.com/mobiusone-org/proof-forest/internal/prover"
	"github.com/mobiusone-org/proof-forest/internal/vcs"
)

const (
	maxJSONRequestBytes           = prover.MaxWorkerRequestBytes // 40 MiB default (scales up with MaxWorkspaceBytes)
	maxImportRequestBytes         = prover.MaxWorkerRequestBytes // 40 MiB default for JSON imports
	defaultImmutableCacheEntries  = 512
	defaultImmutableCacheMaxBytes = 64 << 20 // 64 MiB shared cache for immutable commit / persisted / sample snapshots
	maxUnauthStaticReadsGlobal    = 16
	maxUnauthStaticReadsPerIP     = 4
	maxUnauthGitHubReadsGlobal    = 16
	maxUnauthGitHubReadsPerIP     = 4
	maxWarmPublicFiles            = 12
	defaultWebCSP                 = "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self' data: blob:; font-src 'self'; connect-src 'self'; object-src 'none'; base-uri 'none'; frame-ancestors 'none'; form-action 'self'"
)

// StatusDecoratorFunc optionally decorates `/api/status` responses per request
// (for example, attaching declarative `UIPolicy`, session badges, or environment restrictions).
type StatusDecoratorFunc func(r *http.Request, p Principal, st *StatusResponse)

// EnvironmentRestriction describes why a prover environment is not selectable or executable
// for the current request principal. Returning nil from `EnvironmentPolicyFunc` permits the environment.
type EnvironmentRestriction struct {
	Badge   string // Optional UI badge (e.g. "SIGN IN", "RESTRICTED")
	Message string // Human-readable reason shown in UI and skipped-elaboration notices
	Err     error  // Optional error returned on explicit execution/selection (e.g. *APIError or ErrAuthRequired)
}

// EnvironmentPolicyFunc evaluates per-request prover environment access for `p` on `env`.
// Returning nil permits `env`; returning a non-nil `*EnvironmentRestriction` marks `env` as
// restricted in `/api/status`, excludes it from automatic environment selection, and rejects
// explicit execution or workspace assignment with `Err` (defaulting to `ErrAuthRequired` when
// `!p.Authenticated` or a `403` `*APIError`). `r` may be nil when evaluated outside an HTTP request.
type EnvironmentPolicyFunc func(r *http.Request, p Principal, env prover.EnvironmentInfo) *EnvironmentRestriction

// ServerOption customizes internal Server dependencies (`Store`, `StoreConfig`, `Authenticator`, `prover.Registry`, `vcs.Vault`, or `QueueConfig`).
type ServerOption func(*serverBuildOptions)

type serverBuildOptions struct {
	workspacesDir      *string
	store              Store
	storeCfg           *StoreConfig
	auth               Authenticator
	registry           *prover.Registry
	adapter            prover.Adapter
	enableCache        *bool
	cacheFlushInterval time.Duration
	queueCfg           *QueueConfig
	vcsCfg             *VCSConfig
	vcsVault           vcs.Vault
	githubCfg          *GitHubConfig
	verificationStore  VerificationStore
	uiExtensionURL     string
	sourceURL          string
	statusDecorator    StatusDecoratorFunc
	environmentPolicy  EnvironmentPolicyFunc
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

// WithForestCacheFlushInterval configures the periodic write-behind flush interval for L2 `.forest-cache`
// persistence (default 15s). Buffered entries are coalesced per `(workspaceId, file)` and flushed on `Server.Shutdown`.
func WithForestCacheFlushInterval(d time.Duration) ServerOption {
	return func(o *serverBuildOptions) { o.cacheFlushInterval = d }
}

// WithQueueConfig customizes the API server's centralized `FairQueueScheduler`.
func WithQueueConfig(cfg QueueConfig) ServerOption {
	return func(o *serverBuildOptions) { o.queueCfg = &cfg }
}

// WithUIExtensionURL configures an optional same-origin ES module path exposed in `/api/status` (`uiExtensionUrl`).
func WithUIExtensionURL(rawURL string) ServerOption {
	return func(o *serverBuildOptions) { o.uiExtensionURL = rawURL }
}

// WithSourceURL configures an optional public source-repository URL exposed in `/api/status` (`sourceUrl`)
// so operators of modified network deployments can satisfy AGPL-3.0 Section 13.
func WithSourceURL(rawURL string) ServerOption {
	return func(o *serverBuildOptions) { o.sourceURL = rawURL }
}

// ValidateSourceURL validates an optional `https://` or `http://` source repository URL override.
func ValidateSourceURL(raw string) (string, error) {
	return buildinfo.ValidateSourceURL(raw)
}

// WithStatusDecorator configures an optional per-request callback to decorate `/api/status` responses.
func WithStatusDecorator(fn StatusDecoratorFunc) ServerOption {
	return func(o *serverBuildOptions) { o.statusDecorator = fn }
}

// WithEnvironmentPolicy configures an optional per-request authorization policy for prover environments.
// When unconfigured, `PolicyUnrestricted` environments require an authenticated principal (`!p.Authenticated`
// -> `"SIGN IN"` / `ErrAuthRequired`); unauthenticated requests remain restricted from `PolicyUnrestricted`
// environments even when a custom callback returns nil.
func WithEnvironmentPolicy(fn EnvironmentPolicyFunc) ServerOption {
	return func(o *serverBuildOptions) { o.environmentPolicy = fn }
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

type elabFlight struct {
	done              chan struct{}
	rawJSON           []byte
	forest            *prover.ProofForest
	env               prover.EnvironmentInfo
	cacheable         bool
	err               error
	retryIndividually bool

	// Guarded by `Server.elabFlightMu` so lookup, join, cancel-decrement, and map eviction are atomic.
	waiters   int
	immutable bool
	canceled  bool
	cancel    context.CancelFunc
}

type Server struct {
	store             Store
	auth              Authenticator
	registry          *prover.Registry
	queue             *FairQueueScheduler
	cache             *prover.ForestCache
	immutableCache    *prover.ForestCache
	forestWB          *forestWriteBehind
	useCache          bool
	elabFlightMu      sync.Mutex
	elabFlights       map[string]*elabFlight
	vcsEngine         *vcs.Engine
	vcsBroker         *vcs.CredentialBroker
	github            *githubFetcher
	verificationStore VerificationStore
	uiExtensionURL    string
	sourceURL         string
	statusDecorator   StatusDecoratorFunc
	environmentPolicy EnvironmentPolicyFunc
	allowedHostsMu    sync.RWMutex
	allowedHosts      []string
	registeredRoutes  []apiRouteSpec
	unauthReadSlots   unauthSlotLimiter
	unauthGitHubSlots unauthSlotLimiter

	warmMu     sync.Mutex
	warmCtx    context.Context
	warmCancel context.CancelFunc
	warmWg     sync.WaitGroup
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
	var autoWsStore *WorkspaceStore
	if store == nil {
		wsStore, err := NewWorkspaceStore(examplesFS, workspacesDir, sCfg)
		if err != nil {
			return nil, err
		}
		store = wsStore
		autoWsStore = wsStore
	}
	effectiveWsDir := strings.TrimSpace(workspacesDir)
	if effectiveWsDir == "" {
		if rooter, ok := store.(interface{ RootDir() string }); ok {
			effectiveWsDir = rooter.RootDir()
		}
	}

	reg := cfg.registry
	useCache := true
	if reg == nil {
		reg = prover.NewRegistry()
		if cfg.adapter != nil {
			reg.RegisterLocalAdapter(cfg.adapter)
		}
	}
	if cfg.enableCache != nil {
		useCache = *cfg.enableCache
	}

	effectiveVCSCfg := cfg.vcsCfg
	if sCfg.MaxWorkspaceBytes != 0 || sCfg.MaxFilesPerWorkspace != 0 {
		var mergedVCS VCSConfig
		if effectiveVCSCfg != nil {
			mergedVCS = *effectiveVCSCfg
		}
		if mergedVCS.MaxGitProofSourceBytes == 0 && sCfg.MaxWorkspaceBytes != 0 {
			mergedVCS.MaxGitProofSourceBytes = sCfg.MaxWorkspaceBytes
		}
		if mergedVCS.MaxGitProofFiles == 0 && sCfg.MaxFilesPerWorkspace != 0 {
			mergedVCS.MaxGitProofFiles = sCfg.MaxFilesPerWorkspace
		}
		effectiveVCSCfg = &mergedVCS
	}
	vcsEngine, vcsBroker, vErr := initServerVCS(effectiveWsDir, auth.Mode(), sCfg.ReadOnlyDisk, effectiveVCSCfg, cfg.vcsVault, reg)
	if vErr != nil {
		if autoWsStore != nil {
			_ = autoWsStore.Close()
		}
		return nil, vErr
	}

	uiExtURL, uErr := ValidateUIExtensionURL(cfg.uiExtensionURL)
	if uErr != nil {
		if autoWsStore != nil {
			_ = autoWsStore.Close()
		}
		return nil, uErr
	}
	sourceURL, sErr := ValidateSourceURL(cfg.sourceURL)
	if sErr != nil {
		if autoWsStore != nil {
			_ = autoWsStore.Close()
		}
		return nil, sErr
	}

	qCfg := QueueConfig{}
	if cfg.queueCfg != nil {
		qCfg = *cfg.queueCfg
	}
	if qCfg.CapacityFunc == nil {
		qCfg.CapacityFunc = reg.EffectiveCapacity
	}
	queue := NewFairQueueScheduler(qCfg)

	var cache *prover.ForestCache
	var immutableCache *prover.ForestCache
	if useCache {
		cache = prover.NewForestCache(prover.DefaultForestCacheMaxEntries, prover.DefaultForestCacheMaxBytes)
		immutableCache = prover.NewForestCache(defaultImmutableCacheEntries, defaultImmutableCacheMaxBytes)
	}
	flushInterval := cfg.cacheFlushInterval
	if flushInterval <= 0 {
		if envDur := prover.EnvPositiveDuration("PROOF_FOREST_CACHE_FLUSH_INTERVAL"); envDur > 0 {
			flushInterval = envDur
		} else {
			flushInterval = DefaultForestCacheFlushInterval
		}
	}

	warmCtx, warmCancel := context.WithCancel(context.Background())
	return &Server{
		store:             store,
		auth:              auth,
		registry:          reg,
		queue:             queue,
		cache:             cache,
		immutableCache:    immutableCache,
		forestWB:          newForestWriteBehind(store, flushInterval),
		useCache:          useCache,
		elabFlights:       make(map[string]*elabFlight),
		vcsEngine:         vcsEngine,
		vcsBroker:         vcsBroker,
		github:            newGitHubFetcher(cfg.githubCfg),
		verificationStore: cfg.verificationStore,
		uiExtensionURL:    uiExtURL,
		sourceURL:         sourceURL,
		statusDecorator:   cfg.statusDecorator,
		environmentPolicy: cfg.environmentPolicy,
		warmCtx:           warmCtx,
		warmCancel:        warmCancel,
	}, nil
}

// FlushForestCache forces an immediate write-behind flush of all staged L2 `.forest-cache` entries.
func (s *Server) FlushForestCache(ctx context.Context) error {
	if s == nil || s.forestWB == nil {
		return nil
	}
	return s.forestWB.FlushAll(ctx)
}

// Shutdown cancels background cache warmers, flushes all pending write-behind L2 `.forest-cache`
// entries to the backing `Store` within `ctx`, and cleans up any ephemeral workspace storage.
func (s *Server) Shutdown(ctx context.Context) error {
	if s == nil {
		return nil
	}
	s.warmMu.Lock()
	cancel := s.warmCancel
	s.warmMu.Unlock()
	if cancel != nil {
		cancel()
	}

	waitDone := make(chan struct{})
	go func() {
		s.warmWg.Wait()
		close(waitDone)
	}()
	select {
	case <-waitDone:
	case <-ctxDoneOrNever(ctx):
	}

	var firstErr error
	if s.forestWB != nil {
		if err := s.forestWB.Shutdown(ctx); err != nil {
			firstErr = err
		}
	}
	if closer, ok := s.store.(io.Closer); ok && closer != nil {
		if err := closer.Close(); err != nil && firstErr == nil {
			firstErr = err
		}
	}
	return firstErr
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
	if s == nil {
		return
	}
	s.allowedHostsMu.Lock()
	defer s.allowedHostsMu.Unlock()
	for _, rawCSV := range rawCSVs {
		for _, item := range strings.Split(rawCSV, ",") {
			entry := vcs.NormalizeHostPattern(strings.TrimRight(strings.TrimSpace(item), "/"))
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
	return vcs.NormalizeHostPattern(strings.TrimRight(strings.TrimSpace(raw), "/"))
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
	api("GET /api/github/snapshot", PolicyExecute, s.handleGitHubSnapshot)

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
	api("GET /api/workspaces/{ws}/git/head-file", PolicyWorkspaceOwner, s.handleWorkspaceGitHeadFile)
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

type (
	principalContextKey struct{}
	requestContextKey   struct{}
)

func principalFromContext(ctx context.Context) Principal {
	if ctx != nil {
		if p, ok := ctx.Value(principalContextKey{}).(Principal); ok {
			return p
		}
	}
	return localOwnerPrincipal()
}

func requestFromContext(ctx context.Context) *http.Request {
	if ctx != nil {
		if r, ok := ctx.Value(requestContextKey{}).(*http.Request); ok {
			return r
		}
	}
	return nil
}

func cloneRequestMetadata(r *http.Request) *http.Request {
	if r == nil {
		return nil
	}
	var uCopy *url.URL
	if r.URL != nil {
		cp := *r.URL
		uCopy = &cp
	}
	return &http.Request{
		Method:     r.Method,
		URL:        uCopy,
		Proto:      r.Proto,
		ProtoMajor: r.ProtoMajor,
		ProtoMinor: r.ProtoMinor,
		Header:     r.Header.Clone(),
		Host:       r.Host,
		RemoteAddr: r.RemoteAddr,
		RequestURI: r.RequestURI,
		TLS:        r.TLS,
	}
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
			trustedPeer := false
			if checker, ok := s.auth.(interface{ IsTrustedProxyPeer(string) bool }); ok {
				trustedPeer = checker.IsTrustedProxyPeer(r.RemoteAddr)
			}
			if err != nil || !sameOriginRequest(r, trustedPeer, u) {
				writeError(w, http.StatusForbidden, "cross-origin API request rejected")
				return
			}
		}

		p := localOwnerPrincipal()
		if s.auth != nil {
			resolved, aErr := s.auth.ResolvePrincipal(r)
			if aErr != nil {
				var apiErr *APIError
				switch {
				case errors.As(aErr, &apiErr) && apiErr != nil:
					writeStructuredAPIError(w, apiErr)
				case errors.Is(aErr, ErrAuthRequired):
					writeError(w, http.StatusUnauthorized, ErrAuthRequired.Error())
				default:
					writeError(w, http.StatusForbidden, aErr.Error())
				}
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
		maxBytes := s.effectiveMaxRequestBytes(isImport)
		if r.Body != nil && maxBytes > 0 {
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

		reqWithCtx := r.WithContext(context.WithValue(r.Context(), principalContextKey{}, p))
		reqWithCtx = reqWithCtx.WithContext(context.WithValue(reqWithCtx.Context(), requestContextKey{}, reqWithCtx))
		next(w, reqWithCtx)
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

	lookupCtx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
	ips, err := net.DefaultResolver.LookupIPAddr(lookupCtx, host)
	cancel()
	var resolved []net.IP
	ttl := 15 * time.Second
	if err != nil {
		// Cache negative DNS lookups briefly so unreachable worker hostnames do not stall every API request.
		ttl = 3 * time.Second
	} else {
		resolved = make([]net.IP, 0, len(ips))
		for _, ipAddr := range ips {
			resolved = append(resolved, ipAddr.IP)
		}
	}
	workerPeerCacheMu.Lock()
	workerPeerCache[host] = peerCacheEntry{
		ips: resolved,
		exp: time.Now().Add(ttl),
	}
	workerPeerCacheMu.Unlock()
	return resolved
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

func sameOriginRequest(r *http.Request, fromTrustedProxy bool, u *url.URL) bool {
	if r == nil || u == nil || u.Host == "" {
		return false
	}
	oScheme := strings.ToLower(u.Scheme)
	if oScheme != "http" && oScheme != "https" {
		return false
	}
	reqHTTPS := isHTTPSRequest(r, fromTrustedProxy)
	if reqHTTPS && oScheme != "https" {
		return false
	}

	defaultPort := "80"
	if oScheme == "https" {
		defaultPort = "443"
	}
	oHost := strings.ToLower(strings.Trim(u.Hostname(), "[]"))
	oPort := u.Port()
	if oPort == "" {
		oPort = defaultPort
	}

	rHost, rPort := splitNormalizedHostPort(r.Host)
	if oHost == "" || oHost != rHost {
		return false
	}
	if rPort != "" {
		return oPort == rPort
	}
	if fromTrustedProxy {
		if xfh := firstHeaderValueToken(r.Header.Get("X-Forwarded-Host")); xfh != "" {
			xfHost, xfPort := splitNormalizedHostPort(xfh)
			if xfPort == "" {
				xfPort = defaultPort
			}
			if xfHost == oHost && xfPort == oPort {
				return true
			}
		}
		if xfp := firstHeaderValueToken(r.Header.Get("X-Forwarded-Port")); xfp != "" {
			return xfp == oPort
		}
	}
	return oPort == defaultPort
}

func (s *Server) isAllowedRequestHost(rawHost string) bool {
	h, _ := splitNormalizedHostPort(rawHost)
	if h == "" {
		return false
	}
	if isLoopbackHost(h) {
		return true
	}
	s.allowedHostsMu.RLock()
	patterns := append([]string(nil), s.allowedHosts...)
	s.allowedHostsMu.RUnlock()
	return vcs.MatchHostPatterns(h, patterns)
}

// UIPolicy carries optional declarative UI capability flags in `/api/status`.
// Omitted fields default to `true` on the client so unconfigured deployments behave identically.
type UIPolicy struct {
	AllowPrivateVisibility    *bool `json:"allowPrivateVisibility,omitempty"`
	AllowMembersVisibility    *bool `json:"allowMembersVisibility,omitempty"`
	AllowPublicVisibility     *bool `json:"allowPublicVisibility,omitempty"`
	AllowManualGitCredentials *bool `json:"allowManualGitCredentials,omitempty"`
	AllowGitHubSnapshot       *bool `json:"allowGitHubSnapshot,omitempty"`
}

// StatusResponse exposes only UI-visible engine, environment catalog, and session capabilities without
// internal worker URLs, host filesystem paths, CPU architecture, or worker slot counts.
type StatusResponse struct {
	Version              string                   `json:"version,omitempty"`
	Revision             string                   `json:"revision,omitempty"`
	SourceURL            string                   `json:"sourceUrl,omitempty"`
	License              string                   `json:"license,omitempty"`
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
	bi := buildinfo.Current(s.sourceURL)
	st := StatusResponse{
		Version:            bi.Version,
		Revision:           bi.Revision,
		SourceURL:          bi.SourceURL,
		License:            bi.License,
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
		envs, defaultEnvID, primaryMode := s.catalogForPrincipal(r, p, snap)
		st.EngineMode = primaryMode
		st.DefaultEnvironmentID = defaultEnvID
		st.Environments = envs
		leanModeFor := func(policy string) string {
			if policy == prover.PolicyUnrestricted {
				return "full"
			}
			return prover.PolicyProofOnly
		}
		for _, env := range envs {
			if env.Restricted {
				continue
			}
			if env.Language == "lean4" && env.Available {
				st.LeanDetected = true
				if st.LeanVersion == "" {
					st.LeanVersion = env.EngineVersion
				}
				if st.LeanMode == "" {
					st.LeanMode = leanModeFor(env.ExecutionPolicy)
				}
				if st.LeanVersion != "" && st.LeanMode != "" {
					break
				}
			}
		}
		if st.LeanMode == "" && len(envs) > 0 {
			for _, env := range envs {
				if env.Restricted {
					continue
				}
				if env.Language == "lean4" {
					st.LeanMode = leanModeFor(env.ExecutionPolicy)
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
	if p.CanExecute && !s.canOpenGitHubSnapshot(p) {
		f := false
		st.Policy = &UIPolicy{AllowGitHubSnapshot: &f}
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

func (s *Server) resolveEffectiveLeanOptions(ctx context.Context, workspaceID string, fallback []prover.LakeOptionEntry) []prover.LakeOptionEntry {
	wsID := strings.TrimSpace(workspaceID)
	if wsID != "" && s.store != nil {
		if lOptStore, ok := s.store.(interface {
			ReadWorkspaceLakeOptions(context.Context, string) []prover.LakeOptionEntry
		}); ok {
			if diskOpts := lOptStore.ReadWorkspaceLakeOptions(ctx, wsID); len(diskOpts) > 0 {
				return diskOpts
			}
		}
	}
	return prover.SanitizeLakeOptions(fallback)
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

func (s *Server) effectiveWorkspaceLimits() (maxFiles int, maxBytes int64) {
	if s != nil && s.store != nil {
		if limiter, ok := s.store.(interface{ WorkspaceLimits() (int, int64) }); ok {
			return limiter.WorkspaceLimits()
		}
	}
	return maxZipEntries, maxZipTotalBytes
}

func (s *Server) effectiveMaxRequestBytes(isImport bool) int64 {
	_, wsMaxBytes := s.effectiveWorkspaceLimits()
	if wsMaxBytes < 0 {
		return -1
	}
	base := int64(maxJSONRequestBytes)
	if isImport {
		base = int64(maxImportRequestBytes)
	}
	if wLim := prover.GetMaxWorkerRequestBytes(); wLim < 0 {
		return -1
	} else if wLim > base {
		base = wLim
	}
	if scaled := wsMaxBytes + (8 << 20); scaled > base {
		base = scaled
	}
	return base
}

func mergePlaygroundOverlaySources(base, overlay map[string]string, allowOverlay bool, maxFiles int, maxBytes int64) (map[string]string, error) {
	if !allowOverlay || len(overlay) == 0 {
		return base, nil
	}
	if maxFiles > 0 && len(overlay) > maxFiles {
		return nil, fmt.Errorf("%w: too many workspaceFiles entries (max %d)", ErrWorkspaceSizeLimit, maxFiles)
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
		if maxBytes > 0 && overlayBytes > maxBytes {
			return nil, fmt.Errorf("%w: workspaceFiles overlay exceeds %s limit", ErrWorkspaceSizeLimit, formatByteLimitLabel(maxBytes))
		}
		merged[normPath] = clean
	}
	return merged, nil
}

type resolvedEnvironmentRestriction struct {
	Badge           string
	Message         string
	Err             error
	OverrideBadge   bool
	OverrideMessage bool
}

func (s *Server) evaluateEnvironmentPolicy(r *http.Request, p Principal, env prover.EnvironmentInfo) *resolvedEnvironmentRestriction {
	var raw *EnvironmentRestriction
	fromCustom := false
	if s != nil && s.environmentPolicy != nil {
		raw = s.environmentPolicy(r, p, env)
		fromCustom = raw != nil
	}
	if raw == nil && !p.Authenticated && env.ExecutionPolicy == prover.PolicyUnrestricted {
		raw = &EnvironmentRestriction{
			Badge:   "SIGN IN",
			Message: fmt.Sprintf("Sign in to use %s.", env.QualifiedDisplayName()),
			Err:     ErrAuthRequired,
		}
	}
	if raw == nil && env.Restricted {
		raw = &EnvironmentRestriction{
			Badge:   env.RestrictionBadge,
			Message: env.RestrictionMessage,
		}
	}
	if raw == nil {
		return nil
	}

	rawBadge := strings.TrimSpace(raw.Badge)
	rawMsg := strings.TrimSpace(raw.Message)

	msg := rawMsg
	if msg == "" && raw.Err != nil && !errors.Is(raw.Err, ErrAuthRequired) {
		msg = strings.TrimSpace(raw.Err.Error())
	}
	if msg == "" {
		if !p.Authenticated {
			msg = fmt.Sprintf("Sign in to use %s.", env.QualifiedDisplayName())
		} else {
			msg = fmt.Sprintf("%s is restricted for this session.", env.QualifiedDisplayName())
		}
	}

	badge := rawBadge
	if badge == "" {
		if !p.Authenticated && (raw.Err == nil || errors.Is(raw.Err, ErrAuthRequired)) {
			badge = "SIGN IN"
		} else {
			badge = "RESTRICTED"
		}
	}

	err := raw.Err
	if err == nil {
		if !p.Authenticated {
			err = ErrAuthRequired
		} else {
			err = &APIError{
				Status:  http.StatusForbidden,
				Code:    "environment_restricted",
				Message: msg,
			}
		}
	} else {
		var apiErr *APIError
		if errors.As(err, &apiErr) && apiErr != nil && strings.TrimSpace(apiErr.Message) == "" {
			cpErr := *apiErr
			cpErr.Message = msg
			err = &cpErr
		}
	}

	return &resolvedEnvironmentRestriction{
		Badge:           badge,
		Message:         msg,
		Err:             err,
		OverrideBadge:   fromCustom && rawBadge != "",
		OverrideMessage: fromCustom && rawMsg != "",
	}
}

// catalogForPrincipal evaluates per-principal environment restrictions at most once per environment
// and computes the effective `defaultEnvID` and `primaryMode` among selectable environments.
func (s *Server) catalogForPrincipal(r *http.Request, p Principal, snap prover.RegistrySnapshot) ([]prover.EnvironmentInfo, string, string) {
	envs := snap.Environments
	defaultEnvID := strings.TrimSpace(snap.DefaultEnvID)
	primaryMode := snap.PrimaryMode

	decorated := make([]prover.EnvironmentInfo, 0, len(envs))
	anyRestricted := false
	var defaultEnv *prover.EnvironmentInfo
	for _, env := range envs {
		cp := env
		if res := s.evaluateEnvironmentPolicy(r, p, cp); res != nil {
			cp.Restricted = true
			if res.OverrideBadge || strings.TrimSpace(cp.RestrictionBadge) == "" {
				cp.RestrictionBadge = res.Badge
			}
			if res.OverrideMessage || strings.TrimSpace(cp.RestrictionMessage) == "" {
				cp.RestrictionMessage = res.Message
			}
		}
		if cp.Restricted {
			anyRestricted = true
		}
		decorated = append(decorated, cp)
		if cp.ID == defaultEnvID && !cp.Restricted {
			matched := decorated[len(decorated)-1]
			defaultEnv = &matched
		}
	}
	if !anyRestricted {
		return envs, defaultEnvID, primaryMode
	}

	envs = decorated
	primaryMode = "no-kernel"
	if defaultEnv != nil && defaultEnv.Available {
		primaryMode = defaultEnv.EngineMode
		return envs, defaultEnvID, primaryMode
	}
	if defaultEnv == nil {
		defaultEnvID = ""
	}
	for _, env := range envs {
		if env.Available && !env.Restricted {
			if defaultEnvID == "" {
				defaultEnvID = env.ID
			}
			primaryMode = env.EngineMode
			break
		}
	}
	if defaultEnvID == "" {
		for _, env := range envs {
			if !env.Restricted {
				defaultEnvID = env.ID
				break
			}
		}
	}
	return envs, defaultEnvID, primaryMode
}

func (s *Server) checkExplicitEnvironmentID(ctx context.Context, r *http.Request, p Principal, envID string) *resolvedEnvironmentRestriction {
	cleanID := strings.TrimSpace(envID)
	if cleanID == "" || s == nil || s.registry == nil {
		return nil
	}
	snap := s.registry.Snapshot(ctx)
	for _, env := range snap.Environments {
		if env.ID == cleanID {
			return s.evaluateEnvironmentPolicy(r, p, env)
		}
	}
	return nil
}

func (s *Server) resolveEnvironmentForPrincipal(ctx context.Context, requestedEnvID, filename string) (prover.Adapter, prover.EnvironmentInfo, error) {
	p := principalFromContext(ctx)
	r := requestFromContext(ctx)
	cleanEnvID := strings.TrimSpace(requestedEnvID)
	ad, env, err := s.registry.Resolve(ctx, cleanEnvID, filename)
	if err != nil {
		return nil, prover.EnvironmentInfo{}, err
	}
	res := s.evaluateEnvironmentPolicy(r, p, env)
	if res == nil {
		return ad, env, nil
	}
	if cleanEnvID != "" && env.ID == cleanEnvID {
		return nil, prover.EnvironmentInfo{}, res.Err
	}
	// Default-environment fallback when the server's global default environment (or extension match)
	// is restricted for this principal: pick the first available selectable environment supporting `filename`.
	spec := prover.LanguageForFilename(filename)
	snap := s.registry.Snapshot(ctx)
	for _, cand := range snap.Environments {
		if !cand.Available || cand.Language != spec.ID {
			continue
		}
		if s.evaluateEnvironmentPolicy(r, p, cand) != nil {
			continue
		}
		return s.registry.Resolve(ctx, cand.ID, filename)
	}
	return nil, prover.EnvironmentInfo{}, res.Err
}

func finalizeElaboratedForest(filename, clean, sourceHash string, spec prover.LanguageSpec, env prover.EnvironmentInfo, forest *prover.ProofForest) *prover.ProofForest {
	if forest == nil {
		return nil
	}
	ext := ".lean"
	if len(spec.Extensions) > 0 {
		ext = spec.Extensions[0]
	}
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

func (s *Server) stageL2Forest(wsID, metaEnvID, normPath, cleanSrc string, cleanFiles map[string]string, leanOptions []prover.LakeOptionEntry, env prover.EnvironmentInfo, forest *prover.ProofForest) {
	if s == nil || s.forestWB == nil || wsID == "" || wsID == OwnerSystem || normPath == "" {
		return
	}
	raw, ok := marshalValidatedCacheForest(forest)
	if !ok {
		return
	}
	filesSig := ComputeWorkspaceForestSignature(metaEnvID, normPath, cleanSrc, cleanFiles)
	envSig := ComputeWorkspaceForestEnvSignature(filesSig+formatLeanOptionsCacheTag(leanOptions), env)
	s.forestWB.Stage(wsID, ForestCacheEntry{
		Path:            normPath,
		FilesSignature:  filesSig,
		EnvSignature:    envSig,
		ExecutionPolicy: env.ExecutionPolicy,
		Forest:          raw,
	})
}

func (s *Server) tryReadLiveL2Forest(ctx context.Context, wsID, metaEnvID, normPath, cleanSrc string, cleanFiles map[string]string, leanOptions []prover.LakeOptionEntry, canWrite bool, env prover.EnvironmentInfo) (*prover.ProofForest, bool) {
	if s == nil || !s.useCache || s.forestWB == nil || wsID == "" || wsID == OwnerSystem || !env.Available {
		return nil, false
	}
	// Preserve actor isolation for unrestricted environments: only the workspace owner reuses unrestricted L2 snapshots.
	if env.ExecutionPolicy == prover.PolicyUnrestricted && !canWrite {
		return nil, false
	}
	filesSig := ComputeWorkspaceForestSignature(metaEnvID, normPath, cleanSrc, cleanFiles)
	envSig := ComputeWorkspaceForestEnvSignature(filesSig+formatLeanOptionsCacheTag(leanOptions), env)
	raw, ok, err := s.forestWB.ReadThrough(ctx, wsID, normPath, filesSig, envSig)
	if err != nil || !ok || len(raw) == 0 {
		return nil, false
	}
	var forest prover.ProofForest
	if json.Unmarshal(raw, &forest) != nil {
		return nil, false
	}
	return &forest, true
}

func (s *Server) lookupMemoryForestCache(cacheKey string) *prover.ProofForest {
	if s == nil || !s.useCache || cacheKey == "" {
		return nil
	}
	if s.immutableCache != nil {
		if cached := s.immutableCache.Get(cacheKey); cached != nil {
			return cached
		}
	}
	if s.cache != nil {
		if cached := s.cache.Get(cacheKey); cached != nil {
			return cached
		}
	}
	return nil
}

func (s *Server) storeMemoryForestCache(cacheKey string, forest *prover.ProofForest, immutable bool) {
	if s == nil || !s.useCache || cacheKey == "" || forest == nil {
		return
	}
	if immutable && s.immutableCache != nil {
		s.immutableCache.Put(cacheKey, forest)
		return
	}
	if s.cache != nil {
		s.cache.Put(cacheKey, forest)
	}
}

func (s *Server) storeMemoryForestCacheJSON(cacheKey string, rawJSON []byte, immutable bool) {
	if s == nil || !s.useCache || cacheKey == "" || len(rawJSON) == 0 {
		return
	}
	if immutable && s.immutableCache != nil {
		s.immutableCache.PutJSON(cacheKey, rawJSON)
		return
	}
	if s.cache != nil {
		s.cache.PutJSON(cacheKey, rawJSON)
	}
}

func cloneForestPayload(rawJSON []byte, fallback *prover.ProofForest) *prover.ProofForest {
	if len(rawJSON) > 0 {
		var cp prover.ProofForest
		if json.Unmarshal(rawJSON, &cp) == nil {
			return &cp
		}
	}
	return fallback
}

func (s *Server) elaborateSource(ctx context.Context, meta prover.DispatchContext, filename, source string, workspaceFiles map[string]string) (*prover.ProofForest, prover.EnvironmentInfo, bool, error) {
	return s.elaborateSourceWithOptions(ctx, meta, filename, source, workspaceFiles, nil, false)
}

func (s *Server) elaborateSourceWithHint(ctx context.Context, meta prover.DispatchContext, filename, source string, workspaceFiles map[string]string, immutableHint bool) (*prover.ProofForest, prover.EnvironmentInfo, bool, error) {
	return s.elaborateSourceWithOptions(ctx, meta, filename, source, workspaceFiles, nil, immutableHint)
}

func formatLeanOptionsCacheTag(opts []prover.LakeOptionEntry) string {
	if len(opts) == 0 {
		return ""
	}
	var b strings.Builder
	for _, opt := range opts {
		b.WriteString("|opt:")
		b.WriteString(opt.Name)
		b.WriteByte('=')
		switch {
		case opt.BoolVal != nil:
			b.WriteString(strconv.FormatBool(*opt.BoolVal))
		case opt.NatVal != nil:
			b.WriteString(strconv.FormatUint(*opt.NatVal, 10))
		case opt.StrVal != nil:
			b.WriteString(*opt.StrVal)
		}
	}
	return b.String()
}

func (s *Server) elaborateSourceWithOptions(
	ctx context.Context,
	meta prover.DispatchContext,
	filename, source string,
	workspaceFiles map[string]string,
	leanOptions []prover.LakeOptionEntry,
	immutableHint bool,
) (*prover.ProofForest, prover.EnvironmentInfo, bool, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, prover.EnvironmentInfo{}, false, err
	}

	spec := prover.LanguageForFilename(filename)
	clean := spec.Codec.Strip(source)
	sourceHash := prover.ComputeSourceHash(clean)

	finalize := func(forest *prover.ProofForest, env prover.EnvironmentInfo) *prover.ProofForest {
		return finalizeElaboratedForest(filename, clean, sourceHash, spec, env, forest)
	}

	ad, env, rErr := s.resolveEnvironmentForPrincipal(ctx, meta.EnvironmentID, filename)
	if rErr != nil {
		if !errors.Is(rErr, prover.ErrEnvironmentNotFound) {
			return nil, prover.EnvironmentInfo{}, false, rErr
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
		}, prover.EnvironmentInfo{Language: spec.ID, EngineMode: "no-kernel"}), prover.EnvironmentInfo{}, false, nil
	}

	if _, isStub := ad.(*prover.StubAdapter); isStub {
		f, err := ad.Elaborate(ctx, meta, prover.ElaborateInput{
			AffinityKey: meta.WorkspaceID,
			Filename:    filename,
			Source:      clean,
			Files:       workspaceFiles,
			LeanOptions: leanOptions,
		})
		if err != nil {
			return nil, env, false, err
		}
		return finalize(f, env), env, false, nil
	}

	runDirect := func(runCtx context.Context, storeInCache bool, immutable bool, cacheKey string) (*prover.ProofForest, prover.EnvironmentInfo, bool, error) {
		release, qErr := s.queue.Acquire(runCtx, meta.ActorKey)
		if qErr != nil {
			return nil, env, false, qErr
		}
		forest, execErr := ad.Elaborate(runCtx, meta, prover.ElaborateInput{
			AffinityKey: meta.WorkspaceID,
			Filename:    filename,
			Source:      clean,
			Files:       workspaceFiles,
			LeanOptions: leanOptions,
		})
		release(execErr)
		if execErr != nil {
			if errors.Is(execErr, context.Canceled) || errors.Is(execErr, context.DeadlineExceeded) || prover.IsDispatchRejection(execErr) {
				return nil, env, false, execErr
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
			}, env), env, false, nil
		}
		out := finalize(forest, env)
		if storeInCache && cacheKey != "" {
			s.storeMemoryForestCache(cacheKey, out, immutable)
		}
		return out, env, true, nil
	}

	cacheKey := ""
	if s.useCache && (s.cache != nil || s.immutableCache != nil) && env.Available && env.ExecutionPolicy != prover.PolicyUnrestricted {
		envKey := env.ID + ":" + env.EngineMode + ":" + env.EngineVersion + formatLeanOptionsCacheTag(leanOptions)
		cacheKey = prover.BuildWorkspaceForestCacheKey(envKey, filename, clean, workspaceFiles)
		if cached := s.lookupMemoryForestCache(cacheKey); cached != nil {
			return cached, env, true, nil
		}
	}

	if cacheKey == "" || s.elabFlights == nil {
		return runDirect(ctx, cacheKey != "", immutableHint, cacheKey)
	}

	// Coalesce concurrent cold-cache elaborations for identical content-addressed `proof-only` keys across users.
	s.elabFlightMu.Lock()
	if cached := s.lookupMemoryForestCache(cacheKey); cached != nil {
		s.elabFlightMu.Unlock()
		return cached, env, true, nil
	}
	fl, joined := s.elabFlights[cacheKey]
	if joined && fl.canceled {
		delete(s.elabFlights, cacheKey)
		joined = false
	}
	if joined {
		fl.waiters++
		if immutableHint {
			fl.immutable = true
		}
		s.elabFlightMu.Unlock()
	} else {
		flightCtx, cancel := context.WithCancel(context.WithoutCancel(ctx))
		fl = &elabFlight{
			done:      make(chan struct{}),
			waiters:   1,
			immutable: immutableHint,
			cancel:    cancel,
		}
		s.elabFlights[cacheKey] = fl
		s.elabFlightMu.Unlock()

		go func() {
			defer func() {
				s.elabFlightMu.Lock()
				if s.elabFlights[cacheKey] == fl {
					delete(s.elabFlights, cacheKey)
				}
				s.elabFlightMu.Unlock()
				cancel()
				close(fl.done)
			}()
			forest, resEnv, cacheable, execErr := runDirect(flightCtx, false, false, cacheKey)
			if execErr != nil {
				fl.err = execErr
				fl.env = resEnv
				if errors.Is(execErr, ErrActorCooldown) || errors.Is(execErr, ErrActorQueueLimit) {
					fl.retryIndividually = true
				}
				return
			}
			s.elabFlightMu.Lock()
			useImmutable := fl.immutable
			s.elabFlightMu.Unlock()
			if forest != nil {
				if raw, mErr := json.Marshal(forest); mErr == nil {
					fl.rawJSON = raw
					if cacheable {
						s.storeMemoryForestCacheJSON(cacheKey, raw, useImmutable)
					}
				} else if cacheable {
					s.storeMemoryForestCache(cacheKey, forest, useImmutable)
				}
			}
			fl.forest = forest
			fl.env = resEnv
			fl.cacheable = cacheable
		}()
	}

	select {
	case <-fl.done:
		if fl.err != nil {
			if joined && (fl.retryIndividually || errors.Is(fl.err, context.Canceled)) && ctx.Err() == nil {
				return runDirect(ctx, true, immutableHint, cacheKey)
			}
			return nil, fl.env, false, fl.err
		}
		return cloneForestPayload(fl.rawJSON, fl.forest), fl.env, fl.cacheable, nil
	case <-ctx.Done():
		var cancelFn context.CancelFunc
		s.elabFlightMu.Lock()
		fl.waiters--
		if fl.waiters <= 0 && !fl.canceled {
			fl.canceled = true
			if s.elabFlights[cacheKey] == fl {
				delete(s.elabFlights, cacheKey)
			}
			cancelFn = fl.cancel
		}
		s.elabFlightMu.Unlock()
		if cancelFn != nil {
			cancelFn()
		}
		return nil, env, false, ctx.Err()
	}
}

func (s *Server) mutateSource(ctx context.Context, meta prover.DispatchContext, req prover.MutateRequest, workspaceFiles map[string]string) (*prover.MutateResponse, prover.EnvironmentInfo, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, prover.EnvironmentInfo{}, err
	}

	clean := prover.StripEmbeddedLayout(req.Filename, req.Source)
	if strings.TrimSpace(req.SourceHash) != "" {
		if req.SourceHash != prover.ComputeSourceHash(clean) {
			return nil, prover.EnvironmentInfo{}, prover.ErrStaleSourceHash
		}
	}

	ad, env, rErr := s.resolveEnvironmentForPrincipal(ctx, meta.EnvironmentID, req.Filename)
	if rErr != nil {
		return nil, prover.EnvironmentInfo{}, rErr
	}
	if !env.Capabilities.Mutate {
		return nil, env, fmt.Errorf("%w: %s", prover.ErrMutateUnsupported, env.QualifiedDisplayName())
	}

	release, qErr := s.queue.Acquire(ctx, meta.ActorKey)
	if qErr != nil {
		return nil, env, qErr
	}

	req.Source = clean
	req.LeanOptions = prover.SanitizeLakeOptions(req.LeanOptions)
	res, execErr := ad.Mutate(ctx, meta, prover.MutateInput{
		AffinityKey: meta.WorkspaceID,
		Request:     req,
		Files:       workspaceFiles,
		LeanOptions: req.LeanOptions,
	})
	release(execErr)
	if execErr != nil {
		return nil, env, execErr
	}
	if res == nil || res.Forest == nil {
		return nil, env, prover.ErrWorkerUnavailable
	}
	spec := prover.LanguageForFilename(req.Filename)
	cleanResSrc := spec.Codec.Strip(res.Forest.Source)
	res.Forest = finalizeElaboratedForest(req.Filename, cleanResSrc, prover.ComputeSourceHash(cleanResSrc), spec, env, res.Forest)

	postFiles := workspaceFiles
	if len(res.UpdatedFiles) > 0 {
		postFiles = make(map[string]string, len(workspaceFiles)+len(res.UpdatedFiles))
		for k, v := range workspaceFiles {
			postFiles[k] = v
		}
		for k, v := range res.UpdatedFiles {
			if nk, nErr := prover.NormalizeSourceWorkspacePath(k); nErr == nil {
				postFiles[nk] = prover.StripEmbeddedLayout(nk, v)
			}
		}
	}
	if s.useCache && s.cache != nil && env.Available && env.ExecutionPolicy != prover.PolicyUnrestricted {
		envKey := env.ID + ":" + env.EngineMode + ":" + env.EngineVersion + formatLeanOptionsCacheTag(req.LeanOptions)
		cacheKey := prover.BuildWorkspaceForestCacheKey(envKey, req.Filename, res.Forest.Source, postFiles)
		s.cache.Put(cacheKey, res.Forest)
	}
	return res, env, nil
}

func (s *Server) handleElaborate(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	var req struct {
		WorkspaceID    string                   `json:"workspaceId,omitempty"`
		EnvironmentID  string                   `json:"environmentId,omitempty"`
		WorkspaceFiles map[string]string        `json:"workspaceFiles,omitempty"`
		GitHubOrigin   *GitHubOriginHint        `json:"githubOrigin,omitempty"`
		LeanOptions    []prover.LakeOptionEntry `json:"leanOptions,omitempty"`
		Filename       string                   `json:"filename"`
		Source         string                   `json:"source"`
	}
	if !decodeJSONBody(w, r, &req, "invalid JSON payload") {
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = prover.DefaultLeanFilename
	}
	if normFn, nErr := prover.NormalizeSourceWorkspacePath(req.Filename); nErr == nil {
		req.Filename = normFn
	}
	wsID := strings.TrimSpace(req.WorkspaceID)
	envID := strings.TrimSpace(req.EnvironmentID)
	var wsFiles map[string]string
	isOwnerWritable := false
	canReadWs := false
	var metaEnvID string
	if wsID != "" {
		meta, ok := s.authorizeWorkspaceAccess(w, r.Context(), p, wsID, false)
		if !ok {
			return
		}
		canReadWs = true
		metaEnvID = meta.EnvironmentID
		if envID == "" {
			envID = meta.EnvironmentID
		}
		wsFiles = s.readDiskSources(r.Context(), wsID)
		isOwnerWritable = CanWriteWorkspace(meta, p)
	}
	maxFiles, maxBytes := s.effectiveWorkspaceLimits()
	mergedFiles, mErr := mergePlaygroundOverlaySources(wsFiles, req.WorkspaceFiles, !isOwnerWritable, maxFiles, maxBytes)
	if mErr != nil {
		writeStoreError(w, mErr)
		return
	}
	cleanReqSrc := prover.StripEmbeddedLayout(req.Filename, req.Source)
	if wsID == "" && req.GitHubOrigin != nil && s.verificationStore != nil && s.canOpenGitHubSnapshot(p) {
		reqDigest := computeRequestFilesDigest(req.Filename, cleanReqSrc, mergedFiles)
		reqDigestHex := hex.EncodeToString(reqDigest[:])
		reqSourceHash := prover.ComputeSourceHash(cleanReqSrc)
		if vForest, ok := s.lookupVerifiedOriginElaborate(r.Context(), *req.GitHubOrigin, reqDigestHex, req.Filename, cleanReqSrc, reqSourceHash); ok {
			writeJSON(w, http.StatusOK, vForest)
			return
		}
	}
	effLeanOpts := s.resolveEffectiveLeanOptions(r.Context(), wsID, req.LeanOptions)
	matchesPersistedDisk := canReadWs && wsID != "" && len(req.WorkspaceFiles) == 0 && strings.TrimSpace(envID) == strings.TrimSpace(metaEnvID)
	if matchesPersistedDisk {
		if diskSrc, exists := wsFiles[req.Filename]; !exists || cleanReqSrc != diskSrc {
			matchesPersistedDisk = false
		}
	}
	// For deterministic `proof-only` elaborations matching persisted workspace state, consult L2 cache on L1 miss.
	if matchesPersistedDisk && s.useCache {
		if _, envInfo, rErr := s.resolveEnvironmentForPrincipal(r.Context(), envID, req.Filename); rErr == nil && envInfo.Available && envInfo.ExecutionPolicy != prover.PolicyUnrestricted {
			if l2Forest, ok := s.tryReadLiveL2Forest(r.Context(), wsID, metaEnvID, req.Filename, cleanReqSrc, wsFiles, effLeanOpts, isOwnerWritable, envInfo); ok {
				writeJSON(w, http.StatusOK, l2Forest)
				return
			}
		}
	}

	isImmutableSnapshot := matchesPersistedDisk || s.isKnownImmutableSnapshotFiles(req.Filename, cleanReqSrc, mergedFiles)
	forest, resolvedEnv, cacheable, err := s.elaborateSourceWithOptions(r.Context(), s.dispatchContext(r, wsID, envID), req.Filename, req.Source, mergedFiles, effLeanOpts, isImmutableSnapshot)
	if err != nil {
		writeDispatchOrMutateError(w, r, err)
		return
	}
	if cacheable && isOwnerWritable && matchesPersistedDisk && forest != nil {
		s.stageL2Forest(wsID, metaEnvID, req.Filename, cleanReqSrc, wsFiles, effLeanOpts, resolvedEnv, forest)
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
	} else if normPath, nErr := prover.NormalizeSourceWorkspacePath(req.Filename); nErr == nil {
		req.Filename = normPath
	}
	maxFiles, maxBytes := s.effectiveWorkspaceLimits()
	mergedFiles, mErr := mergePlaygroundOverlaySources(wsFiles, req.WorkspaceFiles, !shouldPersist, maxFiles, maxBytes)
	if mErr != nil {
		writeStoreError(w, mErr)
		return
	}

	req.LeanOptions = s.resolveEffectiveLeanOptions(r.Context(), wsID, req.LeanOptions)
	res, resolvedEnv, err := s.mutateSource(r.Context(), s.dispatchContext(r, wsID, envID), req, mergedFiles)
	if err != nil {
		writeDispatchOrMutateError(w, r, err)
		return
	}

	if r.Context().Err() != nil {
		return
	}

	if shouldPersist && s.store != nil && res.Forest != nil {
		var updates []BatchFileUpdate
		if len(res.UpdatedFiles) > 0 {
			updates = make([]BatchFileUpdate, 0, len(res.UpdatedFiles))
			for pathKey, srcVal := range res.UpdatedFiles {
				updates = append(updates, BatchFileUpdate{
					Path:         pathKey,
					Source:       srcVal,
					UpdateLayout: false,
				})
			}
		} else {
			updates = []BatchFileUpdate{{
				Path:         req.Filename,
				Source:       res.Forest.Source,
				UpdateLayout: false,
			}}
		}
		savedSnap, _, saveErr := s.store.SaveFiles(r.Context(), wsID, updates, req.Filename, true)
		if saveErr != nil {
			writeStoreError(w, saveErr)
			return
		}
		s.forestWB.InvalidateWorkspace(wsID)
		res.Persisted = true
		s.syncOwnerDisplay(r.Context(), wsID, p, savedSnap)
		if savedSnap != nil && strings.TrimSpace(envID) == strings.TrimSpace(savedSnap.EnvironmentID) {
			postFiles := SourceMapFromEntries(savedSnap.Files)
			cleanMutSrc := prover.StripEmbeddedLayout(req.Filename, res.Forest.Source)
			if diskSrc, exists := postFiles[req.Filename]; exists && cleanMutSrc == diskSrc {
				s.stageL2Forest(wsID, savedSnap.EnvironmentID, req.Filename, diskSrc, postFiles, req.LeanOptions, resolvedEnv, res.Forest)
			}
			if normVis, vErr := NormalizeVisibility(savedSnap.Visibility); vErr == nil && normVis == VisibilityPublic {
				s.scheduleAsyncPublicWarmup(r, savedSnap, p)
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

	slashName := strings.ReplaceAll(strings.TrimSpace(req.Filename), "\\", "/")
	baseName := path.Base(slashName)
	if baseName == "." || baseName == "/" || baseName == "" || strings.HasPrefix(baseName, ".") {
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

func (s *Server) elaborateSnapshotFile(r *http.Request, snap *WorkspaceSnapshot, preferredPath string, recordSkipped bool) *prover.ProofForest {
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

	var snapLeanOpts []prover.LakeOptionEntry
	if snap.GitHub != nil {
		snapLeanOpts = snap.GitHub.LeanOptions
	}
	snapLeanOpts = s.resolveEffectiveLeanOptions(r.Context(), snap.ID, snapLeanOpts)

	if _, envInfo, rErr := s.resolveEnvironmentForPrincipal(r.Context(), snap.EnvironmentID, targetEntry.Path); rErr == nil && envInfo.Available {
		if snap.ID != "" && snap.OwnerID != OwnerSystem && s.useCache {
			if cachedForest, ok := s.tryReadLiveL2Forest(r.Context(), snap.ID, snap.EnvironmentID, targetEntry.Path, cleanSrc, wsMap, snapLeanOpts, snap.CanWrite, envInfo); ok {
				return cachedForest
			}
		}
		if recordSkipped {
			leanToolchain := ""
			if snap.GitHub != nil {
				leanToolchain = snap.GitHub.LeanToolchain
			}
			if skipMsg := s.proofOnlySkipReasonForLeanFile(
				r.Context(),
				r,
				principalFromContext(r.Context()),
				envInfo,
				leanToolchain,
				targetEntry.Path,
				cleanSrc,
				wsMap,
			); skipMsg != "" {
				snap.ElaborationSkipped = skipMsg
				return nil
			}
		}
	}

	forest, resolvedEnv, cacheable, err := s.elaborateSourceWithOptions(r.Context(), s.dispatchContext(r, snap.ID, snap.EnvironmentID), targetEntry.Path, targetEntry.Source, wsMap, snapLeanOpts, true)
	if err != nil {
		if !errors.Is(err, context.Canceled) && recordSkipped {
			snap.ElaborationSkipped = err.Error()
		}
		return nil
	}
	if cacheable && snap.CanWrite && snap.ID != "" && snap.OwnerID != OwnerSystem && forest != nil {
		s.stageL2Forest(snap.ID, snap.EnvironmentID, targetEntry.Path, cleanSrc, wsMap, snapLeanOpts, resolvedEnv, forest)
	}
	return forest
}

func (s *Server) elaborateActiveSnapshot(r *http.Request, snap *WorkspaceSnapshot) {
	if forest := s.elaborateSnapshotFile(r, snap, "", true); forest != nil {
		snap.Forest = forest
	}
}

func (s *Server) warmPublicWorkspaceCacheSync(ctx context.Context, actorKey string, p Principal, snap *WorkspaceSnapshot, flushNow bool) {
	if snap == nil || !snap.CanWrite || snap.Visibility != VisibilityPublic || s.forestWB == nil || snap.OwnerID == OwnerSystem {
		return
	}
	wsMap := SourceMapFromEntries(snap.Files)
	limit := len(snap.Files)
	if limit > maxWarmPublicFiles {
		limit = maxWarmPublicFiles
	}
	reqCtx := context.WithValue(ctx, principalContextKey{}, p)
	snapLeanOpts := s.resolveEffectiveLeanOptions(reqCtx, snap.ID, nil)
	for i := 0; i < limit; i++ {
		if reqCtx.Err() != nil {
			return
		}
		f := snap.Files[i]
		cleanSrc := prover.StripEmbeddedLayout(f.Path, f.Source)
		filesSig := ComputeWorkspaceForestSignature(snap.EnvironmentID, f.Path, cleanSrc, wsMap)
		wantEnvSig := ""
		if _, envInfo, rErr := s.resolveEnvironmentForPrincipal(reqCtx, snap.EnvironmentID, f.Path); rErr == nil && envInfo.Available {
			wantEnvSig = ComputeWorkspaceForestEnvSignature(filesSig+formatLeanOptionsCacheTag(snapLeanOpts), envInfo)
		}
		if _, ok, _ := s.forestWB.ReadThrough(reqCtx, snap.ID, f.Path, filesSig, wantEnvSig); ok {
			continue
		}
		dMeta := prover.DispatchContext{
			ActorKey:      actorKey,
			WorkspaceID:   snap.ID,
			EnvironmentID: snap.EnvironmentID,
		}
		forest, resolvedEnv, cacheable, err := s.elaborateSourceWithOptions(reqCtx, dMeta, f.Path, f.Source, wsMap, snapLeanOpts, true)
		if err == nil && cacheable && forest != nil {
			s.stageL2Forest(snap.ID, snap.EnvironmentID, f.Path, cleanSrc, wsMap, snapLeanOpts, resolvedEnv, forest)
		}
	}
	if flushNow {
		_ = s.forestWB.FlushWorkspace(reqCtx, snap.ID)
	}
}

func (s *Server) scheduleAsyncPublicWarmup(r *http.Request, snap *WorkspaceSnapshot, p Principal) {
	if s == nil || snap == nil || !snap.CanWrite || snap.Visibility != VisibilityPublic || s.forestWB == nil || snap.OwnerID == OwnerSystem || len(snap.Files) <= 1 {
		return
	}
	s.warmMu.Lock()
	baseCtx := s.warmCtx
	if baseCtx == nil || baseCtx.Err() != nil {
		s.warmMu.Unlock()
		return
	}
	cp := cloneWorkspaceSnapshot(*snap)
	cp.CanWrite = true
	warmReq := cloneRequestMetadata(r)
	s.warmWg.Add(1)
	s.warmMu.Unlock()

	actorKey := "user:" + p.UserID
	if p.UserID == "" {
		actorKey = "ip:loopback"
	}
	go func() {
		defer s.warmWg.Done()
		warmCtx, cancel := context.WithTimeout(baseCtx, 45*time.Second)
		defer cancel()
		warmCtx = context.WithValue(warmCtx, principalContextKey{}, p)
		if warmReq != nil {
			wr := warmReq.WithContext(warmCtx)
			warmCtx = context.WithValue(warmCtx, requestContextKey{}, wr)
		}
		s.warmPublicWorkspaceCacheSync(warmCtx, actorKey, p, cp, false)
	}()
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

type unauthSlotLimiter struct {
	mu      sync.Mutex
	total   int
	byActor map[string]int
}

func (l *unauthSlotLimiter) tryAcquire(actorKey string, maxGlobal, maxPerActor int) (func(), bool) {
	l.mu.Lock()
	if l.byActor == nil {
		l.byActor = make(map[string]int)
	}
	if l.total >= maxGlobal || l.byActor[actorKey] >= maxPerActor {
		l.mu.Unlock()
		return nil, false
	}
	l.total++
	l.byActor[actorKey]++
	l.mu.Unlock()

	return func() {
		l.mu.Lock()
		if l.total > 0 {
			l.total--
		}
		if cur := l.byActor[actorKey]; cur <= 1 {
			delete(l.byActor, actorKey)
		} else {
			l.byActor[actorKey] = cur - 1
		}
		l.mu.Unlock()
	}, true
}

func (s *Server) resolveUnauthActorKey(r *http.Request) string {
	actorKey := directPeerActor(r).Key
	if s.auth != nil {
		if ak := strings.TrimSpace(s.auth.ResolveActor(r).Key); ak != "" {
			actorKey = ak
		}
	}
	return actorKey
}

func (s *Server) acquireUnauthStaticReadSlot(w http.ResponseWriter, r *http.Request) (func(), bool) {
	release, ok := s.unauthReadSlots.tryAcquire(s.resolveUnauthActorKey(r), maxUnauthStaticReadsGlobal, maxUnauthStaticReadsPerIP)
	if !ok {
		w.Header().Set("Retry-After", "1")
		writeError(w, http.StatusTooManyRequests, "too many concurrent public workspace requests")
		return nil, false
	}
	return release, true
}

func (s *Server) acquireUnauthGitHubSnapshotSlot(w http.ResponseWriter, r *http.Request) (func(), bool) {
	release, ok := s.unauthGitHubSlots.tryAcquire(s.resolveUnauthActorKey(r), maxUnauthGitHubReadsGlobal, maxUnauthGitHubReadsPerIP)
	if !ok {
		writeStructuredAPIError(w, &APIError{
			Status:     http.StatusTooManyRequests,
			Code:       "github_too_many_requests",
			RetryAfter: 1,
			Message:    "too many concurrent public GitHub snapshot requests",
		})
		return nil, false
	}
	return release, true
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
	if res := s.checkExplicitEnvironmentID(r.Context(), r, p, envID); res != nil {
		writeStoreError(w, res.Err)
		return
	}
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
	if req.EnvironmentID != nil {
		if res := s.checkExplicitEnvironmentID(r.Context(), r, p, *req.EnvironmentID); res != nil {
			writeStoreError(w, res.Err)
			return
		}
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
	} else if strings.TrimSpace(snap.EnvironmentID) != "" && s.checkExplicitEnvironmentID(r.Context(), r, p, snap.EnvironmentID) != nil {
		emptyEnv := ""
		if updated, uErr := s.store.UpdateWorkspaceMetaWithEnvironment(r.Context(), snap.ID, "", "", "", &emptyEnv); uErr == nil && updated != nil {
			snap = updated
		} else {
			snap.EnvironmentID = ""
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
		if shouldElaborateWorkspaceQuery(r) && snap.ActiveFile != "" && s.forestWB != nil {
			wsMap := SourceMapFromEntries(snap.Files)
			cleanSrc := prover.StripEmbeddedLayout(snap.ActiveFile, wsMap[snap.ActiveFile])
			filesSig := ComputeWorkspaceForestSignature(snap.EnvironmentID, snap.ActiveFile, cleanSrc, wsMap)
			if rawForest, ok, cErr := s.forestWB.ReadThrough(r.Context(), wsID, snap.ActiveFile, filesSig, ""); cErr == nil && ok {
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
	if req.EnvironmentID != nil {
		if res := s.checkExplicitEnvironmentID(r.Context(), r, p, *req.EnvironmentID); res != nil {
			writeStoreError(w, res.Err)
			return
		}
	}
	snap, err := s.store.UpdateWorkspaceMetaWithEnvironment(r.Context(), wsID, req.Title, req.ActiveFile, req.Visibility, req.EnvironmentID)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	if req.EnvironmentID != nil {
		s.forestWB.InvalidateWorkspace(wsID)
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	if req.Elaborate {
		s.elaborateActiveSnapshot(r, snap)
	}
	if snap.Visibility == VisibilityPublic {
		// When explicitly publishing (`visibility` present in PATCH), warm & flush immediately so static public
		// readers see all files on disk right away; otherwise refresh asynchronously.
		if strings.TrimSpace(req.Visibility) != "" {
			actorKey := s.dispatchContext(r, wsID, snap.EnvironmentID).ActorKey
			s.warmPublicWorkspaceCacheSync(r.Context(), actorKey, p, snap, true)
		} else {
			s.scheduleAsyncPublicWarmup(r, snap, p)
		}
	}
	writeJSON(w, http.StatusOK, snap)
}

func (s *Server) handleDeleteWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	s.forestWB.InvalidateWorkspace(wsID)
	if err := s.store.DeleteWorkspace(r.Context(), wsID); err != nil {
		writeStoreError(w, err)
		return
	}
	s.forestWB.InvalidateWorkspace(wsID)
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
	s.forestWB.InvalidateWorkspace(wsID)
	s.annotateWriteSnapshot(r.Context(), snap, p)
	var forest *prover.ProofForest
	if elaborate && len(snap.Files) > 0 {
		targetPath := snap.ActiveFile
		if strings.TrimSpace(activeFile) != "" {
			if normTarget, nErr := prover.NormalizeSourceWorkspacePath(activeFile); nErr == nil && containsFilePath(snap.Files, normTarget) {
				targetPath = normTarget
			}
		}
		forest = s.elaborateSnapshotFile(r, snap, targetPath, true)
	}
	if elaborate && snap.Visibility == VisibilityPublic {
		// Stage sibling public files into the in-memory write-behind buffer (zero synchronous disk writes per save,
		// instant Read-Your-Own-Writes for static public readers, and zero pollution of `snap.ElaborationSkipped`).
		actorKey := s.dispatchContext(r, wsID, snap.EnvironmentID).ActorKey
		s.warmPublicWorkspaceCacheSync(r.Context(), actorKey, p, snap, false)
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
	s.forestWB.InvalidateWorkspace(wsID)
	s.annotateWriteSnapshot(r.Context(), snap, p)
	s.elaborateActiveSnapshot(r, snap)
	if snap.Visibility == VisibilityPublic {
		s.scheduleAsyncPublicWarmup(r, snap, p)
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
	s.forestWB.InvalidateWorkspace(wsID)
	s.annotateWriteSnapshot(r.Context(), snap, p)
	s.elaborateActiveSnapshot(r, snap)
	if snap.Visibility == VisibilityPublic {
		s.scheduleAsyncPublicWarmup(r, snap, p)
	}
	writeJSON(w, http.StatusOK, snap)
}

func readBoundedStream(w http.ResponseWriter, reader io.Reader, maxBytes int64, badMsg string) ([]byte, bool) {
	if maxBytes == 0 {
		maxBytes = maxZipTotalBytes
	}
	var data []byte
	var err error
	if maxBytes > 0 {
		data, err = io.ReadAll(io.LimitReader(reader, maxBytes+1))
	} else {
		data, err = io.ReadAll(reader)
	}
	if err != nil {
		var maxErr *http.MaxBytesError
		if errors.As(err, &maxErr) {
			limLabel := "configured"
			if maxBytes > 0 {
				limLabel = formatByteLimitLabel(maxBytes)
			}
			writeError(w, http.StatusRequestEntityTooLarge, fmt.Sprintf("upload archive exceeds %s limit", limLabel))
			return nil, false
		}
		writeError(w, http.StatusBadRequest, badMsg)
		return nil, false
	}
	if maxBytes > 0 && int64(len(data)) > maxBytes {
		writeError(w, http.StatusRequestEntityTooLarge, fmt.Sprintf("upload archive exceeds %s limit", formatByteLimitLabel(maxBytes)))
		return nil, false
	}
	return data, true
}

func resolveImportedActivePath(preferred string, entries []WorkspaceFileEntry) string {
	pref := strings.TrimSpace(preferred)
	if pref == "" || len(entries) == 0 {
		return ""
	}
	if norm, err := prover.NormalizeSourceWorkspacePath(pref); err == nil {
		if containsFilePath(entries, norm) {
			return norm
		}
		// Match after root-folder stripping (e.g. `RepoRoot/Sub/A.lean` -> `Sub/A.lean`)
		for _, ent := range entries {
			if strings.HasSuffix(norm, "/"+ent.Path) {
				return ent.Path
			}
		}
	}
	return ""
}

func (s *Server) applyInitialWorkspaceDefaults(
	ctx context.Context,
	p Principal,
	snap *WorkspaceSnapshot,
	preferredActive string,
	explicitEnvID *string,
	leanToolchain string,
	autoSelect bool,
) *WorkspaceSnapshot {
	if snap == nil {
		return nil
	}
	resolvedActive := resolveImportedActivePath(preferredActive, snap.Files)
	envPtr := explicitEnvID
	var autoEnvReason string
	if autoSelect {
		if resolvedActive == "" {
			if bestActive := chooseInitialActiveFile("", snap.Files); bestActive != "" && bestActive != snap.ActiveFile {
				resolvedActive = bestActive
			}
		}
		if envPtr == nil && snap.EnvironmentID == "" {
			effActive := resolvedActive
			if effActive == "" {
				effActive = snap.ActiveFile
			}
			if matchedID, reason := s.matchEnvironmentForWorkspace(ctx, p, leanToolchain, effActive, snap.Files); matchedID != "" {
				envPtr = &matchedID
				autoEnvReason = reason
			}
		}
	}
	if resolvedActive != "" || envPtr != nil {
		if updated, uErr := s.store.UpdateWorkspaceMetaWithEnvironment(ctx, snap.ID, "", resolvedActive, "", envPtr); uErr == nil && updated != nil {
			snap = updated
		}
	}
	snap.AutoEnvironmentReason = autoEnvReason
	return snap
}

func (s *Server) finalizeWorkspaceImport(w http.ResponseWriter, r *http.Request, p Principal, customTitle, cleanTarget, preferredActive string, envID *string, entries []WorkspaceFileEntry) {
	snap, err := s.store.ImportEntries(r.Context(), p.UserID, customTitle, cleanTarget, entries)
	if err != nil {
		writeStoreError(w, err)
		return
	}
	s.forestWB.InvalidateWorkspace(snap.ID)
	snap = s.applyInitialWorkspaceDefaults(r.Context(), p, snap, preferredActive, envID, "", cleanTarget == "")
	s.annotateWriteSnapshot(r.Context(), snap, p)
	if cleanTarget == "" {
		s.touchUserRecentWorkspace(r.Context(), p, snap.ID)
	}
	s.elaborateActiveSnapshot(r, snap)
	if snap.Visibility == VisibilityPublic {
		s.scheduleAsyncPublicWarmup(r, snap, p)
	}
	writeJSON(w, http.StatusCreated, snap)
}

func (s *Server) handleImportWorkspace(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	ct := strings.ToLower(r.Header.Get("Content-Type"))
	queryTargetWs := strings.TrimSpace(r.URL.Query().Get("targetWs"))
	targetWs := queryTargetWs
	customTitle := strings.TrimSpace(r.URL.Query().Get("title"))
	queryEnv := strings.TrimSpace(r.URL.Query().Get("environmentId"))
	var envPtr *string
	if queryEnv != "" {
		envPtr = &queryEnv
	}
	if targetWs != "" {
		if _, ok := s.authorizeWorkspaceAccess(w, r.Context(), p, targetWs, true); !ok {
			return
		}
	}

	if strings.HasPrefix(ct, "application/zip") || strings.HasPrefix(ct, "application/octet-stream") {
		if envPtr != nil {
			if res := s.checkExplicitEnvironmentID(r.Context(), r, p, *envPtr); res != nil {
				writeStoreError(w, res.Err)
				return
			}
		}
		maxFiles, maxBytes := s.effectiveWorkspaceLimits()
		zipBytes, ok := readBoundedStream(w, r.Body, maxBytes, "failed to read zip stream")
		if !ok {
			return
		}
		suggestedTitle, entries, err := ParseZipArchiveWithLimits(zipBytes, maxFiles, maxBytes)
		if err != nil {
			writeStoreError(w, err)
			return
		}
		if customTitle == "" {
			customTitle = suggestedTitle
		}
		s.finalizeWorkspaceImport(w, r, p, customTitle, targetWs, "", envPtr, entries)
		return
	}

	var req struct {
		Title             string          `json:"title"`
		TargetWorkspaceID string          `json:"targetWorkspaceId,omitempty"`
		EnvironmentID     *string         `json:"environmentId,omitempty"`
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
	if req.EnvironmentID != nil {
		envPtr = req.EnvironmentID
	}
	if envPtr != nil {
		if res := s.checkExplicitEnvironmentID(r.Context(), r, p, *envPtr); res != nil {
			writeStoreError(w, res.Err)
			return
		}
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
	s.finalizeWorkspaceImport(w, r, p, customTitle, targetWs, req.ActiveFile, envPtr, entries)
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
