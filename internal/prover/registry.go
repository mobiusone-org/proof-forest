package prover

import (
	"context"
	"fmt"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"time"
)

const (
	registryStatusCacheTTL   = 5 * time.Second
	registryStatusFailureTTL = 1 * time.Second
)

// ParseWorkerURLList splits comma-separated worker URLs, trimming trailing slashes and deduplicating entries.
func ParseWorkerURLList(rawCSV string) []string {
	var out []string
	seen := map[string]bool{}
	for _, part := range strings.Split(rawCSV, ",") {
		u := strings.TrimRight(strings.TrimSpace(part), "/")
		if u != "" && !seen[u] {
			seen[u] = true
			out = append(out, u)
		}
	}
	return out
}

// RegistrySnapshot represents the probed catalog of prover environments and aggregate slot capacity.
type RegistrySnapshot struct {
	Environments   []EnvironmentInfo
	DefaultEnvID   string
	TotalSlots     int
	AnyAvailable   bool
	PrimaryVersion string
	PrimaryMode    string
	PrimaryPolicy  string
}

type resolvedEnvGroup struct {
	info    EnvironmentInfo
	adapter Adapter
	slots   int
}

type registryCacheState struct {
	snap              RegistrySnapshot
	groups            []resolvedEnvGroup
	unreachableURLs   []string
	policyBlockedExts map[string]bool
}

// Registry manages one or more prover environments (either local in-process adapters or remote HTTP worker
// containers discovered via `/v1/info`) and routes workspace requests by `environmentId` or file extension.
type Registry struct {
	mu                  sync.RWMutex
	localAdapters       []Adapter
	remoteURLs          []string
	defaultEnvID        string
	allowUnrestricted   bool
	remoteHTTPTimeout   func() time.Duration
	probeClientOverride func(url string) (WorkerInfoResponse, bool)

	probeMu     sync.Mutex
	cacheMu     sync.Mutex
	cacheEpoch  uint64
	cachedUntil time.Time
	cached      registryCacheState
}

// NewRegistry creates an empty prover Registry.
func NewRegistry() *Registry {
	return &Registry{
		allowUnrestricted: true,
	}
}

// RegisterLocalAdapter registers an in-process prover adapter used when no remote worker URLs are configured
// (or alongside remote workers for languages not covered remotely).
func (r *Registry) RegisterLocalAdapter(ad Adapter) {
	if ad == nil {
		return
	}
	r.mu.Lock()
	r.localAdapters = append(r.localAdapters, ad)
	r.mu.Unlock()
	r.InvalidateCache()
}

// SetRemoteWorkerURLs configures remote HTTP worker endpoints (e.g. from `PROOF_FOREST_WORKERS` / `LEAN_WORKER_URL`).
// Endpoints reporting the same `environment.id` are automatically pooled together with soft affinity and failover;
// endpoints reporting distinct `environment.id`s appear as distinct selectable environments in the catalog.
func (r *Registry) SetRemoteWorkerURLs(rawCSV string) {
	urls := ParseWorkerURLList(rawCSV)
	r.mu.Lock()
	r.remoteURLs = urls
	r.mu.Unlock()
	r.InvalidateCache()
}

// RemoteWorkerURLs returns all currently configured remote worker base URLs.
func (r *Registry) RemoteWorkerURLs() []string {
	r.mu.RLock()
	defer r.mu.RUnlock()
	if len(r.remoteURLs) == 0 {
		return nil
	}
	out := make([]string, len(r.remoteURLs))
	copy(out, r.remoteURLs)
	return out
}

// SetDefaultEnvironmentID configures the preferred default environment ID when a workspace does not specify one.
func (r *Registry) SetDefaultEnvironmentID(envID string) {
	r.mu.Lock()
	r.defaultEnvID = strings.TrimSpace(envID)
	r.mu.Unlock()
	r.InvalidateCache()
}

// SetAllowUnrestricted controls whether workers reporting `executionPolicy: "unrestricted"` are accepted.
func (r *Registry) SetAllowUnrestricted(allow bool) {
	r.mu.Lock()
	r.allowUnrestricted = allow
	r.mu.Unlock()
	r.InvalidateCache()
}

// SetRemoteHTTPTimeoutFunc configures the dynamic HTTP client timeout function for remote worker pools.
func (r *Registry) SetRemoteHTTPTimeoutFunc(fn func() time.Duration) {
	r.mu.Lock()
	r.remoteHTTPTimeout = fn
	r.mu.Unlock()
}

// InvalidateCache forces the next `Snapshot` or `Resolve` call to re-probe configured workers.
func (r *Registry) InvalidateCache() {
	r.cacheMu.Lock()
	r.cacheEpoch++
	r.cachedUntil = time.Time{}
	r.cacheMu.Unlock()
}

// Snapshot returns the cached (or freshly probed and coalesced) environment catalog and aggregate capacity.
func (r *Registry) Snapshot(ctx context.Context) RegistrySnapshot {
	st := r.snapshotState(ctx)
	return st.snap
}

// EffectiveCapacity returns the total detected worker slot count across active environments (minimum 1).
func (r *Registry) EffectiveCapacity() int {
	r.cacheMu.Lock()
	slots := r.cached.snap.TotalSlots
	valid := time.Now().Before(r.cachedUntil)
	r.cacheMu.Unlock()
	if valid && slots > 0 {
		return slots
	}
	snap := r.Snapshot(context.Background())
	if snap.TotalSlots > 0 {
		return snap.TotalSlots
	}
	return 1
}

// EffectiveCapacityForEnvironment returns the worker slot count for a specific resolved environment ID
// (falling back to EffectiveCapacity() when envID is empty or unknown).
func (r *Registry) EffectiveCapacityForEnvironment(envID string) int {
	want := strings.TrimSpace(envID)
	if want == "" {
		return r.EffectiveCapacity()
	}
	st := r.snapshotState(context.Background())
	for _, g := range st.groups {
		if g.info.ID == want && g.slots > 0 {
			return g.slots
		}
	}
	return r.EffectiveCapacity()
}

func cloneRegistryCacheState(st registryCacheState) registryCacheState {
	out := st
	out.groups = append([]resolvedEnvGroup(nil), st.groups...)
	out.unreachableURLs = append([]string(nil), st.unreachableURLs...)
	if len(st.policyBlockedExts) > 0 {
		out.policyBlockedExts = make(map[string]bool, len(st.policyBlockedExts))
		for k, v := range st.policyBlockedExts {
			out.policyBlockedExts[k] = v
		}
	}
	return out
}

func (r *Registry) snapshotState(ctx context.Context) registryCacheState {
	r.cacheMu.Lock()
	if time.Now().Before(r.cachedUntil) {
		st := cloneRegistryCacheState(r.cached)
		r.cacheMu.Unlock()
		return st
	}
	r.cacheMu.Unlock()

	r.mu.RLock()
	hasRemote := len(r.remoteURLs) > 0
	r.mu.RUnlock()

	if !hasRemote {
		return r.buildLocalSnapshot(ctx)
	}

	r.probeMu.Lock()
	defer r.probeMu.Unlock()

	r.mu.RLock()
	remoteURLs := append([]string(nil), r.remoteURLs...)
	locals := append([]Adapter(nil), r.localAdapters...)
	prefDefault := r.defaultEnvID
	allowUnres := r.allowUnrestricted
	timeoutFn := r.remoteHTTPTimeout
	probeFn := r.probeClientOverride
	r.mu.RUnlock()

	if len(remoteURLs) == 0 {
		return r.buildLocalSnapshot(ctx)
	}
	if probeFn == nil {
		probeFn = ProbeWorkerInfo
	}

	r.cacheMu.Lock()
	if time.Now().Before(r.cachedUntil) {
		st := cloneRegistryCacheState(r.cached)
		r.cacheMu.Unlock()
		return st
	}
	epoch := r.cacheEpoch
	r.cacheMu.Unlock()

	type envAccum struct {
		info  EnvironmentInfo
		urls  []string
		slots int
	}
	var order []string
	byID := map[string]*envAccum{}
	var unreachableURLs []string
	policyBlockedExts := map[string]bool{}
	coveredExts := map[string]bool{}
	anyOK := false

	for _, u := range remoteURLs {
		wInfo, ok := probeFn(u)
		if !ok {
			unreachableURLs = append(unreachableURLs, u)
			continue
		}
		env := wInfo.Environment
		if !allowUnres && env.ExecutionPolicy == PolicyUnrestricted {
			for _, ext := range env.Extensions {
				policyBlockedExts[strings.ToLower(strings.TrimSpace(ext))] = true
			}
			continue
		}
		anyOK = true
		slots := wInfo.WorkerSlots
		if slots <= 0 {
			slots = 1
		}
		acc, exists := byID[env.ID]
		if !exists {
			env.Available = true
			acc = &envAccum{info: env}
			byID[env.ID] = acc
			order = append(order, env.ID)
		}
		acc.urls = append(acc.urls, u)
		acc.slots += slots
		for _, ext := range env.Extensions {
			coveredExts[strings.ToLower(strings.TrimSpace(ext))] = true
		}
	}

	var groups []resolvedEnvGroup
	totalSlots := 0
	for _, id := range order {
		acc := byID[id]
		pool := newGuardedRemotePoolAdapter(acc.urls, acc.info, timeoutFn, !allowUnres, probeFn)
		groups = append(groups, resolvedEnvGroup{
			info:    acc.info,
			adapter: pool,
			slots:   acc.slots,
		})
		totalSlots += acc.slots
	}

	// Include local adapters for languages/extensions not covered by any remote worker.
	for _, ad := range locals {
		wInfo := NormalizeLegacyWorkerInfo(ad.Info(ctx))
		env := wInfo.Environment
		if !allowUnres && env.ExecutionPolicy == PolicyUnrestricted {
			for _, ext := range env.Extensions {
				policyBlockedExts[strings.ToLower(strings.TrimSpace(ext))] = true
			}
			continue
		}
		uncovered := len(env.Extensions) == 0
		for _, ext := range env.Extensions {
			if !coveredExts[strings.ToLower(strings.TrimSpace(ext))] {
				uncovered = true
				break
			}
		}
		if !uncovered || byID[env.ID] != nil {
			continue
		}
		env.Available = wInfo.OK
		slots := wInfo.WorkerSlots
		if wInfo.OK {
			anyOK = true
			if slots <= 0 {
				slots = 1
			}
			totalSlots += slots
		}
		groups = append(groups, resolvedEnvGroup{
			info:    env,
			adapter: ad,
			slots:   slots,
		})
	}

	sortResolvedEnvGroups(groups)
	envs := make([]EnvironmentInfo, len(groups))
	for i, g := range groups {
		envs[i] = g.info
	}

	snap := assembleRegistrySnapshot(envs, prefDefault, totalSlots, anyOK)
	ttl := registryStatusFailureTTL
	if anyOK {
		ttl = registryStatusCacheTTL
	}

	st := registryCacheState{
		snap:              snap,
		groups:            groups,
		unreachableURLs:   unreachableURLs,
		policyBlockedExts: policyBlockedExts,
	}
	r.cacheMu.Lock()
	if r.cacheEpoch == epoch {
		r.cached = st
		r.cachedUntil = time.Now().Add(ttl)
	}
	r.cacheMu.Unlock()

	return cloneRegistryCacheState(st)
}

func (r *Registry) buildLocalSnapshot(ctx context.Context) registryCacheState {
	r.cacheMu.Lock()
	epoch := r.cacheEpoch
	r.cacheMu.Unlock()

	r.mu.RLock()
	locals := append([]Adapter(nil), r.localAdapters...)
	prefDefault := r.defaultEnvID
	allowUnres := r.allowUnrestricted
	r.mu.RUnlock()

	var groups []resolvedEnvGroup
	var envs []EnvironmentInfo
	policyBlockedExts := map[string]bool{}
	totalSlots := 0
	anyOK := false

	for _, ad := range locals {
		wInfo := NormalizeLegacyWorkerInfo(ad.Info(ctx))
		env := wInfo.Environment
		if !allowUnres && env.ExecutionPolicy == PolicyUnrestricted {
			for _, ext := range env.Extensions {
				policyBlockedExts[strings.ToLower(strings.TrimSpace(ext))] = true
			}
			continue
		}
		env.Available = wInfo.OK
		slots := wInfo.WorkerSlots
		if wInfo.OK {
			anyOK = true
			if slots <= 0 {
				slots = 1
			}
			totalSlots += slots
		}
		groups = append(groups, resolvedEnvGroup{
			info:    env,
			adapter: ad,
			slots:   slots,
		})
	}
	sortResolvedEnvGroups(groups)
	envs = make([]EnvironmentInfo, len(groups))
	for i, g := range groups {
		envs[i] = g.info
	}

	snap := assembleRegistrySnapshot(envs, prefDefault, totalSlots, anyOK)
	st := registryCacheState{
		snap:              snap,
		groups:            groups,
		policyBlockedExts: policyBlockedExts,
	}
	r.cacheMu.Lock()
	if r.cacheEpoch == epoch {
		r.cached = st
		r.cachedUntil = time.Now().Add(registryStatusFailureTTL)
	}
	r.cacheMu.Unlock()
	return cloneRegistryCacheState(st)
}

func languageCatalogRank(lang string) int {
	switch strings.ToLower(strings.TrimSpace(lang)) {
	case "lean4":
		return 0
	case "rocq":
		return 1
	case "isabelle":
		return 2
	default:
		return 3
	}
}

func parseFirstNumericVersion(s string) []int {
	n := len(s)
	for i := 0; i < n; i++ {
		if s[i] < '0' || s[i] > '9' {
			continue
		}
		j := i
		var segs []int
		for j < n && s[j] >= '0' && s[j] <= '9' {
			val := 0
			for j < n && s[j] >= '0' && s[j] <= '9' {
				val = val*10 + int(s[j]-'0')
				j++
			}
			segs = append(segs, val)
			if j < n && s[j] == '.' && j+1 < n && s[j+1] >= '0' && s[j+1] <= '9' {
				j++
				continue
			}
			break
		}
		if len(segs) >= 2 {
			return segs
		}
		i = j
	}
	return nil
}

func extractEnvVersionSegments(env EnvironmentInfo) []int {
	for _, cand := range []string{env.EngineVersion, env.DisplayName, env.ID} {
		if segs := parseFirstNumericVersion(cand); len(segs) >= 2 {
			return segs
		}
	}
	return nil
}

func compareVersionSegmentsDesc(a, b []int) int {
	if len(a) > 0 && len(b) == 0 {
		return -1
	}
	if len(a) == 0 && len(b) > 0 {
		return 1
	}
	limit := len(a)
	if len(b) > limit {
		limit = len(b)
	}
	for i := 0; i < limit; i++ {
		av, bv := 0, 0
		if i < len(a) {
			av = a[i]
		}
		if i < len(b) {
			bv = b[i]
		}
		if av != bv {
			if av > bv {
				return -1
			}
			return 1
		}
	}
	return 0
}

func envProfileTier(env EnvironmentInfo) int {
	if env.ExecutionPolicy != PolicyUnrestricted {
		return 0
	}
	lowerID := strings.ToLower(env.ID)
	lowerDisp := strings.ToLower(env.DisplayName)
	if strings.Contains(lowerID, "mathlib") || strings.Contains(lowerDisp, "mathlib") {
		return 2
	}
	return 1
}

// sortResolvedEnvGroups orders environments canonically by:
//  1. Language (`lean4`, `rocq`, `isabelle`, ...)
//  2. Semantic version descending (e.g. `4.37.1` variants before `4.36.0` variants)
//  3. Profile tier ascending (`proof-only` -> `full` -> `mathlib`)
func sortResolvedEnvGroups(groups []resolvedEnvGroup) {
	sort.SliceStable(groups, func(i, j int) bool {
		a, b := groups[i].info, groups[j].info
		ra, rb := languageCatalogRank(a.Language), languageCatalogRank(b.Language)
		if ra != rb {
			return ra < rb
		}
		if !strings.EqualFold(a.Language, b.Language) {
			return strings.ToLower(a.Language) < strings.ToLower(b.Language)
		}
		if cmp := compareVersionSegmentsDesc(extractEnvVersionSegments(a), extractEnvVersionSegments(b)); cmp != 0 {
			return cmp < 0
		}
		ta, tb := envProfileTier(a), envProfileTier(b)
		if ta != tb {
			return ta < tb
		}
		return false
	})
}

func assembleRegistrySnapshot(envs []EnvironmentInfo, prefDefault string, totalSlots int, anyOK bool) RegistrySnapshot {
	snap := RegistrySnapshot{
		Environments: envs,
		TotalSlots:   totalSlots,
		AnyAvailable: anyOK,
		PrimaryMode:  "no-kernel",
	}
	if len(envs) == 0 {
		return snap
	}

	chosen := envs[0]
	foundDefault := false
	if prefDefault != "" {
		for _, e := range envs {
			if e.ID == prefDefault {
				chosen = e
				foundDefault = true
				break
			}
		}
	}
	if !foundDefault {
		for _, e := range envs {
			if e.Available && e.ExecutionPolicy != PolicyUnrestricted {
				chosen = e
				foundDefault = true
				break
			}
		}
	}
	if !foundDefault {
		for _, e := range envs {
			if e.ExecutionPolicy != PolicyUnrestricted {
				chosen = e
				break
			}
		}
	}
	snap.DefaultEnvID = chosen.ID
	if chosen.Available {
		snap.PrimaryMode = chosen.EngineMode
		snap.PrimaryVersion = chosen.EngineVersion
		snap.PrimaryPolicy = chosen.ExecutionPolicy
	} else {
		for _, e := range envs {
			if e.Available {
				snap.PrimaryMode = e.EngineMode
				snap.PrimaryVersion = e.EngineVersion
				snap.PrimaryPolicy = e.ExecutionPolicy
				break
			}
		}
	}
	return snap
}

// Resolve selects the appropriate Adapter and EnvironmentInfo for `(envID, filename)`.
//   - If `envID` is non-empty, it resolves that exact environment (returning `ErrEnvironmentNotFound` if absent).
//   - If `envID` is empty, it selects the default registered environment handling `filename`'s extension,
//     or falls back to a `StubAdapter` when no worker is registered for that language.
func (r *Registry) Resolve(ctx context.Context, envID, filename string) (Adapter, EnvironmentInfo, error) {
	st := r.snapshotState(ctx)
	snap, groups := st.snap, st.groups
	wantID := strings.TrimSpace(envID)

	rawExt := strings.ToLower(filepath.Ext(strings.TrimSpace(filename)))

	if wantID != "" {
		for _, g := range groups {
			if g.info.ID == wantID {
				if rawExt == "" || envSupportsExt(g.info, rawExt) {
					return g.adapter, g.info, nil
				}
				// Mixed-language workspace fallback: `wantID` is valid, but `filename` carries a different
				// extension (e.g. `.v` inside a Lean workspace), so fall back to extension-based resolution.
				wantID = ""
				break
			}
		}
		if wantID != "" {
			return nil, EnvironmentInfo{}, fmt.Errorf("%w: %q", ErrEnvironmentNotFound, wantID)
		}
	}

	ext := rawExt
	if ext == "" {
		ext = ".lean"
	}

	// Prefer configured default environment when it supports `ext`
	if snap.DefaultEnvID != "" {
		for _, g := range groups {
			if g.info.ID == snap.DefaultEnvID && envSupportsExt(g.info, ext) {
				return g.adapter, g.info, nil
			}
		}
	}

	for _, g := range groups {
		if envSupportsExt(g.info, ext) {
			return g.adapter, g.info, nil
		}
	}

	// Fail closed if all configured workers for `ext` were rejected by `allowUnrestricted == false`
	// and zero unreachable worker URLs remain.
	if st.policyBlockedExts[ext] && len(st.unreachableURLs) == 0 {
		return nil, EnvironmentInfo{}, fmt.Errorf("%w: all configured %s workers require unrestricted execution policy", ErrEnvironmentNotFound, ext)
	}

	// If genuinely unreachable remote workers remain (excluding any URLs already rejected for policy),
	// return a policy-guarded remote pool so elaboration surfaces a clean worker error without ever
	// dispatching to an unrestricted worker.
	if len(st.unreachableURLs) > 0 {
		r.mu.RLock()
		timeoutFn := r.remoteHTTPTimeout
		allowUnres := r.allowUnrestricted
		probeFn := r.probeClientOverride
		r.mu.RUnlock()
		spec := LanguageForFilename(filename)
		if rawExt == "" {
			spec = Lean4Spec
		}
		fallbackEnv := EnvironmentInfo{
			ID:              spec.ID + "-remote",
			Language:        spec.ID,
			DisplayName:     spec.DisplayName,
			EngineMode:      "no-kernel",
			Extensions:      append([]string(nil), spec.Extensions...),
			ExecutionPolicy: PolicyProofOnly,
			Available:       false,
		}
		return newGuardedRemotePoolAdapter(st.unreachableURLs, fallbackEnv, timeoutFn, !allowUnres, probeFn), fallbackEnv, nil
	}

	spec := LanguageForFilename(filename)
	stub := NewStubAdapter(spec)
	return stub, stub.Info(ctx).Environment, nil
}

func envSupportsExt(env EnvironmentInfo, ext string) bool {
	for _, cand := range env.Extensions {
		if strings.EqualFold(cand, ext) {
			return true
		}
	}
	return false
}
