package lean

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	_ "embed"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"hash/fnv"
	"io"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

//go:embed extractor/ProofForestExtractor.lean
var embeddedExtractorLean []byte

const (
	proofOnlyWorkerTimeout = 10 * time.Second
	fullModeWorkerTimeout  = 25 * time.Second

	maxAllowedWorkerProcs           = 16
	defaultSubprocessMaxRSSBytes    = 1536 << 20 // 1.5 GiB hard kill limit during elaboration
	defaultSubprocessRecycleRSSByte = 1024 << 20 // 1.0 GiB post-request soft recycle threshold
	defaultSubprocessMaxRequests    = 250
	rssPollInterval                 = 200 * time.Millisecond
)

var (
	// ErrWorkerTimeout indicates a single Lean elaboration exceeded the active worker timeout
	// and the persistent subprocess was terminated so the next call starts clean.
	ErrWorkerTimeout = errors.New("Lean 4 elaboration timed out")

	// ErrWorkerMemoryLimit indicates an extractor subprocess exceeded the configured per-process
	// RSS limit and was terminated to protect sibling worker slots and the host/container.
	ErrWorkerMemoryLimit = errors.New("Lean 4 elaboration exceeded subprocess memory limit")

	// ErrWorkerBusy indicates all persistent worker slots on a `lean-worker` instance are occupied.
	// `lean-worker` returns HTTP 503 immediately so queueing remains centralized in the API server.
	ErrWorkerBusy = errors.New("all Lean 4 worker slots are busy")

	// ErrLeanToolchainNotFound indicates local execution was requested without a local Lean 4 installation.
	ErrLeanToolchainNotFound = errors.New("Lean 4 toolchain not found; install Lean 4 or configure -lean-worker to elaborate proofs.")

	// ErrWorkerUnavailable indicates the Lean 4 worker process or remote endpoint failed unexpectedly.
	ErrWorkerUnavailable = errors.New("Lean 4 worker unavailable")
)

// EnvString returns the trimmed value of environment variable `name`.
func EnvString(name string) string {
	return strings.TrimSpace(os.Getenv(name))
}

// EnvBool parses a boolean environment variable ("1", "true", "yes", "on").
func EnvBool(name string) bool {
	switch strings.ToLower(EnvString(name)) {
	case "1", "true", "yes", "on":
		return true
	default:
		return false
	}
}

// EnvPositiveInt parses a strictly positive integer environment variable, returning 0 if unset or invalid.
func EnvPositiveInt(name string) int {
	if raw := EnvString(name); raw != "" {
		if v, err := strconv.Atoi(raw); err == nil && v > 0 {
			return v
		}
	}
	return 0
}

// EnvPositiveDuration parses a strictly positive time.Duration environment variable, returning 0 if unset or invalid.
func EnvPositiveDuration(name string) time.Duration {
	if raw := EnvString(name); raw != "" {
		if d, err := time.ParseDuration(raw); err == nil && d > 0 {
			return d
		}
	}
	return 0
}

type RuntimeStatus struct {
	EngineMode   string `json:"engineMode"`
	LeanMode     string `json:"leanMode,omitempty"`
	LeanDetected bool   `json:"leanDetected"`
	WorkerActive bool   `json:"workerActive"`
	WorkerSlots  int    `json:"workerSlots,omitempty"`
	BusySlots    int    `json:"busySlots,omitempty"`
	WorkerURL    string `json:"workerUrl,omitempty"`
	LeanPath     string `json:"leanPath,omitempty"`
	LeanVersion  string `json:"leanVersion,omitempty"`
	GoArch       string `json:"goArch"`
}

// DispatchContext carries request-scoped scheduling metadata from the HTTP layer to the worker pool
// without coupling `internal/lean` to `internal/server`.
type DispatchContext struct {
	ActorKey    string
	WorkspaceID string
}

// WorkerDispatcher schedules and executes kernel elaborations with optional queueing, fairness,
// context cancellation while waiting, and workspace soft affinity.
type WorkerDispatcher interface {
	Dispatch(ctx context.Context, meta DispatchContext, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error)
}

// DispatchRejection marks queue-admission or rate-limit errors that must propagate out of
// `Elaborate` / `Mutate` as HTTP status errors rather than in-band kernel diagnostics.
type DispatchRejection interface {
	error
	IsDispatchRejection() bool
}

// IsDispatchRejection reports whether `err` represents a queue-admission, rate-limit, or worker-busy
// rejection caused by load rather than an in-band kernel diagnostic.
func IsDispatchRejection(err error) bool {
	if err == nil {
		return false
	}
	var rej DispatchRejection
	return errors.As(err, &rej) || errors.Is(err, ErrWorkerBusy)
}

type subprocessLimits struct {
	maxRSSBytes     int64
	recycleRSSBytes int64
	maxRequests     int
}

const remoteStatusCacheTTL = 5 * time.Second
const remoteStatusFailureTTL = 1 * time.Second

var (
	configMu                sync.RWMutex
	configuredWorkURLs      []string
	configuredLeanMode      string
	configuredExtractorBin  string
	configuredLeanVersion   string
	configuredWorkerProcs   int
	configuredWorkerTimeout time.Duration
	configuredSubprocLim    subprocessLimits

	remoteProbeMu           sync.Mutex
	statusCacheMu           sync.Mutex
	cachedRemoteEpoch       uint64
	cachedRemoteStatus      RuntimeStatus
	cachedRemoteUntil       time.Time
	lastDetectedRemoteSlots atomic.Int32
	totalWorkerElaborations atomic.Int64

	detectOnce       sync.Once
	cachedLocal      RuntimeStatus
	globalWorkerPool = newWorkerPool()

	processRSSReader = defaultReadProcessRSSBytes

	httpClient = &http.Client{
		Timeout: 65 * time.Second,
	}
	healthClient = &http.Client{
		Timeout: 2 * time.Second,
	}
)

func invalidateRemoteStatusCache() {
	statusCacheMu.Lock()
	cachedRemoteEpoch++
	cachedRemoteUntil = time.Time{}
	statusCacheMu.Unlock()
}

func parseRemoteURLList(raw string) []string {
	var out []string
	seen := map[string]bool{}
	for _, part := range strings.Split(raw, ",") {
		u := strings.TrimRight(strings.TrimSpace(part), "/")
		if u != "" && !seen[u] {
			seen[u] = true
			out = append(out, u)
		}
	}
	return out
}

// SetRemoteWorkerURL configures Proof Forest to delegate Lean 4 elaboration to one or more
// `lean-worker` endpoints over HTTP (comma-separated, e.g. "http://lean-worker:8421").
func SetRemoteWorkerURL(rawURL string) {
	urls := parseRemoteURLList(rawURL)
	configMu.Lock()
	configuredWorkURLs = urls
	configMu.Unlock()
	invalidateRemoteStatusCache()
	if len(urls) == 0 {
		lastDetectedRemoteSlots.Store(0)
	}
}

// GetRemoteWorkerURLs returns all configured remote `lean-worker` base URLs, or nil for local execution.
func GetRemoteWorkerURLs() []string {
	configMu.RLock()
	defer configMu.RUnlock()
	if len(configuredWorkURLs) == 0 {
		return nil
	}
	out := make([]string, len(configuredWorkURLs))
	copy(out, configuredWorkURLs)
	return out
}

// SetWorkerProcs configures the number of persistent Lean extractor subprocesses managed in-process.
func SetWorkerProcs(n int) {
	if n > maxAllowedWorkerProcs {
		n = maxAllowedWorkerProcs
	}
	if n < 0 {
		n = 0
	}
	configMu.Lock()
	configuredWorkerProcs = n
	configMu.Unlock()
	invalidateRemoteStatusCache()
	globalWorkerPool.resize(GetWorkerProcs())
}

// GetWorkerProcs returns the active local subprocess pool size ([1..16]).
func GetWorkerProcs() int {
	configMu.RLock()
	n := configuredWorkerProcs
	configMu.RUnlock()
	if n > 0 {
		return n
	}
	return 1
}

// EffectiveWorkerCapacity returns the expected number of concurrent worker slots across remote
// `lean-worker` endpoints (if configured) or the local subprocess pool.
func EffectiveWorkerCapacity() int {
	urls := GetRemoteWorkerURLs()
	if len(urls) == 0 {
		return GetWorkerProcs()
	}
	if detected := int(lastDetectedRemoteSlots.Load()); detected > 0 {
		return detected
	}
	return len(urls) * GetWorkerProcs()
}

// SetLeanMode configures the process-wide Lean worker mode ("proof-only" | "full").
func SetLeanMode(rawMode string) error {
	norm, err := NormalizeLeanMode(rawMode)
	if err != nil {
		return err
	}
	configMu.Lock()
	configuredLeanMode = norm
	syncHTTPClientTimeoutLocked()
	configMu.Unlock()
	invalidateRemoteStatusCache()
	return nil
}

// GetLeanMode returns the active Lean worker mode, defaulting to "proof-only".
func GetLeanMode() string {
	configMu.RLock()
	m := configuredLeanMode
	configMu.RUnlock()
	if m != "" {
		return m
	}
	return LeanModeProofOnly
}

// SetExtractorBinaryPath configures a precompiled `proof-forest-extractor` binary path
// so the worker starts directly from a read-only native executable without `lean --run` or `/tmp` scripts.
func SetExtractorBinaryPath(binPath string) {
	configMu.Lock()
	configuredExtractorBin = strings.TrimSpace(binPath)
	configMu.Unlock()
	invalidateRemoteStatusCache()
}

func getExtractorBinaryPath() string {
	configMu.RLock()
	p := configuredExtractorBin
	configMu.RUnlock()
	return p
}

// SetLeanVersionFallback sets the display version string used before a precompiled extractor completes handshake.
func SetLeanVersionFallback(ver string) {
	configMu.Lock()
	configuredLeanVersion = strings.TrimSpace(ver)
	configMu.Unlock()
}

func workerTimeoutLocked() time.Duration {
	if configuredWorkerTimeout > 0 {
		return configuredWorkerTimeout
	}
	if configuredLeanMode == LeanModeFull {
		return fullModeWorkerTimeout
	}
	return proofOnlyWorkerTimeout
}

func effectiveRemoteHTTPTimeoutLocked() time.Duration {
	const minClientTimeout = 65 * time.Second
	if need := workerTimeoutLocked() + 10*time.Second; need > minClientTimeout {
		return need
	}
	return minClientTimeout
}

func syncHTTPClientTimeoutLocked() {
	httpClient.Timeout = effectiveRemoteHTTPTimeoutLocked()
}

func effectiveRemoteHTTPTimeout() time.Duration {
	configMu.RLock()
	d := effectiveRemoteHTTPTimeoutLocked()
	configMu.RUnlock()
	return d
}

// RecommendedHTTPWriteTimeout returns the HTTP server WriteTimeout (75s baseline,
// scaling dynamically to workerTimeout + 20s when LEAN_WORKER_TIMEOUT exceeds 60s).
func RecommendedHTTPWriteTimeout() time.Duration {
	const baseWriteTimeout = 75 * time.Second
	if wt := GetWorkerRequestTimeout(); wt > 60*time.Second {
		return wt + 20*time.Second
	}
	return baseWriteTimeout
}

// SetWorkerRequestTimeout configures an explicit per-request elaboration timeout override (`<= 0` uses mode defaults).
func SetWorkerRequestTimeout(d time.Duration) {
	configMu.Lock()
	configuredWorkerTimeout = d
	syncHTTPClientTimeoutLocked()
	configMu.Unlock()
}

// GetWorkerRequestTimeout returns the per-request elaboration timeout for the active mode.
func GetWorkerRequestTimeout() time.Duration {
	configMu.RLock()
	d := workerTimeoutLocked()
	configMu.RUnlock()
	return d
}

// SetSubprocessLimits configures subprocess hard/soft RSS limits and max-requests-before-recycle (`<= 0` uses defaults).
func SetSubprocessLimits(maxRSSBytes, recycleRSSBytes int64, maxReqs int) {
	configMu.Lock()
	configuredSubprocLim = subprocessLimits{
		maxRSSBytes:     maxRSSBytes,
		recycleRSSBytes: recycleRSSBytes,
		maxRequests:     maxReqs,
	}
	configMu.Unlock()
}

// ConfigureWorkerFromEnv applies shared Lean worker runtime settings from environment variables
// (`PROOF_FOREST_EXTRACTOR_BIN`, `LEAN_VERSION`, `LEAN_WORKER_PROCS`, `LEAN_WORKER_TIMEOUT`,
// `LEAN_SUBPROCESS_MAX_RSS_MB`, `LEAN_SUBPROCESS_RECYCLE_RSS_MB`, `LEAN_SUBPROCESS_MAX_REQS`),
// allowing explicit CLI flag overrides for `extractorBin` and `procs`.
func ConfigureWorkerFromEnv(extractorBinOverride string, procsOverride int) {
	extBin := strings.TrimSpace(extractorBinOverride)
	if extBin == "" {
		extBin = EnvString("PROOF_FOREST_EXTRACTOR_BIN")
	}
	SetExtractorBinaryPath(extBin)
	SetLeanVersionFallback(EnvString("LEAN_VERSION"))

	procs := procsOverride
	if procs <= 0 {
		procs = EnvPositiveInt("LEAN_WORKER_PROCS")
	}
	if procs > 0 {
		SetWorkerProcs(procs)
	}

	if d := EnvPositiveDuration("LEAN_WORKER_TIMEOUT"); d > 0 {
		SetWorkerRequestTimeout(d)
	}

	SetSubprocessLimits(
		int64(EnvPositiveInt("LEAN_SUBPROCESS_MAX_RSS_MB"))<<20,
		int64(EnvPositiveInt("LEAN_SUBPROCESS_RECYCLE_RSS_MB"))<<20,
		EnvPositiveInt("LEAN_SUBPROCESS_MAX_REQS"),
	)
}

// setSubprocessLimitsForTest overrides subprocess RSS and recycle thresholds in tests
// and returns a restore function.
func setSubprocessLimitsForTest(maxRSSBytes, recycleRSSBytes int64, maxReqs int, rssFn func(pid int) (int64, bool)) func() {
	configMu.Lock()
	prevLim := configuredSubprocLim
	prevRSS := processRSSReader
	if rssFn != nil {
		processRSSReader = rssFn
	}
	configMu.Unlock()
	SetSubprocessLimits(maxRSSBytes, recycleRSSBytes, maxReqs)
	return func() {
		configMu.Lock()
		configuredSubprocLim = prevLim
		processRSSReader = prevRSS
		configMu.Unlock()
	}
}

func getSubprocessLimits() subprocessLimits {
	configMu.RLock()
	lim := configuredSubprocLim
	configMu.RUnlock()

	if lim.maxRSSBytes <= 0 {
		lim.maxRSSBytes = defaultSubprocessMaxRSSBytes
	}
	if lim.recycleRSSBytes <= 0 {
		lim.recycleRSSBytes = defaultSubprocessRecycleRSSByte
	}
	if lim.maxRequests <= 0 {
		lim.maxRequests = defaultSubprocessMaxRequests
	}
	return lim
}

func defaultReadProcessRSSBytes(pid int) (int64, bool) {
	if pid <= 0 || runtime.GOOS != "linux" {
		return 0, false
	}
	data, err := os.ReadFile(fmt.Sprintf("/proc/%d/statm", pid))
	if err != nil {
		return 0, false
	}
	fields := strings.Fields(string(data))
	if len(fields) < 2 {
		return 0, false
	}
	residentPages, err := strconv.ParseInt(fields[1], 10, 64)
	if err != nil || residentPages <= 0 {
		return 0, false
	}
	return residentPages * int64(os.Getpagesize()), true
}

// NewWorkerHealthResponse projects a local `RuntimeStatus` into the wire `WorkerHealthResponse` served on `/healthz`.
func NewWorkerHealthResponse(st RuntimeStatus) WorkerHealthResponse {
	return WorkerHealthResponse{
		OK:           st.LeanDetected,
		WorkerActive: st.WorkerActive,
		WorkerSlots:  st.WorkerSlots,
		BusySlots:    st.BusySlots,
		LeanVersion:  st.LeanVersion,
		LeanMode:     st.LeanMode,
		EngineMode:   st.EngineMode,
		GoArch:       st.GoArch,
	}
}

// ProbeWorkerHealth queries `<baseURL>/healthz` and returns `(resp, true)` when the worker responds `HTTP 200` with `ok: true`.
func ProbeWorkerHealth(baseURL string) (WorkerHealthResponse, bool) {
	u := strings.TrimRight(strings.TrimSpace(baseURL), "/")
	if u == "" {
		return WorkerHealthResponse{}, false
	}
	resp, err := healthClient.Get(u + "/healthz")
	if err != nil {
		return WorkerHealthResponse{}, false
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return WorkerHealthResponse{}, false
	}
	var body WorkerHealthResponse
	if err := json.NewDecoder(resp.Body).Decode(&body); err != nil || !body.OK {
		return WorkerHealthResponse{}, false
	}
	return body, true
}

// DetectLeanToolchain returns the active backend status, prioritizing configured
// remote `lean-worker` endpoints before checking host-local Lean binaries.
func DetectLeanToolchain() RuntimeStatus {
	configMu.Lock()
	syncHTTPClientTimeoutLocked()
	configMu.Unlock()
	goArch := runtime.GOOS + "/" + runtime.GOARCH

	if workerURLs := GetRemoteWorkerURLs(); len(workerURLs) > 0 {
		joinedURLs := strings.Join(workerURLs, ",")
		statusCacheMu.Lock()
		if time.Now().Before(cachedRemoteUntil) && cachedRemoteStatus.WorkerURL == joinedURLs {
			st := cachedRemoteStatus
			statusCacheMu.Unlock()
			return st
		}
		statusCacheMu.Unlock()

		remoteProbeMu.Lock()
		defer remoteProbeMu.Unlock()

		workerURLs = GetRemoteWorkerURLs()
		if len(workerURLs) == 0 {
			return DetectLocalLeanToolchain()
		}
		joinedURLs = strings.Join(workerURLs, ",")

		statusCacheMu.Lock()
		if time.Now().Before(cachedRemoteUntil) && cachedRemoteStatus.WorkerURL == joinedURLs {
			st := cachedRemoteStatus
			statusCacheMu.Unlock()
			return st
		}
		probeEpoch := cachedRemoteEpoch
		statusCacheMu.Unlock()

		mode := GetLeanMode()
		st := RuntimeStatus{
			EngineMode: EngineModeForLeanMode(mode),
			LeanMode:   mode,
			WorkerURL:  joinedURLs,
			GoArch:     goArch,
		}
		totalSlots := 0
		busySlots := 0
		anyOK := false
		sawFullMode := false
		reportedMode := ""
		reportedEngine := ""
		for _, u := range workerURLs {
			body, ok := ProbeWorkerHealth(u)
			if !ok {
				continue
			}
			anyOK = true
			st.LeanDetected = true
			if body.WorkerActive {
				st.WorkerActive = true
			}
			slots := body.WorkerSlots
			if slots <= 0 {
				slots = 1
			}
			totalSlots += slots
			busySlots += body.BusySlots
			if st.LeanVersion == "" {
				st.LeanVersion = body.LeanVersion
			}
			if body.LeanMode == LeanModeFull || body.EngineMode == EngineModeForLeanMode(LeanModeFull) {
				sawFullMode = true
			} else {
				if body.LeanMode != "" {
					reportedMode = body.LeanMode
				}
				if body.EngineMode != "" {
					reportedEngine = body.EngineMode
				}
			}
		}
		ttl := remoteStatusFailureTTL
		if anyOK {
			st.WorkerSlots = totalSlots
			st.BusySlots = busySlots
			if sawFullMode {
				st.LeanMode = LeanModeFull
				st.EngineMode = EngineModeForLeanMode(LeanModeFull)
			} else {
				if reportedMode != "" {
					st.LeanMode = reportedMode
				}
				if reportedEngine != "" {
					st.EngineMode = reportedEngine
				} else {
					st.EngineMode = EngineModeForLeanMode(st.LeanMode)
				}
			}
			ttl = remoteStatusCacheTTL
		} else {
			st.EngineMode = "no-kernel"
		}
		statusCacheMu.Lock()
		if cachedRemoteEpoch == probeEpoch {
			if anyOK {
				lastDetectedRemoteSlots.Store(int32(totalSlots))
			}
			cachedRemoteStatus = st
			cachedRemoteUntil = time.Now().Add(ttl)
		}
		statusCacheMu.Unlock()
		return st
	}

	return DetectLocalLeanToolchain()
}

// DetectLocalLeanToolchain checks for a configured precompiled extractor binary first,
// then falls back to checking local PATH, Homebrew, and ~/.elan/bin for native Lean 4 binaries.
func DetectLocalLeanToolchain() RuntimeStatus {
	goArch := runtime.GOOS + "/" + runtime.GOARCH
	mode := GetLeanMode()
	globalWorkerPool.resize(GetWorkerProcs())
	active, totalSlots, busySlots, hsVer := globalWorkerPool.statusSnapshot()

	if extBin := getExtractorBinaryPath(); extBin != "" {
		st := RuntimeStatus{
			EngineMode: "no-kernel",
			LeanMode:   mode,
			GoArch:     goArch,
		}
		if info, err := os.Stat(extBin); err == nil && !info.IsDir() {
			ver := hsVer
			if ver == "" {
				configMu.RLock()
				fbVer := configuredLeanVersion
				configMu.RUnlock()
				if fbVer != "" {
					ver = "Lean " + fbVer
				} else {
					ver = "Lean 4"
				}
			}
			st.LeanDetected = true
			st.LeanPath = extBin
			st.LeanVersion = ver
			st.EngineMode = EngineModeForLeanMode(mode)
			st.WorkerActive = active
			st.WorkerSlots = totalSlots
			st.BusySlots = busySlots
		}
		return st
	}

	detectOnce.Do(func() {
		cachedLocal = RuntimeStatus{
			EngineMode: "no-kernel",
			GoArch:     goArch,
		}

		candidates := []string{}
		if p, err := exec.LookPath("lean"); err == nil {
			candidates = append(candidates, p)
		}
		for _, fixed := range []string{"/opt/homebrew/bin/lean", "/usr/local/bin/lean"} {
			if _, err := os.Stat(fixed); err == nil {
				candidates = append(candidates, fixed)
			}
		}
		if home, err := os.UserHomeDir(); err == nil {
			elanLean := filepath.Join(home, ".elan", "bin", "lean")
			if _, err := os.Stat(elanLean); err == nil {
				candidates = append(candidates, elanLean)
			}
		}

		for _, leanBin := range candidates {
			out, err := exec.Command(leanBin, "--version").Output()
			if err == nil {
				line := strings.TrimSpace(strings.Split(string(out), "\n")[0])
				cachedLocal.LeanDetected = true
				cachedLocal.LeanPath = leanBin
				cachedLocal.LeanVersion = line
				break
			}
		}
	})

	st := cachedLocal
	st.GoArch = goArch
	st.LeanMode = mode
	if st.LeanDetected {
		st.EngineMode = EngineModeForLeanMode(mode)
		st.WorkerSlots = totalSlots
		st.BusySlots = busySlots
	}
	st.WorkerActive = active
	return st
}

// WarmupWorker warms up local Lean worker subprocesses only when no remote container worker is configured.
func WarmupWorker() {
	if len(GetRemoteWorkerURLs()) > 0 {
		return
	}
	st := DetectLocalLeanToolchain()
	if !st.LeanDetected {
		return
	}
	go func() {
		_ = globalWorkerPool.warmupAll(st.LeanPath)
	}()
}

// WarmupLocalWorkerSync synchronously boots all configured local Lean 4 InfoTree worker slots (used by cmd/lean-worker).
func WarmupLocalWorkerSync() error {
	st := DetectLocalLeanToolchain()
	if !st.LeanDetected || st.LeanPath == "" {
		return errors.New("local lean binary or precompiled extractor not found")
	}
	return globalWorkerPool.warmupAll(st.LeanPath)
}

// TryElaborateLocal attempts to run elaboration on an idle local worker slot
// with workspace soft affinity, returning `ErrWorkerBusy` immediately if all slots are occupied.
func TryElaborateLocal(affinityKey, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	st := DetectLocalLeanToolchain()
	if !st.LeanDetected || st.LeanPath == "" {
		return nil, errors.New("local lean binary or precompiled extractor not available")
	}
	return globalWorkerPool.tryElaborate(st.LeanPath, affinityKey, filename, cleanSource, res)
}

type defaultBackendDispatcher struct{}

// DefaultWorkerDispatcher returns the direct worker dispatcher that routes elaborations to
// configured remote `lean-worker` endpoints (or the local subprocess pool) with workspace soft affinity.
func DefaultWorkerDispatcher() WorkerDispatcher {
	return defaultBackendDispatcher{}
}

func (defaultBackendDispatcher) Dispatch(ctx context.Context, meta DispatchContext, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}

	if workerURLs := GetRemoteWorkerURLs(); len(workerURLs) > 0 {
		return elaborateViaRemotePool(ctx, workerURLs, meta.WorkspaceID, filename, cleanSource, res)
	}

	rt := DetectLocalLeanToolchain()
	if !rt.LeanDetected || rt.LeanPath == "" {
		return nil, ErrLeanToolchainNotFound
	}
	return globalWorkerPool.elaborateWaitContext(ctx, rt.LeanPath, meta.WorkspaceID, filename, cleanSource, res)
}

func hashAffinityIndex(key string, count int) int {
	if count <= 1 || key == "" {
		return 0
	}
	h := fnv.New32a()
	_, _ = h.Write([]byte(key))
	return int(h.Sum32() % uint32(count))
}

func elaborateViaRemotePool(ctx context.Context, workerURLs []string, affinityKey, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	bodyBytes, err := json.Marshal(WorkerElaborateRequest{
		AffinityKey:   affinityKey,
		Module:        res.MainModule,
		Filename:      filename,
		Source:        cleanSource,
		StdlibImports: res.StdlibImports,
		Deps:          res.Deps,
	})
	if err != nil {
		return nil, err
	}

	startIdx := hashAffinityIndex(affinityKey, len(workerURLs))
	deadline := time.Now().Add(GetWorkerRequestTimeout() + 5*time.Second)

	for {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		var lastErr error
		allBusy := true
		for k := 0; k < len(workerURLs); k++ {
			targetURL := workerURLs[(startIdx+k)%len(workerURLs)]
			forest, callErr := callSingleRemoteWorker(ctx, targetURL, bodyBytes)
			if callErr == nil {
				return forest, nil
			}
			lastErr = callErr
			if !errors.Is(callErr, ErrWorkerBusy) {
				allBusy = false
				return nil, callErr
			}
		}
		if !allBusy || time.Now().After(deadline) {
			return nil, lastErr
		}
		// All remote slots reported HTTP 503 Busy without starting elaboration; wait briefly
		// while still honoring caller cancellation before any worker slot begins executing.
		timer := time.NewTimer(20 * time.Millisecond)
		select {
		case <-ctx.Done():
			timer.Stop()
			return nil, ctx.Err()
		case <-timer.C:
		}
	}
}

func callSingleRemoteWorker(ctx context.Context, workerURL string, bodyBytes []byte) (*ProofForest, error) {
	// Detach request context once dispatched so client HTTP disconnects do not abort an in-flight
	// worker HTTP connection (preserving warm `EnvCache` inside `lean-worker`, bounded by `httpClient.Timeout`).
	reqCtx := context.WithoutCancel(ctx)
	httpReq, err := http.NewRequestWithContext(reqCtx, http.MethodPost, workerURL+"/elaborate", bytes.NewReader(bodyBytes))
	if err != nil {
		return nil, err
	}
	httpReq.Header.Set("Content-Type", "application/json")

	client := &http.Client{
		Transport: httpClient.Transport,
		Timeout:   effectiveRemoteHTTPTimeout(),
	}
	resp, err := client.Do(httpReq)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusServiceUnavailable {
		totalWorkerElaborations.Add(1)
	}

	var env WorkerElaborateResponse
	decodeErr := json.NewDecoder(resp.Body).Decode(&env)

	if resp.StatusCode == http.StatusServiceUnavailable || env.Busy {
		if env.Error != "" {
			return nil, fmt.Errorf("%w: %s", ErrWorkerBusy, env.Error)
		}
		return nil, ErrWorkerBusy
	}
	if resp.StatusCode == http.StatusGatewayTimeout || env.TimedOut {
		if env.Error != "" {
			return nil, fmt.Errorf("%w: %s", ErrWorkerTimeout, env.Error)
		}
		return nil, ErrWorkerTimeout
	}
	if env.MemoryLimit {
		if env.Error != "" {
			return nil, fmt.Errorf("%w: %s", ErrWorkerMemoryLimit, env.Error)
		}
		return nil, ErrWorkerMemoryLimit
	}
	if env.Error != "" {
		return nil, errors.New(env.Error)
	}
	if resp.StatusCode >= http.StatusBadRequest {
		return nil, fmt.Errorf("remote lean-worker returned HTTP %d", resp.StatusCode)
	}
	if decodeErr != nil {
		return nil, decodeErr
	}
	if env.Forest == nil {
		return nil, errors.New("empty forest from remote lean-worker")
	}
	expectedEngine := EngineModeForLeanMode(GetLeanMode())
	if env.Forest.EngineMode == "" {
		env.Forest.EngineMode = expectedEngine
	} else if env.Forest.EngineMode != expectedEngine {
		return nil, fmt.Errorf("remote lean-worker engineMode %q does not match configured mode %q", env.Forest.EngineMode, expectedEngine)
	}
	return env.Forest, nil
}

// workerElaborationCount returns the cumulative number of kernel elaborations executed by
// local worker subprocesses or dispatched to remote `lean-worker` endpoints in this process.
func workerElaborationCount() int64 {
	return totalWorkerElaborations.Load()
}

// dumpSyntaxRegistry invokes the Lean extractor with `--dump-syntax-registry` and returns the
// JSON snapshot of all syntax categories, node kinds, and attributes after `import Std`.
func dumpSyntaxRegistry() ([]byte, error) {
	st := DetectLocalLeanToolchain()
	if !st.LeanDetected || st.LeanPath == "" {
		return nil, errors.New("local Lean toolchain not available for syntax registry dump")
	}
	ctx, cancel := context.WithTimeout(context.Background(), 35*time.Second)
	defer cancel()

	var cmd *exec.Cmd
	if extBin := getExtractorBinaryPath(); extBin != "" {
		cmd = exec.CommandContext(ctx, extBin, "--dump-syntax-registry")
	} else {
		scriptPath, err := ensureVerifiedExtractorScript()
		if err != nil {
			return nil, err
		}
		cmd = exec.CommandContext(ctx, st.LeanPath, "--run", scriptPath, "--dump-syntax-registry")
	}
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		if s := strings.TrimSpace(stderr.String()); s != "" {
			return nil, fmt.Errorf("%w (stderr: %s)", err, s)
		}
		return nil, err
	}
	return bytes.TrimSpace(out), nil
}

// ensureVerifiedExtractorScript guarantees the embedded extractor `.lean` file in `os.TempDir()`
// is a regular non-symlink file whose contents match `sha256(embeddedExtractorLean)` byte-for-byte,
// atomically replacing it whenever missing, modified, or symlinked.
func ensureVerifiedExtractorScript() (string, error) {
	expectedSum := sha256.Sum256(embeddedExtractorLean)
	shortHash := hex.EncodeToString(expectedSum[:6])
	tmpDir := os.TempDir()
	scriptPath := filepath.Join(tmpDir, fmt.Sprintf("proof-forest-extractor-%s.lean", shortHash))

	if info, err := os.Lstat(scriptPath); err == nil {
		if info.Mode().IsRegular() && info.Size() == int64(len(embeddedExtractorLean)) {
			if existing, rErr := os.ReadFile(scriptPath); rErr == nil {
				if sha256.Sum256(existing) == expectedSum {
					return scriptPath, nil
				}
			}
		}
		_ = os.Remove(scriptPath)
	}

	tmpFile, err := os.CreateTemp(tmpDir, ".proof-forest-extractor-tmp-*.lean")
	if err != nil {
		return "", err
	}
	tmpName := tmpFile.Name()
	if _, wErr := tmpFile.Write(embeddedExtractorLean); wErr != nil {
		_ = tmpFile.Close()
		_ = os.Remove(tmpName)
		return "", wErr
	}
	if cErr := tmpFile.Close(); cErr != nil {
		_ = os.Remove(tmpName)
		return "", cErr
	}
	_ = os.Chmod(tmpName, 0o444)
	if rErr := os.Rename(tmpName, scriptPath); rErr != nil {
		_ = os.Remove(tmpName)
		return "", rErr
	}
	return scriptPath, nil
}

// ringTailBuffer retains up to maxBytes of the most recent process stderr output.
type ringTailBuffer struct {
	mu       sync.Mutex
	buf      []byte
	maxBytes int
}

func (r *ringTailBuffer) Write(p []byte) (int, error) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.buf = append(r.buf, p...)
	if len(r.buf) > r.maxBytes {
		r.buf = append([]byte(nil), r.buf[len(r.buf)-r.maxBytes:]...)
	}
	return len(p), nil
}

func (r *ringTailBuffer) String() string {
	if r == nil {
		return ""
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	return strings.TrimSpace(string(r.buf))
}

type workerPool struct {
	mu       sync.RWMutex
	slots    []*leanWorkerSlot
	notifyCh chan struct{}
}

func newWorkerPool() *workerPool {
	p := &workerPool{
		slots:    []*leanWorkerSlot{{}},
		notifyCh: make(chan struct{}),
	}
	return p
}

func (p *workerPool) resize(target int) {
	if target < 1 {
		target = 1
	}
	p.mu.RLock()
	curLen := len(p.slots)
	p.mu.RUnlock()
	if curLen == target {
		return
	}

	p.mu.Lock()
	defer p.mu.Unlock()
	if len(p.slots) == target {
		return
	}
	if target > len(p.slots) {
		for len(p.slots) < target {
			p.slots = append(p.slots, &leanWorkerSlot{})
		}
		return
	}
	removed := p.slots[target:]
	p.slots = p.slots[:target]
	for _, sl := range removed {
		go sl.shutdownWhenIdle(p)
	}
}

func (p *workerPool) snapshotSlots() []*leanWorkerSlot {
	p.mu.RLock()
	out := make([]*leanWorkerSlot, len(p.slots))
	copy(out, p.slots)
	p.mu.RUnlock()
	return out
}

func (p *workerPool) statusSnapshot() (anyAlive bool, totalSlots int, busySlots int, handshakeVer string) {
	slots := p.snapshotSlots()
	totalSlots = len(slots)
	for _, sl := range slots {
		if sl.isAlive() {
			anyAlive = true
		}
		if sl.busy.Load() {
			busySlots++
		}
		if handshakeVer == "" {
			handshakeVer = sl.getHandshakeVersion()
		}
	}
	return anyAlive, totalSlots, busySlots, handshakeVer
}

func (p *workerPool) warmupAll(leanBin string) error {
	p.resize(GetWorkerProcs())
	slots := p.snapshotSlots()
	errCh := make(chan error, len(slots))
	var wg sync.WaitGroup
	for _, sl := range slots {
		wg.Add(1)
		go func(slot *leanWorkerSlot) {
			defer wg.Done()
			if !tryLockSlot(slot) {
				return
			}
			defer p.releaseSlot(slot)
			if err := slot.ensureStarted(leanBin); err != nil {
				errCh <- err
			}
		}(sl)
	}
	wg.Wait()
	close(errCh)
	for err := range errCh {
		if err != nil {
			return err
		}
	}
	return nil
}

func tryLockSlot(sl *leanWorkerSlot) bool {
	if sl.retired.Load() || !sl.busy.CompareAndSwap(false, true) {
		return false
	}
	if sl.retired.Load() {
		sl.busy.Store(false)
		return false
	}
	return true
}

// tryAcquireSlot selects an idle slot preferring warm workspace affinity (`lastAffinity == affinityKey`),
// then the deterministic hash slot for `affinityKey`, then any other idle slot.
func (p *workerPool) tryAcquireSlot(affinityKey string) (*leanWorkerSlot, bool) {
	p.resize(GetWorkerProcs())
	slots := p.snapshotSlots()
	n := len(slots)
	if n == 0 {
		return nil, false
	}

	if affinityKey != "" {
		for _, sl := range slots {
			if sl.getLastAffinity() == affinityKey && tryLockSlot(sl) {
				return sl, true
			}
		}
	}

	startIdx := hashAffinityIndex(affinityKey, n)
	for k := 0; k < n; k++ {
		cand := slots[(startIdx+k)%n]
		if tryLockSlot(cand) {
			return cand, true
		}
	}
	return nil, false
}

func (p *workerPool) releaseSlot(slot *leanWorkerSlot) {
	slot.busy.Store(false)
	p.mu.Lock()
	ch := p.notifyCh
	p.notifyCh = make(chan struct{})
	close(ch)
	p.mu.Unlock()
}

func (p *workerPool) waitSignal() <-chan struct{} {
	p.mu.RLock()
	ch := p.notifyCh
	p.mu.RUnlock()
	return ch
}

func (p *workerPool) tryElaborate(leanBin, affinityKey, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	slot, ok := p.tryAcquireSlot(affinityKey)
	if !ok {
		return nil, ErrWorkerBusy
	}
	defer p.releaseSlot(slot)
	return slot.elaborateWithDeps(leanBin, affinityKey, filename, cleanSource, res)
}

func (p *workerPool) elaborateWaitContext(ctx context.Context, leanBin, affinityKey, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	for {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		waitCh := p.waitSignal()
		if slot, ok := p.tryAcquireSlot(affinityKey); ok {
			defer p.releaseSlot(slot)
			if err := ctx.Err(); err != nil {
				return nil, err
			}
			return slot.elaborateWithDeps(leanBin, affinityKey, filename, cleanSource, res)
		}
		select {
		case <-ctx.Done():
			return nil, ctx.Err()
		case <-waitCh:
		}
	}
}

type leanWorkerSlot struct {
	busy         atomic.Bool
	lastAffinity atomic.Value

	mu         sync.Mutex
	cmd        *exec.Cmd
	stdin      io.WriteCloser
	stdout     *bufio.Reader
	stderrTail *ringTailBuffer
	reqSeq     int
	servedReqs int
	activeMode string
	handshakeV atomic.Value
	alive      atomic.Bool
	retired    atomic.Bool
}

// isAlive is lock-free so /api/status and /healthz never stall behind a long elaboration.
func (w *leanWorkerSlot) isAlive() bool {
	return w.alive.Load()
}

func (w *leanWorkerSlot) getHandshakeVersion() string {
	if v, ok := w.handshakeV.Load().(string); ok {
		return v
	}
	return ""
}

func (w *leanWorkerSlot) getLastAffinity() string {
	if v, ok := w.lastAffinity.Load().(string); ok {
		return v
	}
	return ""
}

func (w *leanWorkerSlot) shutdownWhenIdle(p *workerPool) {
	w.retired.Store(true)
	for {
		waitCh := p.waitSignal()
		if !w.busy.Load() {
			break
		}
		<-waitCh
	}
	w.mu.Lock()
	defer w.mu.Unlock()
	w.shutdownLocked()
}

func (w *leanWorkerSlot) ensureStarted(leanBin string) error {
	w.mu.Lock()
	defer w.mu.Unlock()
	return w.ensureStartedLocked(leanBin)
}

func (w *leanWorkerSlot) ensureStartedLocked(leanBin string) error {
	if w.retired.Load() {
		return errors.New("worker slot retired")
	}
	targetMode := GetLeanMode()
	if w.alive.Load() && w.cmd != nil && w.stdin != nil && w.stdout != nil {
		if w.activeMode == targetMode {
			return nil
		}
		w.shutdownLocked()
	}

	extBin := getExtractorBinaryPath()
	if extBin == "" && leanBin == "" {
		return errors.New("lean binary not available")
	}

	stderrTail := &ringTailBuffer{maxBytes: 4096}
	var cmd *exec.Cmd
	if extBin != "" {
		cmd = exec.Command(extBin, "--mode="+targetMode)
	} else {
		scriptPath, sErr := ensureVerifiedExtractorScript()
		if sErr != nil {
			return sErr
		}
		cmd = exec.Command(leanBin, "--run", scriptPath, "--mode="+targetMode)
	}
	cmd.Env = append(os.Environ(), "PROOF_FOREST_LEAN_MODE="+targetMode)

	stdinPipe, err := cmd.StdinPipe()
	if err != nil {
		return err
	}
	stdoutPipe, err := cmd.StdoutPipe()
	if err != nil {
		return err
	}
	cmd.Stderr = stderrTail

	if err := cmd.Start(); err != nil {
		return err
	}

	reader := bufio.NewReaderSize(stdoutPipe, 8*1024*1024)

	type handshakeResult struct {
		leanVersion string
		err         error
	}
	readyCh := make(chan handshakeResult, 1)
	go func() {
		line, readErr := reader.ReadString('\n')
		if readErr != nil {
			readyCh <- handshakeResult{err: readErr}
			return
		}
		var hs struct {
			Ready       bool   `json:"ready"`
			Mode        string `json:"mode"`
			LeanVersion string `json:"leanVersion"`
		}
		if jErr := json.Unmarshal([]byte(strings.TrimSpace(line)), &hs); jErr != nil || !hs.Ready {
			readyCh <- handshakeResult{err: fmt.Errorf("unexpected worker handshake: %s", strings.TrimSpace(line))}
			return
		}
		if hs.Mode != "" && hs.Mode != targetMode {
			readyCh <- handshakeResult{err: fmt.Errorf("worker started in mode %q, expected %q", hs.Mode, targetMode)}
			return
		}
		readyCh <- handshakeResult{leanVersion: hs.LeanVersion}
	}()

	select {
	case res := <-readyCh:
		if res.err != nil {
			_ = cmd.Process.Kill()
			_ = cmd.Wait()
			return w.wrapWithStderr(res.err, stderrTail)
		}
		if res.leanVersion != "" {
			w.handshakeV.Store(res.leanVersion)
		}
	case <-time.After(25 * time.Second):
		_ = cmd.Process.Kill()
		_ = cmd.Wait()
		return w.wrapWithStderr(errors.New("lean worker startup timed out"), stderrTail)
	}

	w.cmd = cmd
	w.stdin = stdinPipe
	w.stdout = reader
	w.stderrTail = stderrTail
	w.servedReqs = 0
	w.activeMode = targetMode
	w.alive.Store(true)
	return nil
}

func (w *leanWorkerSlot) elaborateWithDeps(leanBin, affinityKey, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	w.mu.Lock()
	defer w.mu.Unlock()

	wasWarm := w.alive.Load()
	forest, err, ioBroken := w.elaborateOnceLocked(leanBin, filename, cleanSource, res)
	if err != nil && wasWarm && ioBroken {
		// If an idle `lean` subprocess exited unexpectedly, restart once transparently.
		forest, err, _ = w.elaborateOnceLocked(leanBin, filename, cleanSource, res)
	}
	if err == nil && w.alive.Load() {
		if affinityKey != "" {
			w.lastAffinity.Store(affinityKey)
		}
		w.maybeRecycleAfterRequestLocked()
	}
	return forest, err
}

func (w *leanWorkerSlot) maybeRecycleAfterRequestLocked() {
	if w.cmd == nil || w.cmd.Process == nil {
		return
	}
	lim := getSubprocessLimits()
	if lim.maxRequests > 0 && w.servedReqs >= lim.maxRequests {
		w.shutdownLocked()
		return
	}
	configMu.RLock()
	rssFn := processRSSReader
	configMu.RUnlock()
	if lim.recycleRSSBytes > 0 && rssFn != nil {
		if rss, ok := rssFn(w.cmd.Process.Pid); ok && rss > lim.recycleRSSBytes {
			w.shutdownLocked()
		}
	}
}

func (w *leanWorkerSlot) elaborateOnceLocked(leanBin, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error, bool) {
	if err := w.ensureStartedLocked(leanBin); err != nil {
		return nil, err, false
	}

	w.reqSeq++
	w.servedReqs++
	totalWorkerElaborations.Add(1)
	reqID := w.reqSeq
	mainMod := res.MainModule
	if mainMod == "" {
		mainMod = PathToModuleName(filename)
	}
	stdImps := res.StdlibImports
	if stdImps == nil {
		stdImps = []StdlibImport{}
	}
	deps := res.Deps
	if deps == nil {
		deps = []WorkspaceDep{}
	}
	payload, err := json.Marshal(map[string]any{
		"id":            reqID,
		"module":        mainMod,
		"filename":      filename,
		"source":        cleanSource,
		"stdlibImports": stdImps,
		"deps":          deps,
	})
	if err != nil {
		return nil, err, false
	}
	payload = append(payload, '\n')

	stderrSnap := w.stderrTail
	if _, err := w.stdin.Write(payload); err != nil {
		w.shutdownLocked()
		return nil, w.wrapWithStderr(err, stderrSnap), true
	}

	type readResult struct {
		line []byte
		err  error
	}
	readCh := make(chan readResult, 1)
	reader := w.stdout
	go func() {
		line, rErr := reader.ReadBytes('\n')
		readCh <- readResult{line: line, err: rErr}
	}()

	reqTimeout := GetWorkerRequestTimeout()
	timer := time.NewTimer(reqTimeout)
	defer timer.Stop()

	lim := getSubprocessLimits()
	configMu.RLock()
	rssFn := processRSSReader
	configMu.RUnlock()
	pid := 0
	if w.cmd != nil && w.cmd.Process != nil {
		pid = w.cmd.Process.Pid
	}

	var rssTicker *time.Ticker
	var rssTickCh <-chan time.Time
	if pid > 0 && lim.maxRSSBytes > 0 && rssFn != nil {
		rssTicker = time.NewTicker(rssPollInterval)
		rssTickCh = rssTicker.C
		defer rssTicker.Stop()
	}

	var line []byte
waitLoop:
	for {
		select {
		case out := <-readCh:
			if out.err != nil {
				w.shutdownLocked()
				return nil, w.wrapWithStderr(out.err, stderrSnap), true
			}
			line = out.line
			break waitLoop
		case <-rssTickCh:
			if rss, ok := rssFn(pid); ok && rss > lim.maxRSSBytes {
				w.shutdownLocked()
				<-readCh
				return nil, fmt.Errorf("%w (%d MiB > %d MiB); worker restarted", ErrWorkerMemoryLimit, rss>>20, lim.maxRSSBytes>>20), false
			}
		case <-timer.C:
			// Kill the runaway worker process; this closes stdout so the reader goroutine exits immediately,
			// and the next elaboration call cleanly spawns a fresh warm worker.
			w.shutdownLocked()
			<-readCh
			return nil, fmt.Errorf("%w (exceeded %s); worker restarted", ErrWorkerTimeout, reqTimeout), false
		}
	}

	var env struct {
		ID     int          `json:"id"`
		Error  string       `json:"error,omitempty"`
		Forest *ProofForest `json:"forest,omitempty"`
	}
	if err := json.Unmarshal(line, &env); err != nil {
		w.shutdownLocked()
		return nil, w.wrapWithStderr(fmt.Errorf("invalid worker JSON: %w", err), stderrSnap), false
	}
	if env.ID != reqID {
		w.shutdownLocked()
		return nil, fmt.Errorf("worker response ID mismatch (got %d, want %d)", env.ID, reqID), false
	}
	if env.Error != "" {
		return nil, errors.New(env.Error), false
	}
	if env.Forest == nil {
		return nil, errors.New("empty forest returned from lean worker"), false
	}
	return env.Forest, nil, false
}

func (w *leanWorkerSlot) wrapWithStderr(err error, tail *ringTailBuffer) error {
	if err == nil {
		return nil
	}
	extra := tail.String()
	if extra == "" {
		return err
	}
	return fmt.Errorf("%w (stderr: %s)", err, extra)
}

func (w *leanWorkerSlot) shutdownLocked() {
	w.alive.Store(false)
	w.lastAffinity.Store("")
	if w.stdin != nil {
		_ = w.stdin.Close()
	}
	if w.cmd != nil && w.cmd.Process != nil {
		_ = w.cmd.Process.Kill()
		_ = w.cmd.Wait()
	}
	w.cmd = nil
	w.stdin = nil
	w.stdout = nil
	w.stderrTail = nil
	w.servedReqs = 0
	w.activeMode = ""
}
