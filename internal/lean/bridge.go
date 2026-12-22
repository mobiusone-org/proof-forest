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
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/prover"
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
	ErrWorkerTimeout         = prover.ErrWorkerTimeout
	ErrWorkerMemoryLimit     = prover.ErrWorkerMemoryLimit
	ErrWorkerBusy            = prover.ErrWorkerBusy
	ErrLeanToolchainNotFound = prover.ErrToolchainNotFound
	ErrWorkerUnavailable     = prover.ErrWorkerUnavailable
)

func EnvString(name string) string                  { return prover.EnvString(name) }
func EnvBool(name string) bool                      { return prover.EnvBool(name) }
func EnvPositiveInt(name string) int                { return prover.EnvPositiveInt(name) }
func EnvPositiveDuration(name string) time.Duration { return prover.EnvPositiveDuration(name) }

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

type DispatchContext = prover.DispatchContext

// WorkerDispatcher schedules and executes kernel elaborations with optional queueing, fairness,
// context cancellation while waiting, and workspace soft affinity.
type WorkerDispatcher interface {
	Dispatch(ctx context.Context, meta DispatchContext, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error)
}

type DispatchRejection = prover.DispatchRejection

func IsDispatchRejection(err error) bool {
	return prover.IsDispatchRejection(err)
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
	configuredEnvID         string
	configuredEnvLabel      string
	configuredWorkerProcs   int
	configuredWorkerTimeout time.Duration
	configuredSubprocLim    subprocessLimits
	configuredIsolateActors *bool

	nextWorkerSlotID        atomic.Uint64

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
)

func invalidateRemoteStatusCache() {
	statusCacheMu.Lock()
	cachedRemoteEpoch++
	cachedRemoteUntil = time.Time{}
	statusCacheMu.Unlock()
}

// SetRemoteWorkerURL configures Proof Forest to delegate Lean 4 elaboration to one or more
// `lean-worker` endpoints over HTTP (comma-separated, e.g. "http://lean-worker:8421").
func SetRemoteWorkerURL(rawURL string) {
	urls := prover.ParseWorkerURLList(rawURL)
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

// SetEnvironmentIdentity configures an optional explicit catalog environment ID and display label
// (or via `PROOF_FOREST_ENV_ID` / `PROOF_FOREST_ENV_LABEL`) so multiple Lean versions or library
// variants (e.g. Std vs Mathlib) can run side-by-side as distinct selectable environments.
func SetEnvironmentIdentity(envID, displayLabel string) {
	configMu.Lock()
	configuredEnvID = strings.TrimSpace(envID)
	configuredEnvLabel = strings.TrimSpace(displayLabel)
	configMu.Unlock()
	invalidateRemoteStatusCache()
}

func getEnvironmentIdentity() (string, string) {
	configMu.RLock()
	defer configMu.RUnlock()
	return configuredEnvID, configuredEnvLabel
}

// SetIsolateActors configures an optional explicit override for actor-boundary subprocess and
// temp-directory isolation (`nil` uses mode default: enabled in `full` mode, disabled in `proof-only`).
func SetIsolateActors(enable *bool) {
	var cp *bool
	if enable != nil {
		v := *enable
		cp = &v
	}
	configMu.Lock()
	configuredIsolateActors = cp
	configMu.Unlock()
}

// ShouldIsolateActors reports whether worker slots enforce strict actor-boundary subprocess and
// temp-directory recycling across differing or empty `ActorKey` requests.
// Defaults to `true` in `full` (`unrestricted`) mode and `false` in `proof-only` mode.
func ShouldIsolateActors() bool {
	configMu.RLock()
	override := configuredIsolateActors
	mode := configuredLeanMode
	configMu.RUnlock()
	if override != nil {
		return *override
	}
	return mode == LeanModeFull
}

func parseOptionalEnvBool(name string) *bool {
	raw := strings.ToLower(strings.TrimSpace(EnvString(name)))
	switch raw {
	case "1", "true", "yes", "on":
		v := true
		return &v
	case "0", "false", "no", "off":
		v := false
		return &v
	default:
		return nil
	}
}

// ConfigureWorkerFromEnv applies shared Lean worker runtime settings from environment variables
// (`PROOF_FOREST_EXTRACTOR_BIN`, `LEAN_VERSION`, `PROOF_FOREST_ENV_ID`, `PROOF_FOREST_ENV_LABEL`,
// `LEAN_WORKER_PROCS`, `LEAN_WORKER_TIMEOUT`, `LEAN_SUBPROCESS_MAX_RSS_MB`,
// `LEAN_SUBPROCESS_RECYCLE_RSS_MB`, `LEAN_SUBPROCESS_MAX_REQS`, `LEAN_ISOLATE_ACTORS`),
// allowing explicit CLI flag overrides for `extractorBin` and `procs`.
func ConfigureWorkerFromEnv(extractorBinOverride string, procsOverride int) {
	extBin := strings.TrimSpace(extractorBinOverride)
	if extBin == "" {
		extBin = EnvString("PROOF_FOREST_EXTRACTOR_BIN")
	}
	SetExtractorBinaryPath(extBin)
	SetLeanVersionFallback(EnvString("LEAN_VERSION"))
	SetEnvironmentIdentity(EnvString("PROOF_FOREST_ENV_ID"), EnvString("PROOF_FOREST_ENV_LABEL"))
	SetIsolateActors(parseOptionalEnvBool("LEAN_ISOLATE_ACTORS"))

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

func init() {
	ConfigureWorkerFromEnv("", 0)
}

func parseProcStatusRssAnonBytes(content string) (int64, bool) {
	var vmRSS int64
	hasVmRSS := false
	for _, rawLine := range strings.Split(content, "\n") {
		line := strings.TrimSpace(rawLine)
		if strings.HasPrefix(line, "RssAnon:") {
			fields := strings.Fields(strings.TrimPrefix(line, "RssAnon:"))
			if len(fields) >= 1 {
				if kb, err := strconv.ParseInt(fields[0], 10, 64); err == nil && kb >= 0 {
					return kb * 1024, true
				}
			}
		} else if strings.HasPrefix(line, "VmRSS:") {
			fields := strings.Fields(strings.TrimPrefix(line, "VmRSS:"))
			if len(fields) >= 1 {
				if kb, err := strconv.ParseInt(fields[0], 10, 64); err == nil && kb > 0 {
					vmRSS = kb * 1024
					hasVmRSS = true
				}
			}
		}
	}
	if hasVmRSS {
		return vmRSS, true
	}
	return 0, false
}

func defaultReadProcessRSSBytes(pid int) (int64, bool) {
	if pid <= 0 || runtime.GOOS != "linux" {
		return 0, false
	}
	if statusData, err := os.ReadFile(fmt.Sprintf("/proc/%d/status", pid)); err == nil {
		if anonBytes, ok := parseProcStatusRssAnonBytes(string(statusData)); ok {
			return anonBytes, true
		}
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

// NewWorkerHealthResponse projects a local `RuntimeStatus` into the Worker API v1 `WorkerInfoResponse`
// served on `GET /v1/info` and `GET /healthz`.
func NewWorkerHealthResponse(st RuntimeStatus) WorkerHealthResponse {
	mode := st.LeanMode
	if mode == "" {
		mode = GetLeanMode()
	}
	engMode := st.EngineMode
	if engMode == "" {
		if st.LeanDetected {
			engMode = EngineModeForLeanMode(mode)
		} else {
			engMode = "no-kernel"
		}
	}
	customID, customLabel := getEnvironmentIdentity()
	envID := customID
	if envID == "" {
		envID = "lean4-" + mode
	}
	dispName := customLabel
	if dispName == "" {
		dispName = prover.FormatShortLeanDisplayName(st.LeanVersion)
	}
	return WorkerHealthResponse{
		OK:              st.LeanDetected,
		ProtocolVersion: prover.ProtocolVersion,
		Environment: prover.EnvironmentInfo{
			ID:              envID,
			Language:        "lean4",
			DisplayName:     dispName,
			EngineVersion:   st.LeanVersion,
			EngineMode:      engMode,
			Extensions:      []string{".lean"},
			ExecutionPolicy: ExecutionPolicyForLeanMode(mode),
			Capabilities: prover.Capabilities{
				Diagnostics: true,
				Forest:      true,
				Mutate:      true,
			},
			Available: st.LeanDetected,
		},
		WorkerActive: st.WorkerActive,
		WorkerSlots:  st.WorkerSlots,
		BusySlots:    st.BusySlots,
		LeanVersion:  st.LeanVersion,
		LeanMode:     mode,
		EngineMode:   engMode,
		GoArch:       st.GoArch,
	}
}

// ProbeWorkerHealth queries `<baseURL>/healthz` (falling back to `/v1/info`) and returns `(resp, true)` when healthy.
func ProbeWorkerHealth(baseURL string) (WorkerHealthResponse, bool) {
	return prover.ProbeWorkerEndpoints(baseURL, "/healthz", "/v1/info")
}

// DetectLeanToolchain returns the active backend status, prioritizing configured
// remote `lean-worker` endpoints before checking host-local Lean binaries.
func DetectLeanToolchain() RuntimeStatus {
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
		if envLean := EnvString("LEAN_BIN"); envLean != "" {
			candidates = append(candidates, envLean)
		}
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
	return TryElaborateLocalForActor("", affinityKey, filename, cleanSource, res)
}

// TryElaborateLocalForActor attempts to run elaboration on an idle local worker slot
// honoring actor isolation (in `full` mode) and workspace soft affinity, returning `ErrWorkerBusy`
// immediately if all slots are occupied.
func TryElaborateLocalForActor(actorKey, affinityKey, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	st := DetectLocalLeanToolchain()
	if !st.LeanDetected || st.LeanPath == "" {
		return nil, errors.New("local lean binary or precompiled extractor not available")
	}
	return globalWorkerPool.tryElaborate(st.LeanPath, actorKey, affinityKey, filename, cleanSource, res)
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
		return elaborateViaRemotePool(ctx, workerURLs, meta, filename, cleanSource, res)
	}

	rt := DetectLocalLeanToolchain()
	if !rt.LeanDetected || rt.LeanPath == "" {
		return nil, ErrLeanToolchainNotFound
	}
	return globalWorkerPool.elaborateWaitContext(ctx, rt.LeanPath, meta.ActorKey, meta.WorkspaceID, filename, cleanSource, res)
}

func elaborateViaRemotePool(ctx context.Context, workerURLs []string, meta DispatchContext, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	mode := GetLeanMode()
	expectedEnv := prover.EnvironmentInfo{
		Language:        "lean4",
		EngineMode:      EngineModeForLeanMode(mode),
		Extensions:      []string{".lean"},
		ExecutionPolicy: ExecutionPolicyForLeanMode(mode),
	}
	var files map[string]string
	if len(res.Deps) > 0 {
		files = make(map[string]string, len(res.Deps))
		for _, dep := range res.Deps {
			if dep.Filename != "" {
				files[dep.Filename] = dep.Source
			}
		}
	}
	pool := prover.NewRemotePoolAdapter(workerURLs, expectedEnv, effectiveRemoteHTTPTimeout)
	forest, err := pool.Elaborate(ctx, meta, prover.ElaborateInput{
		AffinityKey: meta.WorkspaceID,
		Filename:    filename,
		Source:      cleanSource,
		Files:       files,
	})
	totalWorkerElaborations.Add(pool.Calls())
	return forest, err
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

func newWorkerSlot() *leanWorkerSlot {
	return &leanWorkerSlot{
		slotID: nextWorkerSlotID.Add(1),
	}
}

func newWorkerPool() *workerPool {
	p := &workerPool{
		slots:    []*leanWorkerSlot{newWorkerSlot()},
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
			p.slots = append(p.slots, newWorkerSlot())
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

// tryAcquireSlot selects an idle slot. When actor isolation is enabled (`full` mode by default),
// it prioritizes (1) warm slots already bound to `(actorKey, affinityKey)`, (2) warm slots bound to
// `actorKey`, (3) cold or unbound slots so another actor's warm `EnvCache` is preserved whenever
// possible, and finally (4) any idle slot (which `elaborateWithDeps` recycles before executing).
// In `proof-only` mode it uses workspace `affinityKey` soft affinity across shared warm slots.
func (p *workerPool) tryAcquireSlot(actorKey, affinityKey string) (*leanWorkerSlot, bool) {
	p.resize(GetWorkerProcs())
	slots := p.snapshotSlots()
	n := len(slots)
	if n == 0 {
		return nil, false
	}

	cleanActor := strings.TrimSpace(actorKey)
	cleanAffinity := strings.TrimSpace(affinityKey)

	if ShouldIsolateActors() {
		if cleanActor != "" {
			if cleanAffinity != "" {
				for _, sl := range slots {
					if sl.getLastActor() == cleanActor && sl.getLastAffinity() == cleanAffinity && tryLockSlot(sl) {
						return sl, true
					}
				}
			}
			for _, sl := range slots {
				if sl.getLastActor() == cleanActor && tryLockSlot(sl) {
					return sl, true
				}
			}
		}
		hashSeed := cleanAffinity
		if hashSeed == "" {
			hashSeed = cleanActor
		}
		startIdx := prover.HashAffinityIndex(hashSeed, n)
		for k := 0; k < n; k++ {
			cand := slots[(startIdx+k)%n]
			if (!cand.isAlive() || cand.getLastActor() == "") && tryLockSlot(cand) {
				return cand, true
			}
		}
		for k := 0; k < n; k++ {
			cand := slots[(startIdx+k)%n]
			if tryLockSlot(cand) {
				return cand, true
			}
		}
		return nil, false
	}

	if cleanAffinity != "" {
		for _, sl := range slots {
			if sl.getLastAffinity() == cleanAffinity && tryLockSlot(sl) {
				return sl, true
			}
		}
	}

	startIdx := prover.HashAffinityIndex(cleanAffinity, n)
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

func (p *workerPool) tryElaborate(leanBin, actorKey, affinityKey, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	slot, ok := p.tryAcquireSlot(actorKey, affinityKey)
	if !ok {
		return nil, ErrWorkerBusy
	}
	defer p.releaseSlot(slot)
	return slot.elaborateWithDeps(leanBin, actorKey, affinityKey, filename, cleanSource, res)
}

func (p *workerPool) elaborateWaitContext(ctx context.Context, leanBin, actorKey, affinityKey, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	for {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		waitCh := p.waitSignal()
		if slot, ok := p.tryAcquireSlot(actorKey, affinityKey); ok {
			defer p.releaseSlot(slot)
			if err := ctx.Err(); err != nil {
				return nil, err
			}
			return slot.elaborateWithDeps(leanBin, actorKey, affinityKey, filename, cleanSource, res)
		}
		select {
		case <-ctx.Done():
			return nil, ctx.Err()
		case <-waitCh:
		}
	}
}

type leanWorkerSlot struct {
	slotID       uint64
	busy         atomic.Bool
	lastAffinity atomic.Value
	lastActor    atomic.Value

	mu            sync.Mutex
	cmd           *exec.Cmd
	stdin         io.WriteCloser
	stdoutPipe    io.Closer
	stdout        *bufio.Reader
	stderrTail    *ringTailBuffer
	reqSeq        int
	servedReqs    int
	activeMode    string
	activeIsolate bool
	slotTmpDir    string
	handshakeV    atomic.Value
	alive         atomic.Bool
	retired       atomic.Bool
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

func (w *leanWorkerSlot) getLastActor() string {
	if v, ok := w.lastActor.Load().(string); ok {
		return v
	}
	return ""
}

func (w *leanWorkerSlot) slotTmpDirPathLocked() string {
	id := w.slotID
	if id == 0 {
		id = nextWorkerSlotID.Add(1)
		w.slotID = id
	}
	return filepath.Join(os.TempDir(), fmt.Sprintf("proof-forest-slot-%d-%d", os.Getpid(), id))
}

func (w *leanWorkerSlot) resetSlotTmpDirLocked() (string, error) {
	dir := w.slotTmpDirPathLocked()
	_ = os.RemoveAll(dir)
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return "", fmt.Errorf("failed to create isolated worker slot temp dir: %w", err)
	}
	_ = os.Chmod(dir, 0o700)
	w.slotTmpDir = dir
	return dir, nil
}

func (w *leanWorkerSlot) cleanupSlotTmpDirLocked() {
	dir := w.slotTmpDir
	if dir == "" && w.slotID != 0 {
		dir = filepath.Join(os.TempDir(), fmt.Sprintf("proof-forest-slot-%d-%d", os.Getpid(), w.slotID))
	}
	w.slotTmpDir = ""
	if dir != "" {
		_ = os.RemoveAll(dir)
	}
}

func buildSubprocessEnv(targetMode, slotTmpDir string) []string {
	base := os.Environ()
	out := make([]string, 0, len(base)+4)
	for _, kv := range base {
		if strings.HasPrefix(kv, "PROOF_FOREST_LEAN_MODE=") {
			continue
		}
		if slotTmpDir != "" && (strings.HasPrefix(kv, "TMPDIR=") || strings.HasPrefix(kv, "TEMP=") || strings.HasPrefix(kv, "TMP=")) {
			continue
		}
		out = append(out, kv)
	}
	out = append(out, "PROOF_FOREST_LEAN_MODE="+targetMode)
	if slotTmpDir != "" {
		out = append(out, "TMPDIR="+slotTmpDir, "TEMP="+slotTmpDir, "TMP="+slotTmpDir)
	}
	return out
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
	targetIsolate := ShouldIsolateActors()
	if w.alive.Load() && w.cmd != nil && w.stdin != nil && w.stdout != nil {
		if w.activeMode == targetMode && w.activeIsolate == targetIsolate {
			return nil
		}
		w.shutdownLocked()
	}

	extBin := getExtractorBinaryPath()
	if extBin == "" && leanBin == "" {
		return errors.New("lean binary not available")
	}

	var scriptPath string
	if extBin == "" {
		var sErr error
		scriptPath, sErr = ensureVerifiedExtractorScript()
		if sErr != nil {
			return sErr
		}
	}

	slotTmpDir := ""
	if targetIsolate {
		var tErr error
		slotTmpDir, tErr = w.resetSlotTmpDirLocked()
		if tErr != nil {
			return tErr
		}
	}

	stderrTail := &ringTailBuffer{maxBytes: 4096}
	useDedicatedFD := runtime.GOOS != "windows"
	ipcOutArg := ""
	if useDedicatedFD {
		if runtime.GOOS == "linux" {
			ipcOutArg = "--ipc-out=/proc/self/fd/3"
		} else {
			ipcOutArg = "--ipc-out=/dev/fd/3"
		}
	}

	var cmd *exec.Cmd
	if extBin != "" {
		args := []string{"--mode=" + targetMode}
		if ipcOutArg != "" {
			args = append(args, ipcOutArg)
		}
		cmd = exec.Command(extBin, args...)
	} else {
		args := []string{"--run", scriptPath, "--mode=" + targetMode}
		if ipcOutArg != "" {
			args = append(args, ipcOutArg)
		}
		cmd = exec.Command(leanBin, args...)
	}
	cmd.Env = buildSubprocessEnv(targetMode, slotTmpDir)
	if slotTmpDir != "" {
		cmd.Dir = slotTmpDir
	}

	stdinPipe, err := cmd.StdinPipe()
	if err != nil {
		return err
	}

	var stdoutPipe io.ReadCloser
	var ipcWrite *os.File
	if useDedicatedFD {
		rPipe, wPipe, pErr := os.Pipe()
		if pErr != nil {
			return pErr
		}
		stdoutPipe = rPipe
		ipcWrite = wPipe
		cmd.ExtraFiles = []*os.File{ipcWrite}
		cmd.Stdout = stderrTail
	} else {
		sPipe, sErr := cmd.StdoutPipe()
		if sErr != nil {
			return sErr
		}
		stdoutPipe = sPipe
	}
	cmd.Stderr = stderrTail

	if err := cmd.Start(); err != nil {
		if ipcWrite != nil {
			_ = ipcWrite.Close()
			_ = stdoutPipe.Close()
		}
		w.cleanupSlotTmpDirLocked()
		return err
	}
	if ipcWrite != nil {
		_ = ipcWrite.Close()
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
			_ = stdoutPipe.Close()
			_ = cmd.Process.Kill()
			_ = cmd.Wait()
			w.cleanupSlotTmpDirLocked()
			return w.wrapWithStderr(res.err, stderrTail)
		}
		if res.leanVersion != "" {
			w.handshakeV.Store(res.leanVersion)
		}
	case <-time.After(25 * time.Second):
		_ = stdoutPipe.Close()
		_ = cmd.Process.Kill()
		_ = cmd.Wait()
		w.cleanupSlotTmpDirLocked()
		return w.wrapWithStderr(errors.New("lean worker startup timed out"), stderrTail)
	}

	w.cmd = cmd
	w.stdin = stdinPipe
	w.stdoutPipe = stdoutPipe
	w.stdout = reader
	w.stderrTail = stderrTail
	w.servedReqs = 0
	w.activeMode = targetMode
	w.activeIsolate = targetIsolate
	w.alive.Store(true)
	return nil
}

func (w *leanWorkerSlot) elaborateWithDeps(leanBin, actorKey, affinityKey, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	w.mu.Lock()
	defer w.mu.Unlock()

	cleanActor := strings.TrimSpace(actorKey)
	cleanAffinity := strings.TrimSpace(affinityKey)
	isolate := ShouldIsolateActors()

	if w.alive.Load() {
		if w.activeIsolate != isolate {
			w.shutdownLocked()
		} else if isolate {
			prevActor := w.getLastActor()
			// A freshly warmed slot (`prevActor == "" && w.servedReqs == 0`) has executed zero user code
			// and can be claimed directly without paying a redundant cold restart; any slot that has
			// already served >=1 request or belongs to a different actor is recycled before execution.
			if (prevActor != "" && prevActor != cleanActor) || (prevActor == "" && w.servedReqs > 0) {
				w.shutdownLocked()
			}
		}
	}

	if isolate && cleanActor != "" {
		// Record actor ownership before dispatching IPC so even non-fatal error returns attribute the slot.
		w.lastActor.Store(cleanActor)
	}

	wasWarm := w.alive.Load()
	forest, err, ioBroken := w.elaborateOnceLocked(leanBin, filename, cleanSource, res)
	if err != nil && wasWarm && ioBroken {
		// If an idle `lean` subprocess exited unexpectedly, restart once transparently.
		if isolate && cleanActor != "" {
			w.lastActor.Store(cleanActor)
		}
		forest, err, _ = w.elaborateOnceLocked(leanBin, filename, cleanSource, res)
	}
	if w.alive.Load() {
		if isolate && (cleanActor == "" || err != nil) {
			// Fail-closed in isolated mode: never retain warm process or temp-dir state after
			// an unattributed request or an abnormal worker error response.
			w.shutdownLocked()
			return forest, err
		}
		if err == nil {
			if isolate {
				w.lastActor.Store(cleanActor)
			}
			if cleanAffinity != "" {
				w.lastAffinity.Store(cleanAffinity)
			}
			w.maybeRecycleAfterRequestLocked()
		}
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
	w.lastActor.Store("")
	if w.stdin != nil {
		_ = w.stdin.Close()
	}
	if w.stdoutPipe != nil {
		_ = w.stdoutPipe.Close()
	}
	if w.cmd != nil && w.cmd.Process != nil {
		_ = w.cmd.Process.Kill()
		_ = w.cmd.Wait()
	}
	w.cleanupSlotTmpDirLocked()
	w.cmd = nil
	w.stdin = nil
	w.stdoutPipe = nil
	w.stdout = nil
	w.stderrTail = nil
	w.servedReqs = 0
	w.activeMode = ""
	w.activeIsolate = false
}
