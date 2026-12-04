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
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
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
)

// ErrWorkerTimeout indicates a single Lean elaboration exceeded the active worker timeout
// and the persistent subprocess was terminated so the next call starts clean.
var ErrWorkerTimeout = errors.New("Lean 4 elaboration timed out")

type RuntimeStatus struct {
	EngineMode   string `json:"engineMode"`
	LeanMode     string `json:"leanMode,omitempty"`
	LeanDetected bool   `json:"leanDetected"`
	WorkerActive bool   `json:"workerActive"`
	WorkerURL    string `json:"workerUrl,omitempty"`
	LeanPath     string `json:"leanPath,omitempty"`
	LeanVersion  string `json:"leanVersion,omitempty"`
	GoArch       string `json:"goArch"`
}

var (
	configMu               sync.RWMutex
	configuredWorkURL      string
	configuredLeanMode     string
	configuredExtractorBin string

	detectOnce   sync.Once
	cachedLocal  RuntimeStatus
	globalWorker = &leanWorker{}

	httpClient = &http.Client{
		Timeout: 65 * time.Second,
	}
	healthClient = &http.Client{
		Timeout: 2 * time.Second,
	}
)

// SetRemoteWorkerURL configures Proof Forest to delegate Lean 4 elaboration to a separate
// `lean-worker` container over HTTP (e.g., "http://lean-worker:8421").
func SetRemoteWorkerURL(rawURL string) {
	configMu.Lock()
	defer configMu.Unlock()
	configuredWorkURL = strings.TrimRight(strings.TrimSpace(rawURL), "/")
}

// GetRemoteWorkerURL returns the configured remote `lean-worker` URL, or "" if using local execution.
func GetRemoteWorkerURL() string {
	configMu.RLock()
	u := configuredWorkURL
	configMu.RUnlock()
	if u != "" {
		return u
	}
	return strings.TrimRight(strings.TrimSpace(os.Getenv("LEAN_WORKER_URL")), "/")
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
	if envMode, err := NormalizeLeanMode(os.Getenv("PROOF_FOREST_LEAN_MODE")); err == nil {
		return envMode
	}
	return LeanModeProofOnly
}

// SetExtractorBinaryPath configures a precompiled `proof-forest-extractor` binary path
// so the worker starts directly from a read-only native executable without `lean --run` or `/tmp` scripts.
func SetExtractorBinaryPath(binPath string) {
	configMu.Lock()
	configuredExtractorBin = strings.TrimSpace(binPath)
	configMu.Unlock()
}

func getExtractorBinaryPath() string {
	configMu.RLock()
	p := configuredExtractorBin
	configMu.RUnlock()
	if p != "" {
		return p
	}
	return strings.TrimSpace(os.Getenv("PROOF_FOREST_EXTRACTOR_BIN"))
}

// GetWorkerRequestTimeout returns the per-request elaboration timeout for the active mode,
// honoring optional `LEAN_WORKER_TIMEOUT` overrides.
func GetWorkerRequestTimeout() time.Duration {
	if raw := strings.TrimSpace(os.Getenv("LEAN_WORKER_TIMEOUT")); raw != "" {
		if d, err := time.ParseDuration(raw); err == nil && d > 0 {
			return d
		}
	}
	if GetLeanMode() == LeanModeFull {
		return fullModeWorkerTimeout
	}
	return proofOnlyWorkerTimeout
}

// DetectLeanToolchain returns the active backend status, prioritizing a configured
// remote `lean-worker` container before checking host-local Lean binaries.
func DetectLeanToolchain(goArch string) RuntimeStatus {
	if goArch == "" {
		goArch = runtime.GOOS + "/" + runtime.GOARCH
	}

	if workerURL := GetRemoteWorkerURL(); workerURL != "" {
		mode := GetLeanMode()
		st := RuntimeStatus{
			EngineMode: EngineModeForLeanMode(mode),
			LeanMode:   mode,
			WorkerURL:  workerURL,
			GoArch:     goArch,
		}
		resp, err := healthClient.Get(workerURL + "/healthz")
		if err == nil {
			defer resp.Body.Close()
			var body struct {
				OK           bool   `json:"ok"`
				WorkerActive bool   `json:"workerActive"`
				LeanVersion  string `json:"leanVersion"`
				LeanMode     string `json:"leanMode"`
				EngineMode   string `json:"engineMode"`
			}
			if json.NewDecoder(resp.Body).Decode(&body) == nil && body.OK {
				st.LeanDetected = true
				st.WorkerActive = body.WorkerActive
				st.LeanVersion = body.LeanVersion
				if body.LeanMode != "" {
					st.LeanMode = body.LeanMode
				}
				if body.EngineMode != "" {
					st.EngineMode = body.EngineMode
				} else {
					st.EngineMode = EngineModeForLeanMode(st.LeanMode)
				}
				return st
			}
		}
		st.EngineMode = "no-kernel"
		return st
	}

	return DetectLocalLeanToolchain(goArch)
}

// DetectLocalLeanToolchain checks for a configured precompiled extractor binary first,
// then falls back to checking local PATH, Homebrew, and ~/.elan/bin for native Lean 4 binaries.
func DetectLocalLeanToolchain(goArch string) RuntimeStatus {
	if goArch == "" {
		goArch = runtime.GOOS + "/" + runtime.GOARCH
	}
	mode := GetLeanMode()

	if extBin := getExtractorBinaryPath(); extBin != "" {
		st := RuntimeStatus{
			EngineMode: "no-kernel",
			LeanMode:   mode,
			GoArch:     goArch,
		}
		if info, err := os.Stat(extBin); err == nil && !info.IsDir() {
			ver := globalWorker.getHandshakeVersion()
			if ver == "" {
				if envVer := strings.TrimSpace(os.Getenv("LEAN_VERSION")); envVer != "" {
					ver = "Lean " + envVer
				} else {
					ver = "Lean 4"
				}
			}
			st.LeanDetected = true
			st.LeanPath = extBin
			st.LeanVersion = ver
			st.EngineMode = EngineModeForLeanMode(mode)
			st.WorkerActive = globalWorker.isAlive()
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
				cachedLocal.EngineMode = "lean4-proof-only"
				break
			}
		}
	})

	st := cachedLocal
	st.GoArch = goArch
	st.LeanMode = mode
	if st.LeanDetected {
		st.EngineMode = EngineModeForLeanMode(mode)
	}
	st.WorkerActive = globalWorker.isAlive()
	return st
}

// WarmupWorker warms up a local Lean worker only when no remote container worker is configured.
func WarmupWorker() {
	if GetRemoteWorkerURL() != "" {
		return
	}
	st := DetectLocalLeanToolchain("")
	if !st.LeanDetected {
		return
	}
	go func() {
		_ = globalWorker.ensureStarted(st.LeanPath)
	}()
}

// WarmupLocalWorkerSync synchronously boots the local Lean 4 InfoTree worker (used by cmd/lean-worker).
func WarmupLocalWorkerSync() error {
	st := DetectLocalLeanToolchain("")
	if !st.LeanDetected || st.LeanPath == "" {
		return errors.New("local lean binary or precompiled extractor not found")
	}
	return globalWorker.ensureStarted(st.LeanPath)
}

// ElaborateWithLocalWorkerDeps runs elaboration with pre-resolved workspace dependencies.
func ElaborateWithLocalWorkerDeps(filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	st := DetectLocalLeanToolchain("")
	if !st.LeanDetected || st.LeanPath == "" {
		return nil, errors.New("local lean binary or precompiled extractor not available")
	}
	return globalWorker.elaborateWithDeps(st.LeanPath, filename, cleanSource, res)
}

// ElaborateViaRemoteWorkerWithDeps delegates elaboration and workspace dependency context to `lean-worker`.
func ElaborateViaRemoteWorkerWithDeps(workerURL, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	bodyBytes, err := json.Marshal(WorkerElaborateRequest{
		Module:        res.MainModule,
		Filename:      filename,
		Source:        cleanSource,
		StdlibImports: res.StdlibImports,
		Deps:          res.Deps,
	})
	if err != nil {
		return nil, err
	}
	resp, err := httpClient.Post(workerURL+"/elaborate", "application/json", bytes.NewReader(bodyBytes))
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()

	var env WorkerElaborateResponse
	decodeErr := json.NewDecoder(resp.Body).Decode(&env)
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

// DumpSyntaxRegistry invokes the Lean extractor with `--dump-syntax-registry` and returns the
// JSON snapshot of all syntax categories, node kinds, and attributes after `import Std`.
func DumpSyntaxRegistry() ([]byte, error) {
	st := DetectLocalLeanToolchain("")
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

type leanWorker struct {
	mu          sync.Mutex
	cmd         *exec.Cmd
	stdin       io.WriteCloser
	stdout      *bufio.Reader
	stderrTail  *ringTailBuffer
	reqSeq      int
	scriptPath  string
	activeMode  string
	handshakeV  atomic.Value
	alive       atomic.Bool
}

// isAlive is lock-free so /api/status and /healthz never stall behind a long elaboration.
func (w *leanWorker) isAlive() bool {
	return w.alive.Load()
}

func (w *leanWorker) getHandshakeVersion() string {
	if v, ok := w.handshakeV.Load().(string); ok {
		return v
	}
	return ""
}

func (w *leanWorker) ensureStarted(leanBin string) error {
	w.mu.Lock()
	defer w.mu.Unlock()
	return w.ensureStartedLocked(leanBin)
}

func (w *leanWorker) ensureStartedLocked(leanBin string) error {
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
		w.scriptPath = ""
	} else {
		scriptPath, sErr := ensureVerifiedExtractorScript()
		if sErr != nil {
			return sErr
		}
		w.scriptPath = scriptPath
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
	w.activeMode = targetMode
	w.alive.Store(true)
	return nil
}

func (w *leanWorker) elaborateWithDeps(leanBin, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	w.mu.Lock()
	defer w.mu.Unlock()

	wasWarm := w.alive.Load()
	forest, err, ioBroken := w.elaborateOnceLocked(leanBin, filename, cleanSource, res)
	if err != nil && wasWarm && ioBroken {
		// If an idle `lean` subprocess exited unexpectedly, restart once transparently.
		forest, err, _ = w.elaborateOnceLocked(leanBin, filename, cleanSource, res)
	}
	return forest, err
}

func (w *leanWorker) elaborateOnceLocked(leanBin, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error, bool) {
	if err := w.ensureStartedLocked(leanBin); err != nil {
		return nil, err, false
	}

	w.reqSeq++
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
	var line []byte
	select {
	case out := <-readCh:
		if out.err != nil {
			w.shutdownLocked()
			return nil, w.wrapWithStderr(out.err, stderrSnap), true
		}
		line = out.line
	case <-time.After(reqTimeout):
		// Kill the runaway worker process; this closes stdout so the reader goroutine exits immediately,
		// and the next elaboration call cleanly spawns a fresh warm worker.
		w.shutdownLocked()
		<-readCh
		return nil, fmt.Errorf("%w (exceeded %s); worker restarted", ErrWorkerTimeout, reqTimeout), false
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

func (w *leanWorker) wrapWithStderr(err error, tail *ringTailBuffer) error {
	if err == nil {
		return nil
	}
	extra := tail.String()
	if extra == "" {
		return err
	}
	return fmt.Errorf("%w (stderr: %s)", err, extra)
}

func (w *leanWorker) shutdownLocked() {
	w.alive.Store(false)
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
	w.activeMode = ""
}
