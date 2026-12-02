package lean

import (
	"bufio"
	"bytes"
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

const workerRequestTimeout = 25 * time.Second

// ErrWorkerTimeout indicates a single Lean elaboration exceeded workerRequestTimeout
// and the persistent subprocess was terminated so the next call starts clean.
var ErrWorkerTimeout = errors.New("Lean 4 elaboration timed out")

type RuntimeStatus struct {
	EngineMode   string `json:"engineMode"`
	LeanDetected bool   `json:"leanDetected"`
	WorkerActive bool   `json:"workerActive"`
	WorkerURL    string `json:"workerUrl,omitempty"`
	LeanPath     string `json:"leanPath,omitempty"`
	LeanVersion  string `json:"leanVersion,omitempty"`
	GoArch       string `json:"goArch"`
}

var (
	configMu          sync.RWMutex
	configuredWorkURL string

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

func getRemoteWorkerURL() string {
	configMu.RLock()
	u := configuredWorkURL
	configMu.RUnlock()
	if u != "" {
		return u
	}
	return strings.TrimRight(strings.TrimSpace(os.Getenv("LEAN_WORKER_URL")), "/")
}

// DetectLeanToolchain returns the active backend status, prioritizing a configured
// remote `lean-worker` container before checking host-local Lean binaries.
func DetectLeanToolchain(goArch string) RuntimeStatus {
	if goArch == "" {
		goArch = runtime.GOOS + "/" + runtime.GOARCH
	}

	if workerURL := getRemoteWorkerURL(); workerURL != "" {
		st := RuntimeStatus{
			EngineMode: "lean4-kernel",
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
			}
			if json.NewDecoder(resp.Body).Decode(&body) == nil && body.OK {
				st.LeanDetected = true
				st.WorkerActive = body.WorkerActive
				st.LeanVersion = body.LeanVersion
				return st
			}
		}
		st.EngineMode = "no-kernel"
		return st
	}

	return DetectLocalLeanToolchain(goArch)
}

// DetectLocalLeanToolchain checks local PATH, Homebrew, and ~/.elan/bin for native Lean 4 binaries.
func DetectLocalLeanToolchain(goArch string) RuntimeStatus {
	detectOnce.Do(func() {
		if goArch == "" {
			goArch = runtime.GOOS + "/" + runtime.GOARCH
		}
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
				cachedLocal.EngineMode = "lean4-kernel"
				break
			}
		}
	})

	st := cachedLocal
	st.WorkerActive = globalWorker.isAlive()
	return st
}

// WarmupWorker warms up a local Lean worker only when no remote container worker is configured.
func WarmupWorker() {
	if getRemoteWorkerURL() != "" {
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
		return errors.New("local lean binary not found")
	}
	return globalWorker.ensureStarted(st.LeanPath)
}

// ElaborateWithLocalWorkerDeps runs elaboration with pre-resolved workspace dependencies.
func ElaborateWithLocalWorkerDeps(filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	st := DetectLocalLeanToolchain("")
	if !st.LeanDetected || st.LeanPath == "" {
		return nil, errors.New("local lean binary not available")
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
	env.Forest.EngineMode = "lean4-kernel"
	return env.Forest, nil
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
	mu         sync.Mutex
	cmd        *exec.Cmd
	stdin      io.WriteCloser
	stdout     *bufio.Reader
	stderrTail *ringTailBuffer
	reqSeq     int
	scriptPath string
	alive      atomic.Bool
}

// isAlive is lock-free so /api/status and /healthz never stall behind a long elaboration.
func (w *leanWorker) isAlive() bool {
	return w.alive.Load()
}

func (w *leanWorker) ensureStarted(leanBin string) error {
	w.mu.Lock()
	defer w.mu.Unlock()
	return w.ensureStartedLocked(leanBin)
}

func (w *leanWorker) ensureStartedLocked(leanBin string) error {
	if w.alive.Load() && w.cmd != nil && w.stdin != nil && w.stdout != nil {
		return nil
	}
	if leanBin == "" {
		return errors.New("lean binary not available")
	}

	sum := sha256.Sum256(embeddedExtractorLean)
	shortHash := hex.EncodeToString(sum[:6])
	scriptPath := filepath.Join(os.TempDir(), fmt.Sprintf("proof-forest-extractor-%s.lean", shortHash))
	if _, err := os.Stat(scriptPath); err != nil {
		if writeErr := os.WriteFile(scriptPath, embeddedExtractorLean, 0o644); writeErr != nil {
			return writeErr
		}
	}
	w.scriptPath = scriptPath

	stderrTail := &ringTailBuffer{maxBytes: 4096}
	cmd := exec.Command(leanBin, "--run", scriptPath)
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

	readyCh := make(chan error, 1)
	go func() {
		line, readErr := reader.ReadString('\n')
		if readErr != nil {
			readyCh <- readErr
			return
		}
		if !strings.Contains(line, `"ready":true`) {
			readyCh <- fmt.Errorf("unexpected worker handshake: %s", strings.TrimSpace(line))
			return
		}
		readyCh <- nil
	}()

	select {
	case err := <-readyCh:
		if err != nil {
			_ = cmd.Process.Kill()
			_ = cmd.Wait()
			return w.wrapWithStderr(err, stderrTail)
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

	var line []byte
	select {
	case out := <-readCh:
		if out.err != nil {
			w.shutdownLocked()
			return nil, w.wrapWithStderr(out.err, stderrSnap), true
		}
		line = out.line
	case <-time.After(workerRequestTimeout):
		// Kill the runaway worker process; this closes stdout so the reader goroutine exits immediately,
		// and the next elaboration call cleanly spawns a fresh warm worker.
		w.shutdownLocked()
		<-readCh
		return nil, fmt.Errorf("%w (exceeded %s); worker restarted", ErrWorkerTimeout, workerRequestTimeout), false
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
}
