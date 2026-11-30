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
	"time"
)

//go:embed extractor/PrfrstExtractor.lean
var embeddedExtractorLean []byte

type RuntimeStatus struct {
	EngineMode   string `json:"engineMode"`
	LeanDetected bool   `json:"leanDetected"`
	WorkerActive bool   `json:"workerActive"`
	WorkerURL    string `json:"workerUrl,omitempty"`
	LeanPath     string `json:"leanPath,omitempty"`
	LakePath     string `json:"lakePath,omitempty"`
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
		Timeout: 45 * time.Second,
	}
	healthClient = &http.Client{
		Timeout: 2 * time.Second,
	}
)

// SetRemoteWorkerURL configures prfrst to delegate Lean 4 elaboration to a separate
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
			EngineMode: "lean4-container-worker",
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
		// Remote worker configured but temporarily unreachable -> fall back gracefully
		st.EngineMode = "portable-ast-fallback"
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
			EngineMode: "portable-ast-fallback",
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
				cachedLocal.EngineMode = "lean4-infotree-kernel"
				break
			}
		}

		if lakeBin, err := exec.LookPath("lake"); err == nil {
			cachedLocal.LakePath = lakeBin
		} else if _, err := os.Stat("/opt/homebrew/bin/lake"); err == nil {
			cachedLocal.LakePath = "/opt/homebrew/bin/lake"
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
	st := DetectLocalLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
	if !st.LeanDetected {
		return
	}
	go func() {
		_ = globalWorker.ensureStarted(st.LeanPath)
	}()
}

// WarmupLocalWorkerSync synchronously boots the local Lean 4 InfoTree worker (used by cmd/lean-worker).
func WarmupLocalWorkerSync() error {
	st := DetectLocalLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
	if !st.LeanDetected || st.LeanPath == "" {
		return errors.New("local lean binary not found")
	}
	return globalWorker.ensureStarted(st.LeanPath)
}

// ElaborateWithLocalWorker runs elaboration directly on the local persistent Lean 4 subprocess.
func ElaborateWithLocalWorker(filename, source string) (*ProofForest, error) {
	clean := StripEmbeddedLayout(source)
	res := ResolveWorkspaceImports(filename, clean, nil)
	return ElaborateWithLocalWorkerDeps(filename, clean, res)
}

// ElaborateWithLocalWorkerDeps runs elaboration with pre-resolved workspace dependencies.
func ElaborateWithLocalWorkerDeps(filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	st := DetectLocalLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
	if !st.LeanDetected || st.LeanPath == "" {
		return nil, errors.New("local lean binary not available")
	}
	return globalWorker.elaborateWithDeps(st.LeanPath, filename, cleanSource, res)
}

// ElaborateViaRemoteWorker delegates elaboration to the isolated `lean-worker` container over HTTP.
func ElaborateViaRemoteWorker(workerURL, filename, cleanSource string) (*ProofForest, error) {
	res := ResolveWorkspaceImports(filename, cleanSource, nil)
	return ElaborateViaRemoteWorkerWithDeps(workerURL, filename, cleanSource, res)
}

// ElaborateViaRemoteWorkerWithDeps delegates elaboration and workspace dependency context to `lean-worker`.
func ElaborateViaRemoteWorkerWithDeps(workerURL, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	bodyBytes, err := json.Marshal(map[string]any{
		"module":        res.MainModule,
		"filename":      filename,
		"source":        cleanSource,
		"stdlibImports": res.StdlibImports,
		"deps":          res.Deps,
	})
	if err != nil {
		return nil, err
	}
	resp, err := httpClient.Post(workerURL+"/elaborate", "application/json", bytes.NewReader(bodyBytes))
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()

	var env struct {
		Error  string       `json:"error,omitempty"`
		Forest *ProofForest `json:"forest,omitempty"`
	}
	if err := json.NewDecoder(resp.Body).Decode(&env); err != nil {
		return nil, err
	}
	if env.Error != "" {
		return nil, errors.New(env.Error)
	}
	if env.Forest == nil {
		return nil, errors.New("empty forest from remote lean-worker")
	}
	env.Forest.EngineMode = "lean4-container-worker"
	return env.Forest, nil
}

type leanWorker struct {
	mu         sync.Mutex
	cmd        *exec.Cmd
	stdin      io.WriteCloser
	stdout     *bufio.Reader
	reqSeq     int
	scriptPath string
	alive      bool
}

func (w *leanWorker) isAlive() bool {
	w.mu.Lock()
	defer w.mu.Unlock()
	return w.alive
}

func (w *leanWorker) ensureStarted(leanBin string) error {
	w.mu.Lock()
	defer w.mu.Unlock()
	return w.ensureStartedLocked(leanBin)
}

func (w *leanWorker) ensureStartedLocked(leanBin string) error {
	if w.alive && w.cmd != nil && w.stdin != nil && w.stdout != nil {
		return nil
	}
	if leanBin == "" {
		return errors.New("lean binary not available")
	}

	sum := sha256.Sum256(embeddedExtractorLean)
	shortHash := hex.EncodeToString(sum[:6])
	scriptPath := filepath.Join(os.TempDir(), fmt.Sprintf("prfrst-extractor-%s.lean", shortHash))
	if _, err := os.Stat(scriptPath); err != nil {
		if writeErr := os.WriteFile(scriptPath, embeddedExtractorLean, 0o644); writeErr != nil {
			return writeErr
		}
	}
	w.scriptPath = scriptPath

	cmd := exec.Command(leanBin, "--run", scriptPath)
	stdinPipe, err := cmd.StdinPipe()
	if err != nil {
		return err
	}
	stdoutPipe, err := cmd.StdoutPipe()
	if err != nil {
		return err
	}
	cmd.Stderr = io.Discard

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
			return err
		}
	case <-time.After(20 * time.Second):
		_ = cmd.Process.Kill()
		_ = cmd.Wait()
		return errors.New("lean worker startup timed out")
	}

	w.cmd = cmd
	w.stdin = stdinPipe
	w.stdout = reader
	w.alive = true
	return nil
}

func (w *leanWorker) elaborate(leanBin, filename, cleanSource string) (*ProofForest, error) {
	res := ResolveWorkspaceImports(filename, cleanSource, nil)
	return w.elaborateWithDeps(leanBin, filename, cleanSource, res)
}

func (w *leanWorker) elaborateWithDeps(leanBin, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	w.mu.Lock()
	defer w.mu.Unlock()

	if err := w.ensureStartedLocked(leanBin); err != nil {
		return nil, err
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
		return nil, err
	}
	payload = append(payload, '\n')

	if _, err := w.stdin.Write(payload); err != nil {
		w.shutdownLocked()
		return nil, err
	}

	type respEnvelope struct {
		ID     int          `json:"id"`
		Error  string       `json:"error,omitempty"`
		Forest *ProofForest `json:"forest,omitempty"`
	}

	line, err := w.stdout.ReadBytes('\n')
	if err != nil {
		w.shutdownLocked()
		return nil, err
	}

	var env respEnvelope
	if err := json.Unmarshal(line, &env); err != nil {
		return nil, fmt.Errorf("invalid worker JSON: %w", err)
	}
	if env.Error != "" {
		return nil, errors.New(env.Error)
	}
	if env.Forest == nil {
		return nil, errors.New("empty forest returned from lean worker")
	}
	return env.Forest, nil
}

func (w *leanWorker) shutdownLocked() {
	w.alive = false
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
}

// ApplySidecarLayout overlays saved whiteboard coordinates, pins, folds, and notes onto a ProofForest.
func ApplySidecarLayout(forest *ProofForest, layout *SidecarLayout) {
	if forest == nil || layout == nil {
		return
	}
	if strings.TrimSpace(layout.Title) != "" {
		forest.Title = strings.TrimSpace(layout.Title)
	}
	if len(layout.Notes) > 0 {
		forest.Notes = append([]BoardNote{}, layout.Notes...)
	}
	for i := range forest.Trees {
		t := &forest.Trees[i]
		if layout.TreeOffsets != nil {
			if off, ok := layout.TreeOffsets[t.Name]; ok {
				offCopy := off
				t.RootOffset = &offCopy
			} else if offByID, ok := layout.TreeOffsets[t.ID]; ok {
				offCopy := offByID
				t.RootOffset = &offCopy
			}
		}
		for _, n := range t.Nodes {
			if layout.FoldedNodes != nil && layout.FoldedNodes[n.ID] {
				n.Folded = true
			}
			if layout.NodeOffsets != nil {
				if off, ok := layout.NodeOffsets[n.ID]; ok {
					offCopy := off
					n.PinOffset = &offCopy
				}
			}
		}
	}
}
