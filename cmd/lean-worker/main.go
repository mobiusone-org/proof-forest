package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"log"
	"net"
	"net/http"
	"os"
	"strconv"
	"strings"
	"time"

	"proof-forest/internal/lean"
)

func workerEnvInt(name string) int {
	if raw := strings.TrimSpace(os.Getenv(name)); raw != "" {
		if v, err := strconv.Atoi(raw); err == nil && v > 0 {
			return v
		}
	}
	return 0
}

func runHealthcheckProbe(listenAddr string) int {
	_, port, err := net.SplitHostPort(strings.TrimSpace(listenAddr))
	if err != nil || port == "" {
		port = "8421"
	}
	client := &http.Client{Timeout: 2 * time.Second}
	resp, err := client.Get("http://127.0.0.1:" + port + "/healthz")
	if err != nil {
		return 1
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return 1
	}
	var body struct {
		OK bool `json:"ok"`
	}
	if json.NewDecoder(resp.Body).Decode(&body) != nil || !body.OK {
		return 1
	}
	return 0
}

// lean-worker is the isolated Lean 4 InfoTree elaboration microservice daemon.
// It runs inside the sandboxed `lean-worker` container with no external network access,
// keeping a configurable pool of `proof-forest-extractor` subprocesses warm in memory
// and returning HTTP 503 immediately when all slots are busy so queueing stays centralized in the API server.
func main() {
	addr := flag.String("addr", "0.0.0.0:8421", "HTTP listen address inside worker container")
	leanModeFlag := flag.String("lean-mode", "", "Worker mode: proof-only (default) | full")
	extractorBin := flag.String("extractor-bin", "", "Optional precompiled proof-forest-extractor binary path")
	procsFlag := flag.Int("procs", 0, "Number of persistent Lean extractor subprocesses (or set LEAN_WORKER_PROCS)")
	healthcheck := flag.Bool("healthcheck", false, "Probe local /healthz and exit 0 if healthy")
	flag.Parse()

	if *healthcheck {
		os.Exit(runHealthcheckProbe(*addr))
	}

	rawExtractorBin := strings.TrimSpace(*extractorBin)
	if rawExtractorBin == "" {
		rawExtractorBin = strings.TrimSpace(os.Getenv("PROOF_FOREST_EXTRACTOR_BIN"))
	}
	lean.SetExtractorBinaryPath(rawExtractorBin)
	lean.SetLeanVersionFallback(strings.TrimSpace(os.Getenv("LEAN_VERSION")))

	procsVal := *procsFlag
	if procsVal <= 0 {
		procsVal = workerEnvInt("LEAN_WORKER_PROCS")
	}
	if procsVal > 0 {
		lean.SetWorkerProcs(procsVal)
	}
	if rawTimeout := strings.TrimSpace(os.Getenv("LEAN_WORKER_TIMEOUT")); rawTimeout != "" {
		if d, err := time.ParseDuration(rawTimeout); err == nil && d > 0 {
			lean.SetWorkerRequestTimeout(d)
		}
	}
	lean.SetSubprocessLimits(
		int64(workerEnvInt("LEAN_SUBPROCESS_MAX_RSS_MB"))<<20,
		int64(workerEnvInt("LEAN_SUBPROCESS_RECYCLE_RSS_MB"))<<20,
		workerEnvInt("LEAN_SUBPROCESS_MAX_REQS"),
	)

	rawMode := strings.TrimSpace(*leanModeFlag)
	if rawMode == "" {
		rawMode = os.Getenv("PROOF_FOREST_LEAN_MODE")
	}
	mode, err := lean.NormalizeLeanMode(rawMode)
	if err != nil {
		log.Fatalf("lean-worker invalid mode: %v", err)
	}
	if mode == lean.LeanModeFull && os.Getenv("PROOF_FOREST_WORKER_SLIM") == "1" {
		log.Fatalf("lean-worker slim image cannot be started in --lean-mode=full")
	}
	if err := lean.SetLeanMode(mode); err != nil {
		log.Fatalf("lean-worker failed to set mode: %v", err)
	}

	st := lean.DetectLocalLeanToolchain()
	if !st.LeanDetected || st.LeanPath == "" {
		log.Fatalf("lean-worker requires a precompiled extractor or native Lean 4 binary, none found")
	}

	procs := lean.GetWorkerProcs()
	log.Printf("warming up %d persistent Lean 4 InfoTree worker slot(s) [%s] using %s (%s)...", procs, mode, st.LeanPath, st.LeanVersion)
	if err := lean.WarmupLocalWorkerSync(); err != nil {
		log.Fatalf("lean-worker warmup failed: %v", err)
	}
	st = lean.DetectLocalLeanToolchain()
	log.Printf("Lean 4 InfoTree worker pool ready: %d slot(s) [%s] (%s)", st.WorkerSlots, st.EngineMode, st.LeanVersion)

	mux := http.NewServeMux()

	mux.HandleFunc("GET /healthz", func(w http.ResponseWriter, r *http.Request) {
		cur := lean.DetectLocalLeanToolchain()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		if !cur.LeanDetected {
			w.WriteHeader(http.StatusServiceUnavailable)
		}
		_ = json.NewEncoder(w).Encode(map[string]any{
			"ok":           cur.LeanDetected,
			"workerActive": cur.WorkerActive,
			"workerSlots":  cur.WorkerSlots,
			"busySlots":    cur.BusySlots,
			"leanVersion":  cur.LeanVersion,
			"leanMode":     cur.LeanMode,
			"engineMode":   cur.EngineMode,
			"goArch":       cur.GoArch,
		})
	})

	mux.HandleFunc("POST /elaborate", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		r.Body = http.MaxBytesReader(w, r.Body, 16<<20)
		var req lean.WorkerElaborateRequest
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
			var maxErr *http.MaxBytesError
			if errors.As(err, &maxErr) {
				w.WriteHeader(http.StatusRequestEntityTooLarge)
				_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{Error: "elaboration request exceeds 16 MiB limit"})
				return
			}
			w.WriteHeader(http.StatusBadRequest)
			_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{Error: "invalid JSON request"})
			return
		}
		if strings.TrimSpace(req.Filename) == "" {
			req.Filename = lean.DefaultLeanFilename
		}

		clean := lean.StripEmbeddedLayout(req.Source)
		res := lean.WorkspaceResolution{
			MainModule:    req.Module,
			StdlibImports: req.StdlibImports,
			Deps:          lean.RecomputeWorkspaceDepHashes(req.Deps),
		}
		if res.MainModule == "" {
			res.MainModule = lean.PathToModuleName(req.Filename)
		}

		forest, err := lean.TryElaborateWithLocalWorkerDeps(req.AffinityKey, req.Filename, clean, res)
		if err != nil {
			switch {
			case errors.Is(err, lean.ErrWorkerBusy):
				w.Header().Set("Retry-After", "1")
				w.WriteHeader(http.StatusServiceUnavailable)
				_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{
					Error: err.Error(),
					Busy:  true,
				})
			case errors.Is(err, lean.ErrWorkerTimeout):
				w.WriteHeader(http.StatusGatewayTimeout)
				_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{
					Error:    err.Error(),
					TimedOut: true,
				})
			case errors.Is(err, lean.ErrWorkerMemoryLimit):
				w.WriteHeader(http.StatusInternalServerError)
				_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{
					Error:       err.Error(),
					MemoryLimit: true,
				})
			default:
				w.WriteHeader(http.StatusInternalServerError)
				_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{Error: err.Error()})
			}
			return
		}
		_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{Forest: forest})
	})

	ln, err := net.Listen("tcp", *addr)
	if err != nil {
		log.Fatalf("failed to listen on %s: %v", *addr, err)
	}
	fmt.Printf("lean-worker listening on http://%s (%d slots) [%s] (%s)\n", ln.Addr().String(), st.WorkerSlots, st.EngineMode, st.LeanVersion)
	httpSrv := &http.Server{
		Handler:           mux,
		ReadHeaderTimeout: 10 * time.Second,
		ReadTimeout:       30 * time.Second,
		WriteTimeout:      75 * time.Second,
		IdleTimeout:       120 * time.Second,
	}
	if err := httpSrv.Serve(ln); err != nil && err != http.ErrServerClosed {
		log.Fatalf("lean-worker server error: %v", err)
	}
}
