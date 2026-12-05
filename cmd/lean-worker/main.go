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
	"strings"
	"time"

	"proof-forest/internal/lean"
)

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
// keeping the precompiled `proof-forest-extractor` (or `lean --run`) warm in memory.
func main() {
	addr := flag.String("addr", "0.0.0.0:8421", "HTTP listen address inside worker container")
	leanModeFlag := flag.String("lean-mode", "", "Worker mode: proof-only (default) | full")
	extractorBin := flag.String("extractor-bin", "", "Optional precompiled proof-forest-extractor binary path")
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

	log.Printf("warming up persistent Lean 4 InfoTree worker [%s] using %s (%s)...", mode, st.LeanPath, st.LeanVersion)
	if err := lean.WarmupLocalWorkerSync(); err != nil {
		log.Fatalf("lean-worker warmup failed: %v", err)
	}
	st = lean.DetectLocalLeanToolchain()
	log.Printf("Lean 4 InfoTree worker ready [%s] (%s)", st.EngineMode, st.LeanVersion)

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

		forest, err := lean.ElaborateWithLocalWorkerDeps(req.Filename, clean, res)
		if err != nil {
			w.WriteHeader(http.StatusInternalServerError)
			_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{Error: err.Error()})
			return
		}
		_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{Forest: forest})
	})

	ln, err := net.Listen("tcp", *addr)
	if err != nil {
		log.Fatalf("failed to listen on %s: %v", *addr, err)
	}
	fmt.Printf("lean-worker listening on http://%s [%s] (%s)\n", ln.Addr().String(), st.EngineMode, st.LeanVersion)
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
