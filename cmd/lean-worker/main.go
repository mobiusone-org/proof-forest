package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"log"
	"net"
	"net/http"
	"strings"
	"time"

	"proof-forest/internal/lean"
)

// lean-worker is the isolated Lean 4 InfoTree elaboration microservice daemon.
// It runs inside the sandboxed `lean-worker` container with no external network access,
// keeping `lean --run ProofForestExtractor.lean` warm in memory and serving requests over HTTP.
func main() {
	addr := flag.String("addr", "0.0.0.0:8421", "HTTP listen address inside worker container")
	flag.Parse()

	st := lean.DetectLocalLeanToolchain("")
	if !st.LeanDetected || st.LeanPath == "" {
		log.Fatalf("lean-worker requires a native Lean 4 binary on PATH, none found")
	}

	log.Printf("warming up persistent Lean 4 InfoTree worker using %s (%s)...", st.LeanPath, st.LeanVersion)
	if err := lean.WarmupLocalWorkerSync(); err != nil {
		log.Printf("warning: initial warmup error (will retry on demand): %v", err)
	} else {
		log.Printf("Lean 4 InfoTree worker ready")
	}

	mux := http.NewServeMux()

	mux.HandleFunc("GET /healthz", func(w http.ResponseWriter, r *http.Request) {
		cur := lean.DetectLocalLeanToolchain("")
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		if !cur.LeanDetected {
			w.WriteHeader(http.StatusServiceUnavailable)
		}
		_ = json.NewEncoder(w).Encode(map[string]any{
			"ok":           cur.LeanDetected,
			"workerActive": cur.WorkerActive,
			"leanVersion":  cur.LeanVersion,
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
			Deps:          req.Deps,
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
	fmt.Printf("lean-worker listening on http://%s (%s)\n", ln.Addr().String(), st.LeanVersion)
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
