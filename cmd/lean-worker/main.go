package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"log"
	"net"
	"net/http"
	"runtime"
	"strings"

	"prfrst/internal/lean"
)

// lean-worker is the isolated Lean 4 InfoTree elaboration microservice daemon.
// It runs inside the sandboxed `lean-worker` container with no external network access,
// keeping `lean --run PrfrstExtractor.lean` warm in memory and serving requests over HTTP.
func main() {
	addr := flag.String("addr", "0.0.0.0:8421", "HTTP listen address inside worker container")
	flag.Parse()

	st := lean.DetectLocalLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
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
		cur := lean.DetectLocalLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		if !cur.LeanDetected || !cur.WorkerActive {
			w.WriteHeader(http.StatusServiceUnavailable)
		}
		_ = json.NewEncoder(w).Encode(map[string]any{
			"ok":           cur.LeanDetected && cur.WorkerActive,
			"workerActive": cur.WorkerActive,
			"leanVersion":  cur.LeanVersion,
			"goArch":       cur.GoArch,
		})
	})

	mux.HandleFunc("POST /elaborate", func(w http.ResponseWriter, r *http.Request) {
		var req struct {
			Module         string              `json:"module,omitempty"`
			Filename       string              `json:"filename"`
			Source         string              `json:"source"`
			StdlibImports  []lean.StdlibImport `json:"stdlibImports,omitempty"`
			Deps           []lean.WorkspaceDep `json:"deps,omitempty"`
			WorkspaceFiles map[string]string   `json:"workspaceFiles,omitempty"`
		}
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
			http.Error(w, `{"error":"invalid JSON request"}`, http.StatusBadRequest)
			return
		}
		if strings.TrimSpace(req.Filename) == "" {
			req.Filename = "Scratchpad.lean"
		}

		clean := lean.StripEmbeddedLayout(req.Source)
		var res lean.WorkspaceResolution
		if len(req.Deps) > 0 || len(req.StdlibImports) > 0 || req.Module != "" {
			res = lean.WorkspaceResolution{
				MainModule:    req.Module,
				StdlibImports: req.StdlibImports,
				Deps:          req.Deps,
			}
			if res.MainModule == "" {
				res.MainModule = lean.PathToModuleName(req.Filename)
			}
		} else {
			res = lean.ResolveWorkspaceImports(req.Filename, clean, req.WorkspaceFiles)
		}

		forest, err := lean.ElaborateWithLocalWorkerDeps(req.Filename, clean, res)
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		if err != nil {
			w.WriteHeader(http.StatusInternalServerError)
			_ = json.NewEncoder(w).Encode(map[string]string{"error": err.Error()})
			return
		}
		_ = json.NewEncoder(w).Encode(map[string]any{
			"forest": forest,
		})
	})

	ln, err := net.Listen("tcp", *addr)
	if err != nil {
		log.Fatalf("failed to listen on %s: %v", *addr, err)
	}
	fmt.Printf("lean-worker listening on http://%s (%s)\n", ln.Addr().String(), st.LeanVersion)
	if err := http.Serve(ln, mux); err != nil {
		log.Fatalf("lean-worker server error: %v", err)
	}
}
