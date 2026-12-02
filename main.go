package main

import (
	"embed"
	"flag"
	"fmt"
	"io/fs"
	"log"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"time"

	"proof-forest/internal/lean"
	"proof-forest/internal/server"
)

//go:embed web examples
var embeddedAssets embed.FS

func main() {
	addr := flag.String("addr", "127.0.0.1:8420", "HTTP listen address")
	allowedHosts := flag.String("allowed-hosts", "", "Comma-separated allowed Host headers or .domain suffixes (or set PROOF_FOREST_ALLOWED_HOSTS)")
	workerURL := flag.String("lean-worker", "", "Optional URL of isolated lean-worker container (or set LEAN_WORKER_URL)")
	workspacesFlag := flag.String("workspaces", "", "Persistent server workspaces root directory (or set PROOF_FOREST_WORKSPACES_DIR)")
	flag.Parse()

	if *workerURL != "" {
		lean.SetRemoteWorkerURL(*workerURL)
	}

	wsRoot := *workspacesFlag
	if wsRoot == "" {
		wsRoot = os.Getenv("PROOF_FOREST_WORKSPACES_DIR")
	}
	if wsRoot == "" {
		if workDir, err := os.Getwd(); err == nil && workDir != "" {
			wsRoot = filepath.Join(workDir, "workspaces")
		}
	}

	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		log.Fatalf("failed to mount embedded web assets: %v", err)
	}

	st := lean.DetectLeanToolchain("")
	lean.WarmupWorker()
	srv, err := server.NewWithWorkspaces(embeddedAssets, wsRoot)
	if err != nil {
		log.Fatalf("failed to initialize workspaces directory %q: %v", wsRoot, err)
	}
	srv.SetAllowedHost(*addr)
	if rawHosts := strings.TrimSpace(*allowedHosts); rawHosts != "" {
		srv.AddAllowedHosts(rawHosts)
	} else {
		srv.AddAllowedHosts(os.Getenv("PROOF_FOREST_ALLOWED_HOSTS"))
	}
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	ln, err := net.Listen("tcp", *addr)
	if err != nil {
		log.Fatalf("failed to listen on %s: %v", *addr, err)
	}

	fmt.Printf("╭──────────────────────────────────────────────────────────╮\n")
	fmt.Printf("│  Proof Forest // Interactive Derivation Engine           │\n")
	fmt.Printf("├──────────────────────────────────────────────────────────┤\n")
	fmt.Printf("│  URL      : http://%-37s │\n", ln.Addr().String())
	fmt.Printf("│  Platform : %-44s │\n", st.GoArch)
	fmt.Printf("│  Backend  : %-44s │\n", st.EngineMode)
	fmt.Printf("╰──────────────────────────────────────────────────────────╯\n")

	httpSrv := &http.Server{
		Handler:           mux,
		ReadHeaderTimeout: 10 * time.Second,
		ReadTimeout:       30 * time.Second,
		WriteTimeout:      75 * time.Second,
		IdleTimeout:       120 * time.Second,
	}
	if err := httpSrv.Serve(ln); err != nil && err != http.ErrServerClosed {
		log.Fatalf("server error: %v", err)
	}
}
