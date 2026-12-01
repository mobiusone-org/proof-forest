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
	"runtime"

	"prfrst/internal/lean"
	"prfrst/internal/server"
)

//go:embed web examples
var embeddedAssets embed.FS

func main() {
	addr := flag.String("addr", "127.0.0.1:8420", "HTTP listen address")
	workerURL := flag.String("lean-worker", "", "Optional URL of isolated lean-worker container (or set LEAN_WORKER_URL)")
	workspacesFlag := flag.String("workspaces", "", "Persistent server workspaces root directory (or set PRFRST_WORKSPACES_DIR)")
	flag.Parse()

	if *workerURL != "" {
		lean.SetRemoteWorkerURL(*workerURL)
	}

	workDir, _ := os.Getwd()
	wsRoot := *workspacesFlag
	if wsRoot == "" {
		wsRoot = os.Getenv("PRFRST_WORKSPACES_DIR")
	}
	if wsRoot == "" && workDir != "" {
		wsRoot = workDir + "/workspaces"
	}

	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		log.Fatalf("failed to mount embedded web assets: %v", err)
	}

	st := lean.DetectLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
	lean.WarmupWorker()
	srv, err := server.NewWithWorkspaces(embeddedAssets, workDir, wsRoot)
	if err != nil {
		log.Fatalf("failed to initialize workspaces directory %q: %v", wsRoot, err)
	}
	srv.SetAllowedHost(*addr)
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	ln, err := net.Listen("tcp", *addr)
	if err != nil {
		log.Fatalf("failed to listen on %s: %v", *addr, err)
	}

	fmt.Printf("╭──────────────────────────────────────────────────────────╮\n")
	fmt.Printf("│  Proof Forest // Interactive Derivation Engine           │\n")
	fmt.Printf("├──────────────────────────────────────────────────────────┤\n")
	fmt.Printf("│  URL      : http://%s                        │\n", ln.Addr().String())
	fmt.Printf("│  Platform : %-44s │\n", st.GoArch)
	fmt.Printf("│  Backend  : %-44s │\n", st.EngineMode)
	fmt.Printf("╰──────────────────────────────────────────────────────────╯\n")

	if err := http.Serve(ln, mux); err != nil {
		log.Fatalf("server error: %v", err)
	}
}
