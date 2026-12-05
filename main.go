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
	leanModeFlag := flag.String("lean-mode", "", "Lean backend mode: proof-only (default) | full (single-user loopback only)")
	allowedHosts := flag.String("allowed-hosts", "", "Comma-separated allowed Host headers or .domain suffixes (or set PROOF_FOREST_ALLOWED_HOSTS)")
	workerURL := flag.String("lean-worker", "", "Optional URL of isolated lean-worker container (or set LEAN_WORKER_URL)")
	extractorBin := flag.String("extractor-bin", "", "Optional path to precompiled proof-forest-extractor binary (or set PROOF_FOREST_EXTRACTOR_BIN)")
	workspacesFlag := flag.String("workspaces", "", "Persistent server workspaces root directory (or set PROOF_FOREST_WORKSPACES_DIR)")
	flag.Parse()

	rawWorkerURL := strings.TrimSpace(*workerURL)
	if rawWorkerURL == "" {
		rawWorkerURL = strings.TrimSpace(os.Getenv("LEAN_WORKER_URL"))
	}
	lean.SetRemoteWorkerURL(rawWorkerURL)

	rawExtractorBin := strings.TrimSpace(*extractorBin)
	if rawExtractorBin == "" {
		rawExtractorBin = strings.TrimSpace(os.Getenv("PROOF_FOREST_EXTRACTOR_BIN"))
	}
	lean.SetExtractorBinaryPath(rawExtractorBin)

	rawMode := strings.TrimSpace(*leanModeFlag)
	if rawMode == "" {
		rawMode = os.Getenv("PROOF_FOREST_LEAN_MODE")
	}
	rawAllowedHosts := strings.TrimSpace(*allowedHosts)
	if rawAllowedHosts == "" {
		rawAllowedHosts = os.Getenv("PROOF_FOREST_ALLOWED_HOSTS")
	}

	validatedMode, mErr := server.ValidateServerModeConfig(rawMode, *addr, rawAllowedHosts, rawWorkerURL)
	if mErr != nil {
		log.Fatalf("invalid server mode configuration: %v", mErr)
	}
	if err := lean.SetLeanMode(validatedMode); err != nil {
		log.Fatalf("failed to configure Lean mode: %v", err)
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

	st := lean.DetectLeanToolchain()
	if rawWorkerURL != "" && st.LeanDetected && st.LeanMode != "" && st.LeanMode != validatedMode {
		log.Fatalf("remote lean-worker mode %q does not match server mode %q", st.LeanMode, validatedMode)
	}
	lean.WarmupWorker()
	srv, err := server.NewWithWorkspaces(embeddedAssets, wsRoot)
	if err != nil {
		log.Fatalf("failed to initialize workspaces directory %q: %v", wsRoot, err)
	}
	srv.AddAllowedHosts(*addr)
	srv.AddAllowedHosts(rawAllowedHosts)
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
