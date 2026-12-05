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
	authModeFlag := flag.String("auth-mode", "", "Authentication mode: none (default on loopback) | public (stateless playground) | proxy (or set AUTH_MODE)")
	trustedProxyCIDRs := flag.String("trusted-proxy-cidrs", "", "Comma-separated trusted reverse proxy CIDRs for proxy auth / X-Forwarded-* (or set TRUSTED_PROXY_CIDRS)")
	proxyUserHeader := flag.String("proxy-user-header", "", "Authenticated user header trusted in proxy mode (default X-Forwarded-User, or set PROOF_FOREST_PROXY_USER_HEADER)")
	allowPublicPlayground := flag.Bool("allow-public-playground", false, "Allow unauthenticated stateless playground access in proxy mode (or set PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND=1)")
	allowInsecureNone := flag.Bool("allow-insecure-none", false, "Explicitly permit AUTH_MODE=none on non-loopback hosts (or set PROOF_FOREST_ALLOW_INSECURE_NONE=1)")
	allowInsecureHTTP := flag.Bool("allow-insecure-http", false, "Explicitly permit plain HTTP on non-loopback proxy requests (or set PROOF_FOREST_ALLOW_INSECURE_HTTP=1)")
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

	authCfg := server.AuthConfigFromEnv()
	if strings.TrimSpace(*authModeFlag) != "" {
		authCfg.Mode = strings.TrimSpace(*authModeFlag)
	}
	if strings.TrimSpace(*trustedProxyCIDRs) != "" {
		authCfg.TrustedProxyCIDRs = strings.TrimSpace(*trustedProxyCIDRs)
	}
	if strings.TrimSpace(*proxyUserHeader) != "" {
		authCfg.ProxyUserHeader = strings.TrimSpace(*proxyUserHeader)
	}
	if *allowPublicPlayground {
		authCfg.AllowPublicPlayground = true
	}
	if *allowInsecureNone {
		authCfg.AllowInsecureNone = true
	}
	if *allowInsecureHTTP {
		authCfg.AllowInsecureHTTP = true
	}

	validatedMode, validatedAuthCfg, mErr := server.ValidateStartupConfig(rawMode, *addr, rawAllowedHosts, rawWorkerURL, authCfg)
	if mErr != nil {
		log.Fatalf("invalid server configuration: %v", mErr)
	}
	authenticator, aErr := server.NewAuthenticator(validatedAuthCfg)
	if aErr != nil {
		log.Fatalf("failed to initialize authenticator: %v", aErr)
	}
	if err := lean.SetLeanMode(validatedMode); err != nil {
		log.Fatalf("failed to configure Lean mode: %v", err)
	}

	wsRoot := *workspacesFlag
	if wsRoot == "" {
		wsRoot = os.Getenv("PROOF_FOREST_WORKSPACES_DIR")
	}
	if wsRoot == "" && validatedAuthCfg.Mode != server.AuthModePublic {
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
	srv, err := server.NewWithWorkspaces(
		embeddedAssets,
		wsRoot,
		server.WithAuthenticator(authenticator),
		server.WithStoreConfig(server.StoreConfigFromEnv(validatedAuthCfg.Mode)),
	)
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
	fmt.Printf("│  Auth     : %-44s │\n", validatedAuthCfg.Mode)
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
