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
	"strconv"
	"strings"
	"time"

	"proof-forest/internal/lean"
	"proof-forest/internal/server"
)

//go:embed web examples
var embeddedAssets embed.FS

func envString(name string) string {
	return strings.TrimSpace(os.Getenv(name))
}

func envBool(name string) bool {
	switch strings.ToLower(envString(name)) {
	case "1", "true", "yes", "on":
		return true
	default:
		return false
	}
}

func envPositiveInt(name string) int {
	if raw := envString(name); raw != "" {
		if v, err := strconv.Atoi(raw); err == nil && v > 0 {
			return v
		}
	}
	return 0
}

func envPositiveDuration(name string) time.Duration {
	if raw := envString(name); raw != "" {
		if d, err := time.ParseDuration(raw); err == nil && d > 0 {
			return d
		}
	}
	return 0
}

func firstNonEmpty(flagVal, envName string) string {
	if v := strings.TrimSpace(flagVal); v != "" {
		return v
	}
	return envString(envName)
}

func checkRemovedEnvVars() error {
	for _, removed := range [][2]string{
		{"PROOF_FOREST_AUTH_MODE", "AUTH_MODE"},
		{"PROOF_FOREST_TRUSTED_PROXY_CIDRS", "TRUSTED_PROXY_CIDRS"},
	} {
		if envString(removed[0]) != "" {
			return fmt.Errorf("environment variable %s has been removed; use %s instead", removed[0], removed[1])
		}
	}
	return nil
}

func main() {
	addr := flag.String("addr", "127.0.0.1:8420", "HTTP listen address")
	bindAddrFlag := flag.String("bind-addr", "", "External/host bind address when running inside a container (or set PROOF_FOREST_BIND_ADDR)")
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

	rawWorkerURL := firstNonEmpty(*workerURL, "LEAN_WORKER_URL")
	lean.SetRemoteWorkerURL(rawWorkerURL)
	lean.SetExtractorBinaryPath(firstNonEmpty(*extractorBin, "PROOF_FOREST_EXTRACTOR_BIN"))
	lean.SetLeanVersionFallback(envString("LEAN_VERSION"))
	if procs := envPositiveInt("LEAN_WORKER_PROCS"); procs > 0 {
		lean.SetWorkerProcs(procs)
	}
	if timeout := envPositiveDuration("LEAN_WORKER_TIMEOUT"); timeout > 0 {
		lean.SetWorkerRequestTimeout(timeout)
	}
	lean.SetSubprocessLimits(
		int64(envPositiveInt("LEAN_SUBPROCESS_MAX_RSS_MB"))<<20,
		int64(envPositiveInt("LEAN_SUBPROCESS_RECYCLE_RSS_MB"))<<20,
		envPositiveInt("LEAN_SUBPROCESS_MAX_REQS"),
	)

	rawMode := firstNonEmpty(*leanModeFlag, "PROOF_FOREST_LEAN_MODE")
	rawAllowedHosts := firstNonEmpty(*allowedHosts, "PROOF_FOREST_ALLOWED_HOSTS")
	effectiveBindAddr := firstNonEmpty(*bindAddrFlag, "PROOF_FOREST_BIND_ADDR")
	if effectiveBindAddr == "" {
		effectiveBindAddr = *addr
	}

	if err := checkRemovedEnvVars(); err != nil {
		log.Fatal(err)
	}

	authCfg := server.AuthConfig{
		Mode:                  firstNonEmpty(*authModeFlag, "AUTH_MODE"),
		TrustedProxyCIDRs:     firstNonEmpty(*trustedProxyCIDRs, "TRUSTED_PROXY_CIDRS"),
		ProxyUserHeader:       firstNonEmpty(*proxyUserHeader, "PROOF_FOREST_PROXY_USER_HEADER"),
		AllowPublicPlayground: *allowPublicPlayground || envBool("PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND"),
		AllowInsecureNone:     *allowInsecureNone || envBool("PROOF_FOREST_ALLOW_INSECURE_NONE"),
		AllowInsecureHTTP:     *allowInsecureHTTP || envBool("PROOF_FOREST_ALLOW_INSECURE_HTTP"),
	}

	validatedMode, validatedAuthCfg, mErr := server.ValidateStartupConfig(rawMode, effectiveBindAddr, rawAllowedHosts, authCfg)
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

	wsRoot := firstNonEmpty(*workspacesFlag, "PROOF_FOREST_WORKSPACES_DIR")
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

	storeCfg := server.DefaultStoreConfig(validatedAuthCfg.Mode)
	storeCfg.LegacyOwner = envString("PROOF_FOREST_LEGACY_OWNER")
	if maxWS := envPositiveInt("PROOF_FOREST_MAX_WORKSPACES_PER_USER"); maxWS > 0 {
		storeCfg.MaxWorkspacesPerOwner = maxWS
	}

	queueCfg := server.QueueConfig{
		MaxConcurrency:      envPositiveInt("PROOF_FOREST_MAX_CONCURRENT_ELAB"),
		MaxQueueDepth:       envPositiveInt("PROOF_FOREST_MAX_QUEUE_DEPTH"),
		MaxPerActorInFlight: envPositiveInt("PROOF_FOREST_MAX_PER_ACTOR_INFLIGHT"),
		MaxPerActorQueued:   envPositiveInt("PROOF_FOREST_MAX_PER_ACTOR_QUEUED"),
		CooldownStrikes:     envPositiveInt("PROOF_FOREST_TIMEOUT_STRIKES"),
		CooldownWindow:      envPositiveDuration("PROOF_FOREST_TIMEOUT_WINDOW"),
		CooldownDuration:    envPositiveDuration("PROOF_FOREST_TIMEOUT_COOLDOWN"),
	}

	srv, err := server.NewWithWorkspaces(
		embeddedAssets,
		wsRoot,
		server.WithAuthenticator(authenticator),
		server.WithStoreConfig(storeCfg),
		server.WithQueueConfig(queueCfg),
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
