// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package main

import (
	"context"
	"flag"
	"fmt"
	"log"
	"net"
	"net/http"
	"os"
	"os/signal"
	"path/filepath"
	"runtime"
	"strings"
	"syscall"
	"time"

	"github.com/mobiusone-org/proof-forest/examples"
	"github.com/mobiusone-org/proof-forest/internal/buildinfo"
	"github.com/mobiusone-org/proof-forest/internal/lean"
	"github.com/mobiusone-org/proof-forest/internal/prover"
	"github.com/mobiusone-org/proof-forest/internal/server"
	"github.com/mobiusone-org/proof-forest/internal/vcs"
	"github.com/mobiusone-org/proof-forest/internal/verify"
	"github.com/mobiusone-org/proof-forest/web"
)

func firstNonEmpty(flagVal, envName string) string {
	if v := strings.TrimSpace(flagVal); v != "" {
		return v
	}
	return prover.EnvString(envName)
}

func parseOptionalBool(raw string) (*bool, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return nil, nil
	}
	switch strings.ToLower(trimmed) {
	case "1", "true", "yes", "on":
		v := true
		return &v, nil
	case "0", "false", "no", "off":
		v := false
		return &v, nil
	default:
		return nil, fmt.Errorf("expected boolean value (true|false), got %q", raw)
	}
}

func checkRemovedEnvVars() error {
	for _, removed := range [][2]string{
		{"PROOF_FOREST_AUTH_MODE", "AUTH_MODE"},
		{"PROOF_FOREST_TRUSTED_PROXY_CIDRS", "TRUSTED_PROXY_CIDRS"},
	} {
		if prover.EnvString(removed[0]) != "" {
			return fmt.Errorf("environment variable %s has been removed; use %s instead", removed[0], removed[1])
		}
	}
	return nil
}

func mustParseOptionalLimitEnv(name string, scale int64) (int64, bool) {
	val, unlim, set, err := prover.ParseOptionalLimitEnv(name)
	if err != nil {
		log.Fatalf("invalid %s configuration: %v", name, err)
	}
	if !set {
		return 0, false
	}
	if unlim {
		return -1, true
	}
	return int64(val) * scale, true
}

func resolveConfiguredWorkerURLs(workersCSV, legacyLeanWorkerCSV string) string {
	if urls := prover.ParseWorkerURLList(workersCSV); len(urls) > 0 {
		return strings.Join(urls, ",")
	}
	return strings.Join(prover.ParseWorkerURLList(legacyLeanWorkerCSV), ",")
}

func main() {
	if len(os.Args) > 1 && os.Args[1] == "verify" {
		sigCtx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
		code := verify.RunCLI(sigCtx, os.Args[2:], os.Stdout, os.Stderr)
		stop()
		os.Exit(code)
	}

	showVersion := flag.Bool("version", false, "Print version, revision, license, and source URL and exit")
	addr := flag.String("addr", "127.0.0.1:8420", "HTTP listen address")
	bindAddrFlag := flag.String("bind-addr", "", "External/host bind address when running inside a container (or set PROOF_FOREST_BIND_ADDR)")
	leanModeFlag := flag.String("lean-mode", "", "Local Lean backend mode: proof-only (default) | full (single-user loopback only)")
	authModeFlag := flag.String("auth-mode", "", "Authentication mode: none (default on loopback) | public (stateless playground) | proxy (or set AUTH_MODE)")
	trustedProxyCIDRs := flag.String("trusted-proxy-cidrs", "", "Comma-separated trusted reverse proxy CIDRs for proxy auth / X-Forwarded-* (or set TRUSTED_PROXY_CIDRS)")
	proxyUserHeader := flag.String("proxy-user-header", "", "Authenticated user header trusted in proxy mode (default X-Forwarded-User, or set PROOF_FOREST_PROXY_USER_HEADER)")
	proxyDisplayHeader := flag.String("proxy-display-header", "", "Optional display-name header trusted in proxy mode for owner labels, e.g. X-Forwarded-Preferred-Username (or set PROOF_FOREST_PROXY_DISPLAY_HEADER)")
	authLoginURLFlag := flag.String("auth-login-url", "", "Optional sign-in navigation URL in proxy mode (e.g. /oauth2/sign_in, or set PROOF_FOREST_AUTH_LOGIN_URL)")
	authLogoutURLFlag := flag.String("auth-logout-url", "", "Optional sign-out navigation URL in proxy mode (e.g. /oauth2/sign_out, or set PROOF_FOREST_AUTH_LOGOUT_URL)")
	uiExtensionURLFlag := flag.String("ui-extension-url", "", "Optional same-origin UI extension ES module path, e.g. /ext/integration.js (or set PROOF_FOREST_UI_EXTENSION_URL)")
	sourceURLFlag := flag.String("source-url", "", "Optional public source repository URL for AGPL-3.0 Section 13 notice (or set PROOF_FOREST_SOURCE_URL)")
	allowPublicPlayground := flag.Bool("allow-public-playground", false, "Allow unauthenticated stateless playground access in proxy mode (or set PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND=1)")
	allowPublicGitHubFlag := flag.String("allow-public-github", "", "Allow unauthenticated external GitHub repository snapshots (?gh=owner/repo): true|false (default false in proxy mode, true in public mode; or set PROOF_FOREST_ALLOW_PUBLIC_GITHUB)")
	allowPublicListingFlag := flag.String("allow-public-listing", "", "Allow server-wide public workspace listing in shared auth modes (true|false, default true, or set PROOF_FOREST_ALLOW_PUBLIC_LISTING)")
	allowUnrestrictedWorkers := flag.Bool("allow-unrestricted-workers", false, "Allow isolated unrestricted prover workers (e.g. Mathlib, Rocq) in self-hosted proxy or local mode (or set PROOF_FOREST_ALLOW_UNRESTRICTED_WORKERS=1)")
	allowInsecureNone := flag.Bool("allow-insecure-none", false, "Explicitly permit AUTH_MODE=none on non-loopback hosts (or set PROOF_FOREST_ALLOW_INSECURE_NONE=1)")
	allowInsecureHTTP := flag.Bool("allow-insecure-http", false, "Explicitly permit plain HTTP on non-loopback proxy requests (or set PROOF_FOREST_ALLOW_INSECURE_HTTP=1)")
	allowedHosts := flag.String("allowed-hosts", "", "Comma-separated allowed Host headers or .domain suffixes (or set PROOF_FOREST_ALLOWED_HOSTS)")
	workersFlag := flag.String("workers", "", "Comma-separated prover worker URLs (or set PROOF_FOREST_WORKERS)")
	workerURL := flag.String("lean-worker", "", "Optional URL of isolated lean-worker container (or set LEAN_WORKER_URL)")
	defaultEnvFlag := flag.String("default-env", "", "Optional default prover environment ID (or set PROOF_FOREST_DEFAULT_ENV)")
	extractorBin := flag.String("extractor-bin", "", "Optional path to precompiled proof-forest-extractor binary (or set PROOF_FOREST_EXTRACTOR_BIN)")
	workspacesFlag := flag.String("workspaces", "", "Persistent server workspaces root directory (or set PROOF_FOREST_WORKSPACES_DIR)")
	cacheFlushFlag := flag.String("cache-flush-interval", "", "Write-behind .forest-cache periodic flush interval, e.g. 15s (or set PROOF_FOREST_CACHE_FLUSH_INTERVAL)")
	secretsDirFlag := flag.String("secrets-dir", "", "Encrypted VCS credentials vault directory (or set PROOF_FOREST_SECRETS_DIR)")
	gitAllowedHostsFlag := flag.String("git-allowed-hosts", "", "Comma-separated private/on-prem Git hosts allowed through SSRF guard (or set PROOF_FOREST_GIT_ALLOWED_HOSTS)")
	gitRestrictHostsFlag := flag.String("git-restrict-hosts", "", "Comma-separated allowlist of permitted outbound Git hosts or .domain suffixes (or set PROOF_FOREST_GIT_RESTRICT_HOSTS)")
	gitSharedCfgFlag := flag.String("git-shared-config", "", "Path to server-shared Git credentials JSON file (or set PROOF_FOREST_GIT_SHARED_CONFIG)")
	flag.Parse()

	sourceURL, srcURLErr := server.ValidateSourceURL(firstNonEmpty(*sourceURLFlag, "PROOF_FOREST_SOURCE_URL"))
	if srcURLErr != nil {
		log.Fatalf("invalid PROOF_FOREST_SOURCE_URL / -source-url: %v", srcURLErr)
	}
	if *showVersion {
		fmt.Println(buildinfo.Current(sourceURL).FormatCLI("proof-forest"))
		return
	}

	if err := checkRemovedEnvVars(); err != nil {
		log.Fatal(err)
	}

	rawWorkerURLs := resolveConfiguredWorkerURLs(
		firstNonEmpty(*workersFlag, "PROOF_FOREST_WORKERS"),
		firstNonEmpty(*workerURL, "LEAN_WORKER_URL"),
	)
	if err := prover.ConfigureWorkerRequestLimitFromEnv(); err != nil {
		log.Fatalf("invalid worker request limit configuration: %v", err)
	}
	lean.ConfigureWorkerFromEnv(*extractorBin, 0)

	rawMode := firstNonEmpty(*leanModeFlag, "PROOF_FOREST_LEAN_MODE")
	rawAllowedHosts := firstNonEmpty(*allowedHosts, "PROOF_FOREST_ALLOWED_HOSTS")
	effectiveBindAddr := firstNonEmpty(*bindAddrFlag, "PROOF_FOREST_BIND_ADDR")
	if effectiveBindAddr == "" {
		effectiveBindAddr = *addr
	}

	authCfg := server.AuthConfig{
		Mode:                     firstNonEmpty(*authModeFlag, "AUTH_MODE"),
		TrustedProxyCIDRs:        firstNonEmpty(*trustedProxyCIDRs, "TRUSTED_PROXY_CIDRS"),
		ProxyUserHeader:          firstNonEmpty(*proxyUserHeader, "PROOF_FOREST_PROXY_USER_HEADER"),
		ProxyDisplayHeader:       firstNonEmpty(*proxyDisplayHeader, "PROOF_FOREST_PROXY_DISPLAY_HEADER"),
		LoginURL:                 firstNonEmpty(*authLoginURLFlag, "PROOF_FOREST_AUTH_LOGIN_URL"),
		LogoutURL:                firstNonEmpty(*authLogoutURLFlag, "PROOF_FOREST_AUTH_LOGOUT_URL"),
		AllowPublicPlayground:    *allowPublicPlayground || prover.EnvBool("PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND"),
		AllowUnrestrictedWorkers: *allowUnrestrictedWorkers || prover.EnvBool("PROOF_FOREST_ALLOW_UNRESTRICTED_WORKERS"),
		AllowInsecureNone:        *allowInsecureNone || prover.EnvBool("PROOF_FOREST_ALLOW_INSECURE_NONE"),
		AllowInsecureHTTP:        *allowInsecureHTTP || prover.EnvBool("PROOF_FOREST_ALLOW_INSECURE_HTTP"),
	}

	validatedMode, validatedAuthCfg, mErr := server.ValidateStartupConfig(rawMode, effectiveBindAddr, rawAllowedHosts, authCfg)
	if mErr != nil {
		log.Fatalf("invalid server configuration: %v", mErr)
	}
	uiExtensionURL, uiExtErr := server.ValidateUIExtensionURL(firstNonEmpty(*uiExtensionURLFlag, "PROOF_FOREST_UI_EXTENSION_URL"))
	if uiExtErr != nil {
		log.Fatalf("invalid PROOF_FOREST_UI_EXTENSION_URL / -ui-extension-url: %v", uiExtErr)
	}
	authenticator, aErr := server.NewAuthenticator(validatedAuthCfg)
	if aErr != nil {
		log.Fatalf("failed to initialize authenticator: %v", aErr)
	}
	if err := lean.SetLeanMode(validatedMode); err != nil {
		log.Fatalf("failed to configure Lean mode: %v", err)
	}

	reg := prover.NewRegistry()
	allowUnres := validatedAuthCfg.AllowUnrestrictedWorkers || validatedMode == lean.LeanModeFull
	reg.SetAllowUnrestricted(allowUnres)
	reg.SetDefaultEnvironmentID(firstNonEmpty(*defaultEnvFlag, "PROOF_FOREST_DEFAULT_ENV"))
	reg.SetRemoteHTTPTimeoutFunc(lean.RecommendedRemoteHTTPTimeout)

	if rawWorkerURLs != "" {
		reg.SetRemoteWorkerURLs(rawWorkerURLs)
		// Fail fast if a remote worker reports `unrestricted` while server policy disallows unrestricted workers.
		if !allowUnres {
			for _, u := range reg.RemoteWorkerURLs() {
				if info, ok := prover.ProbeWorkerInfo(u); ok && info.Environment.ExecutionPolicy == prover.PolicyUnrestricted {
					log.Fatalf("remote worker %s is running in unrestricted mode (%s), which is disallowed unless PROOF_FOREST_ALLOW_UNRESTRICTED_WORKERS=true (in AUTH_MODE=proxy) or local --lean-mode=full", u, info.Environment.ID)
				}
			}
		}
	} else {
		reg.RegisterLocalAdapter(lean.NewLocalAdapter())
		lean.WarmupWorker()
	}

	wsRoot := firstNonEmpty(*workspacesFlag, "PROOF_FOREST_WORKSPACES_DIR")
	if wsRoot == "" && validatedAuthCfg.Mode != server.AuthModePublic {
		if workDir, err := os.Getwd(); err == nil && workDir != "" {
			wsRoot = filepath.Join(workDir, "workspaces")
		}
	}

	storeCfg := server.DefaultStoreConfig(validatedAuthCfg.Mode)
	storeCfg.LegacyOwner = prover.EnvString("PROOF_FOREST_LEGACY_OWNER")
	if maxWS := prover.EnvPositiveInt("PROOF_FOREST_MAX_WORKSPACES_PER_USER"); maxWS > 0 {
		storeCfg.MaxWorkspacesPerOwner = maxWS
	}
	if maxPub := prover.EnvPositiveInt("PROOF_FOREST_MAX_PUBLIC_LISTED"); maxPub > 0 {
		storeCfg.MaxPublicListed = maxPub
	}
	if maxFiles, ok := mustParseOptionalLimitEnv("PROOF_FOREST_MAX_WORKSPACE_FILES", 1); ok {
		storeCfg.MaxFilesPerWorkspace = int(maxFiles)
	}
	if maxBytes, ok := mustParseOptionalLimitEnv("PROOF_FOREST_MAX_WORKSPACE_MB", 1<<20); ok {
		storeCfg.MaxWorkspaceBytes = maxBytes
	}
	if allowPub, pubErr := parseOptionalBool(firstNonEmpty(*allowPublicListingFlag, "PROOF_FOREST_ALLOW_PUBLIC_LISTING")); pubErr != nil {
		log.Fatalf("invalid PROOF_FOREST_ALLOW_PUBLIC_LISTING / -allow-public-listing: %v", pubErr)
	} else {
		storeCfg.AllowPublicListing = allowPub
	}

	queueCfg := server.QueueConfig{
		MaxConcurrency:      prover.EnvPositiveInt("PROOF_FOREST_MAX_CONCURRENT_ELAB"),
		MaxQueueDepth:       prover.EnvPositiveInt("PROOF_FOREST_MAX_QUEUE_DEPTH"),
		MaxPerActorInFlight: prover.EnvPositiveInt("PROOF_FOREST_MAX_PER_ACTOR_INFLIGHT"),
		MaxPerActorQueued:   prover.EnvPositiveInt("PROOF_FOREST_MAX_PER_ACTOR_QUEUED"),
		CooldownStrikes:     prover.EnvPositiveInt("PROOF_FOREST_TIMEOUT_STRIKES"),
		CooldownWindow:      prover.EnvPositiveDuration("PROOF_FOREST_TIMEOUT_WINDOW"),
		CooldownDuration:    prover.EnvPositiveDuration("PROOF_FOREST_TIMEOUT_COOLDOWN"),
	}

	sharedGitRules, gErr := vcs.LoadSharedRulesFromJSON(firstNonEmpty(*gitSharedCfgFlag, "PROOF_FOREST_GIT_SHARED_CONFIG"))
	if gErr != nil {
		log.Fatalf("invalid shared Git credentials configuration: %v", gErr)
	}
	vcsCfg := server.VCSConfig{
		SecretsDir:          firstNonEmpty(*secretsDirFlag, "PROOF_FOREST_SECRETS_DIR"),
		MasterKeyRaw:        prover.EnvString("PROOF_FOREST_SECRET_KEY"),
		AllowedGitHostsCSV:  firstNonEmpty(*gitAllowedHostsFlag, "PROOF_FOREST_GIT_ALLOWED_HOSTS"),
		RestrictGitHostsCSV: firstNonEmpty(*gitRestrictHostsFlag, "PROOF_FOREST_GIT_RESTRICT_HOSTS"),
		SharedRules:         sharedGitRules,
	}
	if maxGitBytes, ok := mustParseOptionalLimitEnv("PROOF_FOREST_MAX_GIT_WORKSPACE_MB", 1<<20); ok {
		vcsCfg.MaxGitWorkspaceBytes = maxGitBytes
	}
	if rawAmb := prover.EnvString("PROOF_FOREST_GIT_AMBIENT"); rawAmb != "" {
		ambVal := prover.EnvBool("PROOF_FOREST_GIT_AMBIENT")
		vcsCfg.AllowAmbient = &ambVal
	}

	allowPublicGitHub, ghPolErr := parseOptionalBool(firstNonEmpty(*allowPublicGitHubFlag, "PROOF_FOREST_ALLOW_PUBLIC_GITHUB"))
	if ghPolErr != nil {
		log.Fatalf("invalid PROOF_FOREST_ALLOW_PUBLIC_GITHUB / -allow-public-github: %v", ghPolErr)
	}

	serverOpts := []server.ServerOption{
		server.WithAuthenticator(authenticator),
		server.WithStoreConfig(storeCfg),
		server.WithProverRegistry(reg),
		server.WithQueueConfig(queueCfg),
		server.WithVCSConfig(vcsCfg),
		server.WithGitHubConfig(server.GitHubConfig{
			Token:                prover.EnvString("PROOF_FOREST_GITHUB_TOKEN"),
			AllowUnauthenticated: allowPublicGitHub,
		}),
		server.WithUIExtensionURL(uiExtensionURL),
		server.WithSourceURL(sourceURL),
	}
	if rawFlush := strings.TrimSpace(*cacheFlushFlag); rawFlush != "" {
		flushDur, fErr := time.ParseDuration(rawFlush)
		if fErr != nil || flushDur < 0 {
			log.Fatalf("invalid -cache-flush-interval %q: expected non-negative duration (e.g. 15s)", rawFlush)
		}
		serverOpts = append(serverOpts, server.WithForestCacheFlushInterval(flushDur))
	}

	srv, err := server.NewWithWorkspaces(
		examples.FS(),
		wsRoot,
		serverOpts...,
	)
	if err != nil {
		log.Fatalf("failed to initialize workspaces directory %q: %v", wsRoot, err)
	}
	srv.AddAllowedHosts(*addr, effectiveBindAddr)
	srv.AddAllowedHosts(rawAllowedHosts)
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, web.FS())

	ln, err := net.Listen("tcp", *addr)
	if err != nil {
		log.Fatalf("failed to listen on %s: %v", *addr, err)
	}

	snap := reg.Snapshot(context.Background())
	goArch := runtime.GOOS + "/" + runtime.GOARCH
	backendSummary := snap.PrimaryMode
	if len(snap.Environments) > 1 {
		backendSummary = fmt.Sprintf("%s (+%d envs)", snap.PrimaryMode, len(snap.Environments)-1)
	}

	fmt.Printf("╭──────────────────────────────────────────────────────────╮\n")
	fmt.Printf("│  Proof Forest // Interactive Derivation Engine           │\n")
	fmt.Printf("├──────────────────────────────────────────────────────────┤\n")
	fmt.Printf("│  URL      : http://%-37s │\n", ln.Addr().String())
	fmt.Printf("│  Platform : %-44s │\n", goArch)
	fmt.Printf("│  Backend  : %-44s │\n", backendSummary)
	fmt.Printf("│  Auth     : %-44s │\n", validatedAuthCfg.Mode)
	fmt.Printf("╰──────────────────────────────────────────────────────────╯\n")

	httpSrv := &http.Server{
		Handler:           mux,
		ReadHeaderTimeout: 10 * time.Second,
		ReadTimeout:       30 * time.Second,
		WriteTimeout:      lean.RecommendedHTTPWriteTimeout(),
		IdleTimeout:       120 * time.Second,
	}

	sigCtx, stopSignals := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stopSignals()

	serveErr := make(chan error, 1)
	go func() {
		if err := httpSrv.Serve(ln); err != nil && err != http.ErrServerClosed {
			serveErr <- err
		}
		close(serveErr)
	}()

	select {
	case err := <-serveErr:
		shutCtx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
		_ = srv.Shutdown(shutCtx)
		cancel()
		lean.ShutdownWorkerPool()
		if err != nil {
			log.Fatalf("server error: %v", err)
		}
	case <-sigCtx.Done():
		stopSignals()
		shutCtx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
		defer cancel()
		_ = httpSrv.Shutdown(shutCtx)
		_ = srv.Shutdown(shutCtx)
		lean.ShutdownWorkerPool()
	}
}
