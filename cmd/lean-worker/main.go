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
	"strings"
	"syscall"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/buildinfo"
	"github.com/mobiusone-org/proof-forest/internal/lean"
	"github.com/mobiusone-org/proof-forest/internal/prover"
)

func runHealthcheckProbe(listenAddr string) int {
	_, port, err := net.SplitHostPort(strings.TrimSpace(listenAddr))
	if err != nil || port == "" {
		port = "8421"
	}
	if _, ok := prover.ProbeWorkerInfo("http://127.0.0.1:" + port); !ok {
		return 1
	}
	return 0
}

// lean-worker is the isolated Lean 4 Worker API v1 daemon.
// It runs inside a sandboxed container with no external network access, keeping a configurable
// pool of `proof-forest-extractor` subprocesses warm in memory, resolving workspace imports and
// proof mutations locally, and returning HTTP 503 immediately when all slots are busy so
// fair queueing remains centralized in the API server.
func main() {
	showVersion := flag.Bool("version", false, "Print version, revision, license, and source URL and exit")
	addr := flag.String("addr", "0.0.0.0:8421", "HTTP listen address inside worker container")
	leanModeFlag := flag.String("lean-mode", "", "Worker mode: proof-only (default) | full")
	envIDFlag := flag.String("env-id", "", "Optional environment ID advertised in /v1/info (or set PROOF_FOREST_ENV_ID)")
	envLabelFlag := flag.String("env-label", "", "Optional base toolchain display name (e.g. 'Lean 4.37.1', without policy/profile suffixes; or set PROOF_FOREST_ENV_LABEL)")
	extractorBin := flag.String("extractor-bin", "", "Optional precompiled proof-forest-extractor binary path")
	procsFlag := flag.Int("procs", 0, "Number of persistent Lean extractor subprocesses (or set LEAN_WORKER_PROCS)")
	healthcheck := flag.Bool("healthcheck", false, "Probe local /v1/info and exit 0 if healthy")
	flag.Parse()

	if *showVersion {
		fmt.Println(buildinfo.Current("").FormatCLI("lean-worker"))
		return
	}

	if *healthcheck {
		os.Exit(runHealthcheckProbe(*addr))
	}

	if err := prover.ConfigureWorkerRequestLimitFromEnv(); err != nil {
		log.Fatalf("lean-worker invalid request limit: %v", err)
	}
	lean.ConfigureWorkerFromEnv(*extractorBin, *procsFlag)
	if strings.TrimSpace(*envIDFlag) != "" || strings.TrimSpace(*envLabelFlag) != "" {
		id := strings.TrimSpace(*envIDFlag)
		if id == "" {
			id = prover.EnvString("PROOF_FOREST_ENV_ID")
		}
		lbl := strings.TrimSpace(*envLabelFlag)
		if lbl == "" {
			lbl = prover.EnvString("PROOF_FOREST_ENV_LABEL")
		}
		lean.SetEnvironmentIdentity(id, lbl)
	}

	rawMode := strings.TrimSpace(*leanModeFlag)
	if rawMode == "" {
		rawMode = lean.EnvString("PROOF_FOREST_LEAN_MODE")
	}
	mode, err := lean.NormalizeLeanMode(rawMode)
	if err != nil {
		log.Fatalf("lean-worker invalid mode: %v", err)
	}
	if mode == lean.LeanModeFull && lean.EnvString("PROOF_FOREST_WORKER_SLIM") == "1" {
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
	log.Printf("warming up %d persistent Lean 4 worker slot(s) [%s] using %s (%s)...", procs, mode, st.LeanPath, st.LeanVersion)
	if err := lean.WarmupLocalWorkerSync(); err != nil {
		log.Fatalf("lean-worker warmup failed: %v", err)
	}

	adapter := lean.NewDaemonAdapter()
	info := adapter.Info(context.Background())
	log.Printf("Lean 4 Worker API v%s ready: env=%s (%s) %d slot(s) [%s]",
		info.ProtocolVersion, info.Environment.ID, info.Environment.DisplayName, info.WorkerSlots, info.Environment.ExecutionPolicy)

	handler := prover.NewWorkerHTTPHandler(adapter)

	ln, err := net.Listen("tcp", *addr)
	if err != nil {
		log.Fatalf("failed to listen on %s: %v", *addr, err)
	}
	fmt.Printf("lean-worker listening on http://%s (env=%s, %d slots) [%s] (%s)\n",
		ln.Addr().String(), info.Environment.ID, info.WorkerSlots, info.EngineMode, info.LeanVersion)
	httpSrv := &http.Server{
		Handler:           handler,
		ReadHeaderTimeout: 10 * time.Second,
		ReadTimeout:       30 * time.Second,
		WriteTimeout:      lean.RecommendedHTTPWriteTimeout(),
		IdleTimeout:       120 * time.Second,
	}
	defer lean.ShutdownWorkerPool()

	sigCh := make(chan os.Signal, 1)
	signal.Notify(sigCh, os.Interrupt, syscall.SIGTERM)
	go func() {
		<-sigCh
		shutCtx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
		defer cancel()
		_ = httpSrv.Shutdown(shutCtx)
		lean.ShutdownWorkerPool()
	}()

	if err := httpSrv.Serve(ln); err != nil && err != http.ErrServerClosed {
		lean.ShutdownWorkerPool()
		log.Fatalf("lean-worker server error: %v", err)
	}
}
