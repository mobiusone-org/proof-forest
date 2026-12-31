// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"go/parser"
	"go/token"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/prover"
	"github.com/mobiusone-org/proof-forest/internal/vcs"
)

func TestSecurityGuardStaticHeadersHostAllowlistAndWorkerIsolation(t *testing.T) {
	rootFS, webSub := fixtureAssetsFS(t)
	srv, mux := newTestServer(t, t.TempDir())

	// 1. Static assets serve ETag + 304 Not Modified + Cache-Control: no-cache + strict CSP + X-Frame-Options: DENY
	for _, webPath := range []string{"/", "/styles.css", "/js/theme-init.js", "/js/app.js"} {
		recWeb := httptest.NewRecorder()
		mux.ServeHTTP(recWeb, newLoopbackReq(http.MethodGet, webPath, nil, ""))
		if recWeb.Code != http.StatusOK || recWeb.Body.Len() == 0 {
			t.Fatalf("GET %s failed: status=%d len=%d", webPath, recWeb.Code, recWeb.Body.Len())
		}
		if cc := recWeb.Header().Get("Cache-Control"); cc != "no-cache" {
			t.Fatalf("GET %s expected Cache-Control=no-cache, got %q", webPath, cc)
		}
		etag := recWeb.Header().Get("ETag")
		if etag == "" {
			t.Fatalf("GET %s expected non-empty ETag", webPath)
		}
		condReq := newLoopbackReq(http.MethodGet, webPath, nil, "")
		condReq.Header.Set("If-None-Match", etag)
		condRec := httptest.NewRecorder()
		mux.ServeHTTP(condRec, condReq)
		if condRec.Code != http.StatusNotModified {
			t.Fatalf("GET %s with matching If-None-Match expected 304, got %d", webPath, condRec.Code)
		}

		csp := recWeb.Header().Get("Content-Security-Policy")
		for _, requiredDirective := range []string{
			"script-src 'self'",
			"object-src 'none'",
			"base-uri 'none'",
			"frame-ancestors 'none'",
		} {
			if !strings.Contains(csp, requiredDirective) {
				t.Fatalf("GET %s CSP %q missing %q", webPath, csp, requiredDirective)
			}
		}
		if strings.Contains(csp, "script-src 'self' 'unsafe-inline'") {
			t.Fatalf("script-src must not allow 'unsafe-inline': %q", csp)
		}
		if xfo := recWeb.Header().Get("X-Frame-Options"); xfo != "DENY" {
			t.Fatalf("expected X-Frame-Options=DENY, got %q", xfo)
		}
	}

	// 2. Reject text/plain POST
	recPlain := httptest.NewRecorder()
	mux.ServeHTTP(recPlain, newLoopbackReq(http.MethodPost, "/api/elaborate", strings.NewReader("{}"), "text/plain"))
	if recPlain.Code != http.StatusUnsupportedMediaType {
		t.Fatalf("expected 415 for text/plain POST, got %d", recPlain.Code)
	}

	// 3. Reject cross-origin Origin header
	crossReq := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
		"filename": "A.lean",
		"source":   "theorem a : True := by trivial\n",
	})
	crossReq.Header.Set("Origin", "https://evil.example")
	recCross := httptest.NewRecorder()
	mux.ServeHTTP(recCross, crossReq)
	if recCross.Code != http.StatusForbidden {
		t.Fatalf("expected 403 for cross-origin Origin, got %d", recCross.Code)
	}

	// 4. Reject non-loopback Host header
	badHostReq := newJSONReq(t, http.MethodGet, "/api/status", nil)
	badHostReq.Host = "evil-rebind.example:8420"
	recHost := httptest.NewRecorder()
	mux.ServeHTTP(recHost, badHostReq)
	if recHost.Code != http.StatusForbidden {
		t.Fatalf("expected 403 for disallowed Host header, got %d", recHost.Code)
	}

	// 5. Reject unwritable workspace directory on startup instead of silently falling back to /tmp
	blockingFile := filepath.Join(t.TempDir(), "not-a-directory")
	if err := os.WriteFile(blockingFile, []byte("x"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := NewWithWorkspaces(rootFS, filepath.Join(blockingFile, "sub")); err == nil {
		t.Fatalf("expected NewWithWorkspaces to return error when workspacesDir cannot be created")
	}

	// 6. Lateral HTTP access from any registered remote worker sandbox IP to `/api/*` is blocked with 403
	srv.Registry().SetRemoteWorkerURLs("http://198.51.100.42:8421,http://198.51.100.99:8421")
	for _, workerPeer := range []string{"198.51.100.42:54321", "198.51.100.99:54322"} {
		lateralReq := newLoopbackReq(http.MethodGet, "/api/workspaces", nil, "")
		lateralReq.RemoteAddr = workerPeer
		recLateral := httptest.NewRecorder()
		mux.ServeHTTP(recLateral, lateralReq)
		if recLateral.Code != http.StatusForbidden || !strings.Contains(recLateral.Body.String(), "worker sandbox") {
			t.Fatalf("expected 403 Forbidden for lateral request from worker IP %s, got %d (%s)", workerPeer, recLateral.Code, recLateral.Body.String())
		}
	}
	srv.Registry().SetRemoteWorkerURLs("")

	// 7. Local LAN / reverse-proxy Host allowlist, default-port Origin normalization, and Sec-Fetch-Site guard
	lanSrv, err := NewWithWorkspaces(rootFS, t.TempDir(), WithProverAdapter(defaultMockAdapter()))
	if err != nil {
		t.Fatal(err)
	}
	lanSrv.AddAllowedHosts("0.0.0.0:8420")
	lanSrv.AddAllowedHosts("192.168.1.10, [fd00::1]:8420, .local, 0.0.0.0, ::, *")
	lanMux := http.NewServeMux()
	lanSrv.RegisterRoutes(lanMux, webSub)

	for _, allowedHost := range []string{"127.0.0.1:8420", "192.168.1.10:8420", "[fd00::1]:8420", "macbook.local:8420"} {
		req := httptest.NewRequest(http.MethodGet, "/api/status", nil)
		req.Host = allowedHost
		rec := httptest.NewRecorder()
		lanMux.ServeHTTP(rec, req)
		if rec.Code != http.StatusOK {
			t.Fatalf("expected Host %q to be allowed, got %d (%s)", allowedHost, rec.Code, rec.Body.String())
		}
	}

	for _, deniedHost := range []string{"local:8420", "evillocal:8420", "192.168.1.99:8420"} {
		req := httptest.NewRequest(http.MethodGet, "/api/status", nil)
		req.Host = deniedHost
		rec := httptest.NewRecorder()
		lanMux.ServeHTTP(rec, req)
		if rec.Code != http.StatusForbidden {
			t.Fatalf("expected Host %q to be rejected with 403, got %d", deniedHost, rec.Code)
		}
	}

	// Cross-site GET (no Origin header, Sec-Fetch-Site: cross-site) is blocked even on an allowed LAN Host
	crossFetchGet := httptest.NewRequest(http.MethodGet, "/api/workspaces", nil)
	crossFetchGet.Host = "192.168.1.10:8420"
	crossFetchGet.Header.Set("Sec-Fetch-Site", "cross-site")
	recCrossGet := httptest.NewRecorder()
	lanMux.ServeHTTP(recCrossGet, crossFetchGet)
	if recCrossGet.Code != http.StatusForbidden {
		t.Fatalf("expected 403 for Sec-Fetch-Site: cross-site GET, got %d", recCrossGet.Code)
	}

	// Same-origin HTTPS behind reverse proxy with or without explicit :443 in Host succeeds; mismatched port or null Origin fails
	for _, hostHdr := range []string{"macbook.local", "macbook.local:443"} {
		req := httptest.NewRequest(http.MethodPost, "/api/elaborate", strings.NewReader(`{"filename":"A.lean","source":"theorem a : True := by trivial\n"}`))
		req.Host = hostHdr
		req.Header.Set("Content-Type", "application/json")
		req.Header.Set("Origin", "https://macbook.local")
		req.Header.Set("Sec-Fetch-Site", "same-origin")
		rec := httptest.NewRecorder()
		lanMux.ServeHTTP(rec, req)
		if rec.Code != http.StatusOK {
			t.Fatalf("expected same-origin HTTPS POST (Host=%q) to succeed, got %d: %s", hostHdr, rec.Code, rec.Body.String())
		}
	}

	for _, badOrigin := range []string{"https://macbook.local:8443", "null"} {
		req := httptest.NewRequest(http.MethodPost, "/api/elaborate", strings.NewReader(`{"filename":"A.lean","source":"theorem a : True := by trivial\n"}`))
		req.Host = "macbook.local"
		req.Header.Set("Content-Type", "application/json")
		req.Header.Set("Origin", badOrigin)
		rec := httptest.NewRecorder()
		lanMux.ServeHTTP(rec, req)
		if rec.Code != http.StatusForbidden {
			t.Fatalf("expected Origin %q against Host macbook.local to fail with 403, got %d", badOrigin, rec.Code)
		}
	}
}

func TestStatusCachingCoalescingAndFieldRedaction(t *testing.T) {
	var healthHits atomic.Int32
	workerSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path == "/healthz" {
			healthHits.Add(1)
			w.Header().Set("Content-Type", "application/json")
			_, _ = w.Write([]byte(`{"ok":true,"engineMode":"lean4-proof-only","leanMode":"proof-only","leanDetected":true,"workerActive":true,"workerSlots":4,"busySlots":1,"leanPath":"/opt/lean/bin/lean","leanVersion":"4.29.0","goArch":"arm64"}`))
			return
		}
		http.NotFound(w, r)
	}))
	defer workerSrv.Close()

	reg := prover.NewRegistry()
	reg.SetRemoteWorkerURLs(workerSrv.URL)

	// 1. Unauthenticated visitor on a closed `proxy` server (`canExecute: false`):
	//    triggers 0 worker `/v1/info` or `/healthz` calls and leaks no URLs, paths, arch, or version strings.
	authClosed, err := NewAuthenticator(AuthConfig{
		Mode:                  AuthModeProxy,
		AllowPublicPlayground: false,
	})
	if err != nil {
		t.Fatal(err)
	}
	closedSrv, closedMux := newTestServer(t, t.TempDir(), WithAuthenticator(authClosed), WithStoreConfig(StoreConfig{SharedMode: true}), WithProverRegistry(reg))
	closedSrv.AddAllowedHosts("127.0.0.1:8420,proof.example.edu")

	recClosed := httptest.NewRecorder()
	closedMux.ServeHTTP(recClosed, newProxyReq(t, http.MethodGet, "/api/status", "", nil))
	if recClosed.Code != http.StatusOK {
		t.Fatalf("closed proxy /api/status got %d", recClosed.Code)
	}
	if got := healthHits.Load(); got != 0 {
		t.Fatalf("expected 0 worker /healthz calls for unauthenticated closed-proxy caller, got %d", got)
	}
	var closedFields map[string]any
	if err := json.Unmarshal(recClosed.Body.Bytes(), &closedFields); err != nil {
		t.Fatalf("decode closed status: %v", err)
	}
	for _, forbidden := range []string{"workerUrl", "leanPath", "goArch", "workerSlots", "busySlots", "workerActive", "leanVersion", "environments", "defaultEnvironmentId"} {
		if _, exists := closedFields[forbidden]; exists {
			t.Fatalf("closed proxy /api/status leaked %q: %s", forbidden, recClosed.Body.String())
		}
	}

	// 2. Consecutive `/api/status` calls with `canExecute: true` hit worker `/healthz` once within TTL
	//    and omit `workerUrl`, `leanPath`, `goArch`, `workerSlots`, `busySlots`, and `workerActive`.
	authOpen, err := NewAuthenticator(AuthConfig{
		Mode:                  AuthModeProxy,
		AllowPublicPlayground: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	openSrv, openMux := newTestServer(t, t.TempDir(), WithAuthenticator(authOpen), WithStoreConfig(StoreConfig{SharedMode: true}), WithProverRegistry(reg))
	openSrv.AddAllowedHosts("127.0.0.1:8420,proof.example.edu")

	for i := 0; i < 6; i++ {
		rec := httptest.NewRecorder()
		openMux.ServeHTTP(rec, newProxyReq(t, http.MethodGet, "/api/status", "alice@example.edu", nil))
		if rec.Code != http.StatusOK {
			t.Fatalf("call %d /api/status got %d", i+1, rec.Code)
		}
		var fields map[string]any
		if err := json.Unmarshal(rec.Body.Bytes(), &fields); err != nil {
			t.Fatalf("decode status: %v", err)
		}
		for _, forbidden := range []string{"workerUrl", "leanPath", "goArch", "workerSlots", "busySlots", "workerActive"} {
			if _, exists := fields[forbidden]; exists {
				t.Fatalf("/api/status leaked internal field %q: %s", forbidden, rec.Body.String())
			}
		}
		if fields["engineMode"] != "lean4-proof-only" || fields["leanVersion"] != "4.29.0" {
			t.Fatalf("unexpected /api/status payload: %+v", fields)
		}
	}
	if got := healthHits.Load(); got != 1 {
		t.Fatalf("expected 6 /api/status calls to produce 1 worker /healthz request via TTL cache, got %d", got)
	}

	// 3. Concurrent cold-cache `/api/status` burst coalesces onto a single `/healthz` probe.
	var slowHealthHits atomic.Int32
	slowWorkerSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path == "/healthz" {
			slowHealthHits.Add(1)
			time.Sleep(40 * time.Millisecond)
			w.Header().Set("Content-Type", "application/json")
			_, _ = w.Write([]byte(`{"ok":true,"engineMode":"lean4-proof-only","leanMode":"proof-only","leanDetected":true,"workerActive":true,"workerSlots":4,"busySlots":0,"leanVersion":"4.29.0"}`))
			return
		}
		http.NotFound(w, r)
	}))
	defer slowWorkerSrv.Close()

	reg.SetRemoteWorkerURLs(slowWorkerSrv.URL)
	var wg sync.WaitGroup
	const burst = 20
	errCh := make(chan error, burst)
	for i := 0; i < burst; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			rec := httptest.NewRecorder()
			openMux.ServeHTTP(rec, newProxyReq(t, http.MethodGet, "/api/status", "alice@example.edu", nil))
			if rec.Code != http.StatusOK {
				errCh <- fmt.Errorf("concurrent /api/status got %d", rec.Code)
			}
		}()
	}
	wg.Wait()
	close(errCh)
	for err := range errCh {
		t.Fatal(err)
	}
	if got := slowHealthHits.Load(); got != 1 {
		t.Fatalf("expected %d concurrent cold-cache /api/status calls to coalesce into 1 worker /healthz probe, got %d", burst, got)
	}
}

func TestMutateAPIStaleConflictPersistenceAndContextCancel(t *testing.T) {
	wsDir := t.TempDir()
	_, mux := newTestServer(t, wsDir)

	// 1. Stale `sourceHash` on POST /api/mutate is rejected with HTTP 409 Conflict
	staleRec := httptest.NewRecorder()
	mux.ServeHTTP(staleRec, newJSONReq(t, http.MethodPost, "/api/mutate", prover.MutateRequest{
		Filename:   "Inline.lean",
		Source:     "theorem t : True := by sorry\n",
		SourceHash: "00000000000000000000000000000000",
		Operation:  "add_theorem",
		DeclKind:   "theorem",
		DeclName:   "other",
		Goal:       "True",
	}))
	if staleRec.Code != http.StatusConflict {
		t.Fatalf("expected HTTP 409 Conflict for stale sourceHash, got %d (%s)", staleRec.Code, staleRec.Body.String())
	}

	// 2. Owner POST /api/mutate persists updated source on disk via `SaveSourceOnly` while leaving `.proof-forest.json` sidecar untouched
	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newJSONReq(t, http.MethodPost, "/api/workspaces", map[string]string{"title": "Mutate Persist"}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("create workspace failed: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var createdWs WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &createdWs)
	wsID := createdWs.ID

	origSrc := "theorem keep_open : True := by\n  sorry\n"
	recSave := httptest.NewRecorder()
	mux.ServeHTTP(recSave, newJSONReq(t, http.MethodPut, "/api/workspaces/"+wsID+"/files", map[string]any{
		"files": []map[string]any{{
			"path":   "Check.lean",
			"source": origSrc,
			"layout": &prover.SidecarLayout{
				Version:     1,
				TreeOffsets: map[string]prover.Vec2{"keep_open": {X: 180, Y: -90}},
			},
			"updateLayout": true,
		}},
		"activeFile": "Check.lean",
		"elaborate":  false,
		"setActive":  true,
	}))
	if recSave.Code != http.StatusOK {
		t.Fatalf("save Check.lean failed: %d %s", recSave.Code, recSave.Body.String())
	}

	recMut := httptest.NewRecorder()
	mux.ServeHTTP(recMut, newJSONReq(t, http.MethodPost, "/api/mutate", prover.MutateRequest{
		WorkspaceID: wsID,
		Filename:    "Check.lean",
		Source:      origSrc,
		SourceHash:  prover.ComputeSourceHash(origSrc),
		Operation:   "add_theorem",
		DeclKind:    "theorem",
		DeclName:    "added_after",
		Goal:        "True",
	}))
	if recMut.Code != http.StatusOK {
		t.Fatalf("POST /api/mutate failed: %d %s", recMut.Code, recMut.Body.String())
	}
	var mutOut prover.MutateResponse
	if err := json.Unmarshal(recMut.Body.Bytes(), &mutOut); err != nil || !mutOut.Persisted {
		t.Fatalf("expected persisted=true on owner mutate, got %+v err=%v", mutOut, err)
	}
	if _, err := os.Stat(filepath.Join(wsDir, wsID, "Check.proof-forest.json")); err != nil {
		t.Fatalf("expected Check.proof-forest.json sidecar preserved after server source mutation: %v", err)
	}
	diskAfterMut, err := os.ReadFile(filepath.Join(wsDir, wsID, "Check.lean"))
	if err != nil || !strings.Contains(string(diskAfterMut), "theorem added_after") {
		t.Fatalf("expected mutated source persisted to Check.lean, got %q err=%v", string(diskAfterMut), err)
	}

	// 3. Canceled request context on POST /api/mutate never persists mutated source onto disk
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	mutReq := newJSONReq(t, http.MethodPost, "/api/mutate", prover.MutateRequest{
		WorkspaceID: wsID,
		Filename:    "Check.lean",
		Source:      string(diskAfterMut),
		SourceHash:  prover.ComputeSourceHash(string(diskAfterMut)),
		Operation:   "add_theorem",
		DeclKind:    "theorem",
		DeclName:    "should_not_persist",
		Goal:        "True",
	}).WithContext(ctx)
	mux.ServeHTTP(httptest.NewRecorder(), mutReq)

	onDisk, rErr := os.ReadFile(filepath.Join(wsDir, wsID, "Check.lean"))
	if rErr != nil {
		t.Fatalf("read Check.lean: %v", rErr)
	}
	if strings.Contains(string(onDisk), "should_not_persist") {
		t.Fatalf("expected canceled mutate request not to overwrite Check.lean on disk, got:\n%s", string(onDisk))
	}
}

func TestMutateWorkerFailuresNeverOverwriteDiskFile(t *testing.T) {
	wsDir := t.TempDir()
	origSrc := "theorem precious_proof : True := by\n  sorry\n"

	var callSeq atomic.Int32
	var nextErr atomic.Pointer[error]

	disp := funcAdapter(func(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
		n := callSeq.Add(1)
		// Fail on the 2nd elaboration (the patched candidate source) so we verify mid-mutation failure safety!
		if n >= 2 {
			if ep := nextErr.Load(); ep != nil && *ep != nil {
				return nil, *ep
			}
		}
		cleanSource := in.Source
		sorryPos := strings.Index(cleanSource, "sorry")
		holeEnd := sorryPos + 5
		if sorryPos < 0 {
			sorryPos = 0
			holeEnd = 0
		}
		return &prover.ProofForest{
			EngineMode: "lean4-proof-only",
			Source:     cleanSource,
			Trees: []prover.DerivationTree{{
				ID:        "tree_precious_proof",
				Name:      "precious_proof",
				DeclKind:  "theorem",
				Statement: "True",
				Verdict:   "incomplete",
				RootID:    "tree_precious_proof_r",
				Nodes: []*prover.DerivationNode{{
					ID:       "tree_precious_proof_r",
					TreeID:   "tree_precious_proof",
					Goal:     "True",
					GoalHead: "True",
					Status:   "open",
					Hole:     &prover.GoalHole{Kind: "sorry", StartByte: sorryPos, EndByte: holeEnd, Indent: 2},
				}},
			}},
		}, nil
	})

	_, mux := newTestServer(t, wsDir, WithProverAdapter(disp), WithQueueConfig(QueueConfig{CooldownStrikes: 10}))

	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newJSONReq(t, http.MethodPost, "/api/workspaces", map[string]string{"title": "Precious Lab"}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("create workspace failed: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var createdWs WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &createdWs)
	wsID := createdWs.ID

	// Save initial file + sidecar layout onto disk
	recSave := httptest.NewRecorder()
	mux.ServeHTTP(recSave, newJSONReq(t, http.MethodPut, "/api/workspaces/"+wsID+"/files", map[string]any{
		"files": []map[string]any{{
			"path":   "Precious.lean",
			"source": origSrc,
			"layout": &prover.SidecarLayout{
				Version:     1,
				TreeOffsets: map[string]prover.Vec2{"precious_proof": {X: 250, Y: -120}},
			},
			"updateLayout": true,
		}},
		"activeFile": "Precious.lean",
		"elaborate":  false,
		"setActive":  true,
	}))
	if recSave.Code != http.StatusOK {
		t.Fatalf("initial save failed: %d %s", recSave.Code, recSave.Body.String())
	}

	cases := []struct {
		name     string
		err      error
		wantCode int
	}{
		{"worker_timeout", prover.ErrWorkerTimeout, http.StatusGatewayTimeout},
		{"worker_memory_limit", prover.ErrWorkerMemoryLimit, http.StatusUnprocessableEntity},
		{"toolchain_missing", prover.ErrToolchainNotFound, http.StatusServiceUnavailable},
		{"worker_crash", fmt.Errorf("%w: broken pipe to lean-worker", prover.ErrWorkerUnavailable), http.StatusServiceUnavailable},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			callSeq.Store(0)
			e := tc.err
			nextErr.Store(&e)

			rec := httptest.NewRecorder()
			mux.ServeHTTP(rec, newJSONReq(t, http.MethodPost, "/api/mutate", prover.MutateRequest{
				WorkspaceID: wsID,
				Filename:    "Precious.lean",
				Source:      origSrc,
				SourceHash:  prover.ComputeSourceHash(origSrc),
				Operation:   "apply_tactic",
				NodeID:      "tree_precious_proof_r",
				ActionID:    "intro",
				Tactic:      "intro h_corrupt",
			}))
			if rec.Code != tc.wantCode {
				t.Fatalf("%s: expected HTTP %d, got %d (%s)", tc.name, tc.wantCode, rec.Code, rec.Body.String())
			}

			diskBytes, rErr := os.ReadFile(filepath.Join(wsDir, wsID, "Precious.lean"))
			if rErr != nil {
				t.Fatalf("read Precious.lean: %v", rErr)
			}
			if string(diskBytes) != origSrc {
				t.Fatalf("%s overwrote Precious.lean on disk!\ngot:  %q\nwant: %q", tc.name, string(diskBytes), origSrc)
			}
			if _, sErr := os.Stat(filepath.Join(wsDir, wsID, "Precious.proof-forest.json")); sErr != nil {
				t.Fatalf("%s lost sidecar Precious.proof-forest.json: %v", tc.name, sErr)
			}
		})
	}
}

func TestGetWorkspaceElaborateFalseSkipsDispatcher(t *testing.T) {
	var dispatchCount atomic.Int32
	rootFS, webSub := fixtureAssetsFS(t)
	srv, err := NewWithWorkspaces(rootFS, t.TempDir(), WithProverAdapter(funcAdapter(
		func(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
			dispatchCount.Add(1)
			return syntheticForest(in.Filename, in.Source), nil
		},
	)))
	if err != nil {
		t.Fatal(err)
	}
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	for _, query := range []string{"?elaborate=false", "?elaborate=0", "?file=TypeSafety/Progress.lean&elaborate=false"} {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newLoopbackReq(http.MethodGet, "/api/workspaces/04-type-safety"+query, nil, ""))
		if rec.Code != http.StatusOK {
			t.Fatalf("GET /api/workspaces/04-type-safety%s failed: status=%d body=%s", query, rec.Code, rec.Body.String())
		}
		var snap WorkspaceSnapshot
		if err := json.Unmarshal(rec.Body.Bytes(), &snap); err != nil {
			t.Fatalf("unmarshal snapshot (%s): %v", query, err)
		}
		if snap.Forest != nil {
			t.Fatalf("expected Forest==nil for %s, got %+v", query, snap.Forest)
		}
		if len(snap.Files) != 3 {
			t.Fatalf("expected all 3 workspace files returned for %s, got %d", query, len(snap.Files))
		}
		if strings.Contains(query, "Progress.lean") && snap.ActiveFile != "TypeSafety/Progress.lean" {
			t.Fatalf("expected ActiveFile=TypeSafety/Progress.lean, got %q", snap.ActiveFile)
		}
	}
	if got := dispatchCount.Load(); got != 0 {
		t.Fatalf("expected 0 worker dispatches for elaborate=false queries, got %d", got)
	}

	// Default GET (no elaborate query) preserves backward compatibility and elaborates synchronously
	recDefault := httptest.NewRecorder()
	mux.ServeHTTP(recDefault, newLoopbackReq(http.MethodGet, "/api/workspaces/04-type-safety", nil, ""))
	if recDefault.Code != http.StatusOK {
		t.Fatalf("default GET failed: status=%d body=%s", recDefault.Code, recDefault.Body.String())
	}
	var defaultSnap WorkspaceSnapshot
	if err := json.Unmarshal(recDefault.Body.Bytes(), &defaultSnap); err != nil {
		t.Fatalf("unmarshal default snapshot: %v", err)
	}
	if defaultSnap.Forest == nil || dispatchCount.Load() != 1 {
		t.Fatalf("expected default GET to elaborate once (forest=%v dispatches=%d)", defaultSnap.Forest, dispatchCount.Load())
	}
}

func TestServerPackageNeverImportsLean(t *testing.T) {
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatalf("ReadDir: %v", err)
	}
	fset := token.NewFileSet()
	checked := 0
	for _, ent := range entries {
		if ent.IsDir() || !strings.HasSuffix(ent.Name(), ".go") {
			continue
		}
		f, pErr := parser.ParseFile(fset, ent.Name(), nil, parser.ImportsOnly)
		if pErr != nil {
			t.Fatalf("ParseFile(%s): %v", ent.Name(), pErr)
		}
		checked++
		for _, imp := range f.Imports {
			pathVal, _ := strconv.Unquote(imp.Path.Value)
			if pathVal == "github.com/mobiusone-org/proof-forest/internal/lean" ||
				strings.HasPrefix(pathVal, "github.com/mobiusone-org/proof-forest/internal/lean/") ||
				pathVal == "proof-forest/internal/lean" ||
				strings.HasPrefix(pathVal, "proof-forest/internal/lean/") {
				t.Fatalf("internal/server/%s imports engine-specific package %q; server must remain prover-agnostic", ent.Name(), pathVal)
			}
		}
	}
	if checked == 0 {
		t.Fatalf("expected >=1 .go file in internal/server")
	}
}

func TestMultiWorkerCatalogEnvironmentRoutingAndCapabilityGuards(t *testing.T) {
	var stdHits, mathlibHits, rocqHits atomic.Int32

	makeMockWorkerServer := func(env prover.EnvironmentInfo, hits *atomic.Int32) *httptest.Server {
		ad := &customMockWorkerAdapter{env: env, hits: hits}
		return httptest.NewServer(prover.NewWorkerHTTPHandler(ad))
	}

	stdSrv := makeMockWorkerServer(prover.EnvironmentInfo{
		ID:              "lean4-4.36.0-std",
		Language:        "lean4",
		DisplayName:     "Lean 4.36.0",
		EngineVersion:   "Lean 4.36.0",
		EngineMode:      "lean4-proof-only",
		Extensions:      []string{".lean"},
		ExecutionPolicy: prover.PolicyProofOnly,
		Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
	}, &stdHits)
	defer stdSrv.Close()

	mathlibSrv := makeMockWorkerServer(prover.EnvironmentInfo{
		ID:              "lean4-4.37.1-mathlib",
		Language:        "lean4",
		DisplayName:     "Lean 4.37.1",
		EngineVersion:   "Lean 4.37.1",
		EngineMode:      "lean4-kernel",
		Extensions:      []string{".lean"},
		ExecutionPolicy: prover.PolicyUnrestricted,
		Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
	}, &mathlibHits)
	defer mathlibSrv.Close()

	rocqSrv := makeMockWorkerServer(prover.EnvironmentInfo{
		ID:              "rocq-9.0",
		Language:        "rocq",
		DisplayName:     "Rocq 9.0",
		EngineVersion:   "Rocq 9.0",
		EngineMode:      "rocq-kernel",
		Extensions:      []string{".v"},
		ExecutionPolicy: prover.PolicyUnrestricted,
		Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: false},
	}, &rocqHits)
	defer rocqSrv.Close()

	reg := prover.NewRegistry()
	reg.SetAllowUnrestricted(true)
	reg.SetRemoteWorkerURLs(strings.Join([]string{stdSrv.URL, mathlibSrv.URL, rocqSrv.URL}, ","))

	_, mux := newTestServer(t, t.TempDir(), WithProverRegistry(reg))

	// 1. `/api/status` exposes all 3 environments cleanly
	recSt := httptest.NewRecorder()
	mux.ServeHTTP(recSt, newJSONReq(t, http.MethodGet, "/api/status", nil))
	if recSt.Code != http.StatusOK {
		t.Fatalf("/api/status failed: %d %s", recSt.Code, recSt.Body.String())
	}
	var st StatusResponse
	if err := json.Unmarshal(recSt.Body.Bytes(), &st); err != nil {
		t.Fatalf("decode StatusResponse: %v", err)
	}
	if len(st.Environments) != 3 || st.DefaultEnvironmentID != "lean4-4.36.0-std" {
		t.Fatalf("expected 3 environments with default lean4-4.36.0-std, got %+v", st)
	}

	// 2. Creating a workspace with `environmentId: "rocq-9.0"` creates `Main.v` and routes to `rocq-9.0`
	recCreateRocq := httptest.NewRecorder()
	mux.ServeHTTP(recCreateRocq, newJSONReq(t, http.MethodPost, "/api/workspaces", map[string]string{
		"title":         "Rocq Lab",
		"environmentId": "rocq-9.0",
	}))
	if recCreateRocq.Code != http.StatusCreated {
		t.Fatalf("create Rocq workspace failed: %d %s", recCreateRocq.Code, recCreateRocq.Body.String())
	}
	var rocqSnap WorkspaceSnapshot
	_ = json.Unmarshal(recCreateRocq.Body.Bytes(), &rocqSnap)
	if rocqSnap.EnvironmentID != "rocq-9.0" || rocqSnap.ActiveFile != "Main.v" || rocqHits.Load() != 1 {
		t.Fatalf("expected Main.v elaborated once on rocq-9.0, got env=%q active=%q hits=%d",
			rocqSnap.EnvironmentID, rocqSnap.ActiveFile, rocqHits.Load())
	}

	// Capability guard: `rocq-9.0` has `capabilities.mutate: false` -> `POST /api/mutate` returns 501 Not Implemented
	recRocqMut := httptest.NewRecorder()
	mux.ServeHTTP(recRocqMut, newJSONReq(t, http.MethodPost, "/api/mutate", prover.MutateRequest{
		WorkspaceID: rocqSnap.ID,
		Filename:    "Main.v",
		Source:      rocqSnap.Files[0].Source,
		Operation:   "add_theorem",
		DeclName:    "nope",
		Goal:        "True",
	}))
	if recRocqMut.Code != http.StatusNotImplemented {
		t.Fatalf("expected 501 Not Implemented for Tier-2 non-mutable environment, got %d (%s)", recRocqMut.Code, recRocqMut.Body.String())
	}

	// 3. Lean workspace starts on default `lean4-4.36.0-std`, then switches to `lean4-4.37.1-mathlib` via PATCH
	recCreateLean := httptest.NewRecorder()
	mux.ServeHTTP(recCreateLean, newJSONReq(t, http.MethodPost, "/api/workspaces", map[string]string{
		"title": "Mathlib Upgrade",
	}))
	var leanSnap WorkspaceSnapshot
	_ = json.Unmarshal(recCreateLean.Body.Bytes(), &leanSnap)
	if stdHits.Load() != 1 || mathlibHits.Load() != 0 {
		t.Fatalf("expected default Lean workspace to hit std worker once, got std=%d mathlib=%d", stdHits.Load(), mathlibHits.Load())
	}

	recSwitch := httptest.NewRecorder()
	mux.ServeHTTP(recSwitch, newJSONReq(t, http.MethodPatch, "/api/workspaces/"+leanSnap.ID, map[string]any{
		"environmentId": "lean4-4.37.1-mathlib",
		"elaborate":     true,
	}))
	if recSwitch.Code != http.StatusOK {
		t.Fatalf("PATCH workspace environmentId failed: %d %s", recSwitch.Code, recSwitch.Body.String())
	}
	var switchedSnap WorkspaceSnapshot
	_ = json.Unmarshal(recSwitch.Body.Bytes(), &switchedSnap)
	if switchedSnap.EnvironmentID != "lean4-4.37.1-mathlib" || mathlibHits.Load() != 1 {
		t.Fatalf("expected PATCH to switch to lean4-4.37.1-mathlib and elaborate on mathlib worker, got env=%q hits=%d",
			switchedSnap.EnvironmentID, mathlibHits.Load())
	}
	if switchedSnap.Forest == nil || switchedSnap.Forest.EnvironmentID != "lean4-4.37.1-mathlib" {
		t.Fatalf("expected returned forest tagged with lean4-4.37.1-mathlib, got %+v", switchedSnap.Forest)
	}

	// Forking preserves `environmentId`
	recFork := httptest.NewRecorder()
	mux.ServeHTTP(recFork, newJSONReq(t, http.MethodPost, "/api/workspaces/"+leanSnap.ID+"/fork", map[string]any{}))
	var forkedSnap WorkspaceSnapshot
	_ = json.Unmarshal(recFork.Body.Bytes(), &forkedSnap)
	if forkedSnap.EnvironmentID != "lean4-4.37.1-mathlib" {
		t.Fatalf("expected forked workspace to inherit environmentId=lean4-4.37.1-mathlib, got %q", forkedSnap.EnvironmentID)
	}

	// 4. In `AUTH_MODE=proxy` with `AllowPublicPlayground=true`, anonymous visitors see `unrestricted`
	// environments decorated as `restricted: true` (`SIGN IN`) in the catalog while default environment
	// selection and `/api/elaborate` + `/api/mutate` execution remain strictly restricted to `proof-only`.
	proxyAuth, authErr := NewAuthenticator(AuthConfig{
		Mode:                     AuthModeProxy,
		TrustedProxyCIDRs:        "127.0.0.0/8,::1/128",
		ProxyUserHeader:          "X-Forwarded-User",
		AllowPublicPlayground:    true,
		AllowUnrestrictedWorkers: true,
	})
	if authErr != nil {
		t.Fatalf("NewAuthenticator(proxy): %v", authErr)
	}
	_, proxyMux := newTestServer(t, t.TempDir(), WithAuthenticator(proxyAuth), WithProverRegistry(reg))

	anonStReq := newJSONReq(t, http.MethodGet, "/api/status", nil)
	anonStReq.RemoteAddr = "127.0.0.1:4242"
	anonStReq.Header.Set("X-Forwarded-Proto", "https")
	recAnonSt := httptest.NewRecorder()
	proxyMux.ServeHTTP(recAnonSt, anonStReq)
	var anonSt StatusResponse
	if err := json.Unmarshal(recAnonSt.Body.Bytes(), &anonSt); err != nil {
		t.Fatalf("decode anonymous StatusResponse: %v", err)
	}
	if anonSt.DefaultEnvironmentID != "lean4-4.36.0-std" ||
		anonSt.EngineMode != "lean4-proof-only" ||
		anonSt.LeanMode != prover.PolicyProofOnly ||
		!anonSt.LeanDetected ||
		anonSt.LeanVersion != "Lean 4.36.0" {
		t.Fatalf("expected anonymous default status fields to stay strictly proof-only, got %+v", anonSt)
	}
	if len(anonSt.Environments) != 3 {
		t.Fatalf("expected anonymous catalog to list 3 environments (1 proof-only + 2 restricted), got %+v", anonSt.Environments)
	}
	byID := make(map[string]prover.EnvironmentInfo, len(anonSt.Environments))
	for _, env := range anonSt.Environments {
		byID[env.ID] = env
	}
	if stdEnv := byID["lean4-4.36.0-std"]; stdEnv.Restricted || stdEnv.RestrictionBadge != "" || stdEnv.RestrictionMessage != "" {
		t.Fatalf("expected proof-only environment to stay unrestricted for anonymous visitor, got %+v", stdEnv)
	}
	for _, tc := range []struct {
		id      string
		wantMsg string
	}{
		{id: "lean4-4.37.1-mathlib", wantMsg: "Sign in to use Lean 4.37.1 · Mathlib."},
		{id: "rocq-9.0", wantMsg: "Sign in to use Rocq 9.0."},
	} {
		gotEnv, ok := byID[tc.id]
		if !ok {
			t.Fatalf("expected restricted environment %q in anonymous /api/status, got %+v", tc.id, anonSt.Environments)
		}
		if !gotEnv.Restricted || gotEnv.RestrictionBadge != "SIGN IN" || gotEnv.RestrictionMessage != tc.wantMsg {
			t.Fatalf("unexpected restriction decoration on %q: %+v", tc.id, gotEnv)
		}
	}

	// Even if the registry's configured default (and first) worker is `unrestricted`, anonymous `/api/status`
	// must never pick an `unrestricted` environment as `DefaultEnvironmentID` or report `LeanMode == "full"`.
	regUnresFirst := prover.NewRegistry()
	regUnresFirst.SetAllowUnrestricted(true)
	regUnresFirst.SetDefaultEnvironmentID("lean4-4.37.1-mathlib")
	regUnresFirst.SetRemoteWorkerURLs(strings.Join([]string{mathlibSrv.URL, stdSrv.URL}, ","))
	_, proxyUnresFirstMux := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithProverRegistry(regUnresFirst),
		WithStatusDecorator(func(_ *http.Request, p Principal, st *StatusResponse) {
			if !p.Authenticated {
				for i := range st.Environments {
					if st.Environments[i].Restricted {
						st.Environments[i].RestrictionBadge = "SSO"
					}
				}
			}
		}),
	)
	recUnresFirst := httptest.NewRecorder()
	anonUnresFirstReq := newJSONReq(t, http.MethodGet, "/api/status", nil)
	anonUnresFirstReq.RemoteAddr = "127.0.0.1:4242"
	anonUnresFirstReq.Header.Set("X-Forwarded-Proto", "https")
	proxyUnresFirstMux.ServeHTTP(recUnresFirst, anonUnresFirstReq)
	var anonUnresFirstSt StatusResponse
	if err := json.Unmarshal(recUnresFirst.Body.Bytes(), &anonUnresFirstSt); err != nil {
		t.Fatalf("decode fallback StatusResponse: %v", err)
	}
	if anonUnresFirstSt.DefaultEnvironmentID != "lean4-4.36.0-std" ||
		anonUnresFirstSt.EngineMode != "lean4-proof-only" ||
		anonUnresFirstSt.LeanMode != prover.PolicyProofOnly ||
		anonUnresFirstSt.LeanVersion != "Lean 4.36.0" {
		t.Fatalf("expected anonymous fallback away from unrestricted default to proof-only, got %+v", anonUnresFirstSt)
	}
	if len(anonUnresFirstSt.Environments) != 2 || !anonUnresFirstSt.Environments[0].Restricted || anonUnresFirstSt.Environments[0].RestrictionBadge != "SSO" {
		t.Fatalf("expected WithStatusDecorator to observe and customize restricted environments, got %+v", anonUnresFirstSt.Environments)
	}

	// When the configured `proof-only` default worker is offline while an `unrestricted` worker is online,
	// anonymous `/api/status` must report `engineMode == "no-kernel"` and `leanDetected == false` rather
	// than leaking the online `unrestricted` worker's `engineMode`, while composing `· Full` from clean
	// base `DisplayName` ("Lean 4.37.1").
	regOfflineDefault := prover.NewRegistry()
	regOfflineDefault.SetAllowUnrestricted(true)
	regOfflineDefault.SetDefaultEnvironmentID("lean4-offline-std")
	regOfflineDefault.RegisterLocalAdapter(&customMockWorkerAdapter{
		offline: true,
		env: prover.EnvironmentInfo{
			ID:              "lean4-offline-std",
			Language:        "lean4",
			DisplayName:     "Lean 4.36.0",
			EngineVersion:   "Lean 4.36.0",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyProofOnly,
		},
	})
	regOfflineDefault.RegisterLocalAdapter(&customMockWorkerAdapter{
		env: prover.EnvironmentInfo{
			ID:              "lean4-4.37.1-full",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean 4.37.1",
			EngineMode:      "lean4-kernel",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyUnrestricted,
		},
	})
	_, proxyOfflineMux := newTestServer(t, t.TempDir(), WithAuthenticator(proxyAuth), WithProverRegistry(regOfflineDefault))
	recOfflineSt := httptest.NewRecorder()
	anonOfflineReq := newJSONReq(t, http.MethodGet, "/api/status", nil)
	anonOfflineReq.RemoteAddr = "127.0.0.1:4242"
	anonOfflineReq.Header.Set("X-Forwarded-Proto", "https")
	proxyOfflineMux.ServeHTTP(recOfflineSt, anonOfflineReq)
	var anonOfflineSt StatusResponse
	if err := json.Unmarshal(recOfflineSt.Body.Bytes(), &anonOfflineSt); err != nil {
		t.Fatalf("decode offline-default StatusResponse: %v", err)
	}
	if anonOfflineSt.DefaultEnvironmentID != "lean4-offline-std" ||
		anonOfflineSt.EngineMode != "no-kernel" ||
		anonOfflineSt.LeanDetected {
		t.Fatalf("expected offline proof-only default not to leak unrestricted engineMode, got %+v", anonOfflineSt)
	}
	if len(anonOfflineSt.Environments) != 2 ||
		anonOfflineSt.Environments[0].RestrictionMessage != "Sign in to use Lean 4.37.1 · Full." {
		t.Fatalf("expected Lean 4.37.1 · Full restrictionMessage on unrestricted worker, got %+v", anonOfflineSt.Environments)
	}

	mathlibHitsBeforeAnon := mathlibHits.Load()
	anonElabReq := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
		"environmentId": "lean4-4.37.1-mathlib",
		"filename":      "Main.lean",
		"source":        "theorem t : True := trivial\n",
	})
	anonElabReq.RemoteAddr = "127.0.0.1:4242"
	anonElabReq.Header.Set("X-Forwarded-Proto", "https")
	recAnonElab := httptest.NewRecorder()
	proxyMux.ServeHTTP(recAnonElab, anonElabReq)
	if recAnonElab.Code != http.StatusUnauthorized {
		t.Fatalf("expected 401 Unauthorized when anonymous visitor requests unrestricted worker on /api/elaborate, got %d (%s)",
			recAnonElab.Code, recAnonElab.Body.String())
	}

	anonMutReq := newJSONReq(t, http.MethodPost, "/api/mutate", prover.MutateRequest{
		EnvironmentID: "lean4-4.37.1-mathlib",
		Filename:      "Main.lean",
		Source:        "theorem t : True := trivial\n",
		Operation:     "add_theorem",
		DeclName:      "anon_blocked",
		Goal:          "True",
	})
	anonMutReq.RemoteAddr = "127.0.0.1:4242"
	anonMutReq.Header.Set("X-Forwarded-Proto", "https")
	recAnonMut := httptest.NewRecorder()
	proxyMux.ServeHTTP(recAnonMut, anonMutReq)
	if recAnonMut.Code != http.StatusUnauthorized {
		t.Fatalf("expected 401 Unauthorized when anonymous visitor requests unrestricted worker on /api/mutate, got %d (%s)",
			recAnonMut.Code, recAnonMut.Body.String())
	}
	if mathlibHits.Load() != mathlibHitsBeforeAnon {
		t.Fatalf("expected 0 hits on unrestricted worker from rejected anonymous calls, got %d -> %d",
			mathlibHitsBeforeAnon, mathlibHits.Load())
	}

	authedStReq := newJSONReq(t, http.MethodGet, "/api/status", nil)
	authedStReq.RemoteAddr = "127.0.0.1:4242"
	authedStReq.Header.Set("X-Forwarded-Proto", "https")
	authedStReq.Header.Set("X-Forwarded-User", "alice")
	recAuthedSt := httptest.NewRecorder()
	proxyMux.ServeHTTP(recAuthedSt, authedStReq)
	var authedSt StatusResponse
	if err := json.Unmarshal(recAuthedSt.Body.Bytes(), &authedSt); err != nil {
		t.Fatalf("decode authenticated StatusResponse: %v", err)
	}
	for _, env := range authedSt.Environments {
		if env.Restricted {
			t.Fatalf("expected authenticated user to see unrestricted environments unlocked, got %+v", env)
		}
	}

	authedElabReq := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
		"environmentId": "lean4-4.37.1-mathlib",
		"filename":      "Main.lean",
		"source":        "theorem t : True := trivial\n",
	})
	authedElabReq.RemoteAddr = "127.0.0.1:4242"
	authedElabReq.Header.Set("X-Forwarded-Proto", "https")
	authedElabReq.Header.Set("X-Forwarded-User", "alice")
	recAuthedElab := httptest.NewRecorder()
	proxyMux.ServeHTTP(recAuthedElab, authedElabReq)
	if recAuthedElab.Code != http.StatusOK {
		t.Fatalf("expected authenticated proxy user to execute unrestricted worker, got %d (%s)",
			recAuthedElab.Code, recAuthedElab.Body.String())
	}
}

type customMockWorkerAdapter struct {
	env     prover.EnvironmentInfo
	hits    *atomic.Int32
	offline bool
}

func (c *customMockWorkerAdapter) Info(_ context.Context) prover.WorkerInfoResponse {
	env := c.env
	env.Available = !c.offline
	return prover.WorkerInfoResponse{
		OK:              !c.offline,
		ProtocolVersion: prover.ProtocolVersion,
		Environment:     env,
		WorkerActive:    !c.offline,
		WorkerSlots:     2,
		EngineMode:      env.EngineMode,
	}
}

func (c *customMockWorkerAdapter) Elaborate(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
	if c.hits != nil {
		c.hits.Add(1)
	}
	clean := prover.StripEmbeddedLayout(in.Filename, in.Source)
	return &prover.ProofForest{
		EnvironmentID: c.env.ID,
		Language:      c.env.Language,
		FileExt:       c.env.Extensions[0],
		Filename:      in.Filename,
		Source:        clean,
		SourceHash:    prover.ComputeSourceHash(clean),
		EngineMode:    c.env.EngineMode,
		EngineVersion: c.env.EngineVersion,
		Trees:         []prover.DerivationTree{},
	}, nil
}

func (c *customMockWorkerAdapter) Mutate(ctx context.Context, meta prover.DispatchContext, in prover.MutateInput) (*prover.MutateResponse, error) {
	if !c.env.Capabilities.Mutate {
		return nil, prover.ErrMutateUnsupported
	}
	f, err := c.Elaborate(ctx, meta, prover.ElaborateInput{
		AffinityKey: in.AffinityKey,
		Filename:    in.Request.Filename,
		Source:      in.Request.Source,
		Files:       in.Files,
	})
	if err != nil {
		return nil, err
	}
	return &prover.MutateResponse{Forest: f, Summary: "ok"}, nil
}

type dynamicEvalMockAdapter struct {
	env     prover.EnvironmentInfo
	counter atomic.Int32
}

func (d *dynamicEvalMockAdapter) Info(_ context.Context) prover.WorkerInfoResponse {
	env := d.env
	env.Available = true
	return prover.WorkerInfoResponse{
		OK:              true,
		ProtocolVersion: prover.ProtocolVersion,
		Environment:     env,
		WorkerActive:    true,
		WorkerSlots:     2,
		EngineMode:      env.EngineMode,
	}
}

func (d *dynamicEvalMockAdapter) Elaborate(_ context.Context, meta prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
	seq := d.counter.Add(1)
	clean := prover.StripEmbeddedLayout(in.Filename, in.Source)
	return &prover.ProofForest{
		EnvironmentID: d.env.ID,
		Language:      "lean4",
		FileExt:       ".lean",
		Filename:      in.Filename,
		Source:        clean,
		SourceHash:    prover.ComputeSourceHash(clean),
		EngineMode:    d.env.EngineMode,
		EngineVersion: d.env.EngineVersion,
		Trees:         []prover.DerivationTree{},
		Diagnostics: []prover.Diagnostic{{
			Line:     1,
			Column:   1,
			Severity: "info",
			Message:  fmt.Sprintf("eval-run=%d actor=%s", seq, meta.ActorKey),
		}},
	}, nil
}

func (d *dynamicEvalMockAdapter) Mutate(ctx context.Context, meta prover.DispatchContext, in prover.MutateInput) (*prover.MutateResponse, error) {
	f, err := d.Elaborate(ctx, meta, prover.ElaborateInput{
		AffinityKey: in.AffinityKey,
		Filename:    in.Request.Filename,
		Source:      in.Request.Source,
		Files:       in.Files,
	})
	if err != nil {
		return nil, err
	}
	return &prover.MutateResponse{Forest: f, Summary: "mutated"}, nil
}

func TestUnrestrictedForestCacheBypassAndTrailingJSONRejection(t *testing.T) {
	proofOnlyAd := &dynamicEvalMockAdapter{
		env: prover.EnvironmentInfo{
			ID:              "lean4-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean 4.37.1",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyProofOnly,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
	}
	unrestrictedAd := &dynamicEvalMockAdapter{
		env: prover.EnvironmentInfo{
			ID:              "lean4-mathlib",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean 4.37.1",
			EngineMode:      "lean4-kernel",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyUnrestricted,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
	}

	reg := prover.NewRegistry()
	reg.SetAllowUnrestricted(true)
	reg.RegisterLocalAdapter(proofOnlyAd)
	reg.RegisterLocalAdapter(unrestrictedAd)

	auth, err := NewAuthenticator(AuthConfig{
		Mode:                     AuthModeProxy,
		TrustedProxyCIDRs:        "127.0.0.1/32",
		AllowUnrestrictedWorkers: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	srv, mux := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(auth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverRegistry(reg),
		WithEnableForestCache(true),
	)
	srv.AddAllowedHosts("127.0.0.1:8420,proof.example.edu")

	// 1. Trailing JSON tokens after a valid root JSON object are rejected with HTTP 400.
	trailingReq := httptest.NewRequest(http.MethodPost, "/api/elaborate", strings.NewReader(`{"filename":"Main.lean","source":"theorem t : True := trivial"} {"extra":true}`))
	trailingReq.RemoteAddr = "127.0.0.1:42000"
	trailingReq.Host = "127.0.0.1:8420"
	trailingReq.Header.Set("Content-Type", "application/json")
	trailingReq.Header.Set("X-Forwarded-User", "alice")
	recTrailing := httptest.NewRecorder()
	mux.ServeHTTP(recTrailing, trailingReq)
	if recTrailing.Code != http.StatusBadRequest {
		t.Fatalf("expected trailing JSON tokens to be rejected with 400, got %d (%s)", recTrailing.Code, recTrailing.Body.String())
	}

	// 2. `proof-only` caches deterministically across identical elaborations.
	for i := 0; i < 2; i++ {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newProxyReq(t, http.MethodPost, "/api/elaborate", "alice", map[string]string{
			"environmentId": "lean4-proof-only",
			"filename":      "Main.lean",
			"source":        "theorem t : True := trivial\n",
		}))
		if rec.Code != http.StatusOK {
			t.Fatalf("proof-only elaborate %d failed: %d %s", i+1, rec.Code, rec.Body.String())
		}
	}
	if got := proofOnlyAd.counter.Load(); got != 1 {
		t.Fatalf("expected proof-only ForestCache hit after first call (1 worker hit), got %d", got)
	}

	// 3. `unrestricted` bypasses in-memory `ForestCache` so `#eval` re-runs fresh and never leaks across actors.
	var diagMsgs []string
	for _, user := range []string{"alice", "alice", "bob"} {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newProxyReq(t, http.MethodPost, "/api/elaborate", user, map[string]string{
			"environmentId": "lean4-mathlib",
			"filename":      "Eval.lean",
			"source":        "#eval IO.monoMsNow\n",
		}))
		if rec.Code != http.StatusOK {
			t.Fatalf("unrestricted elaborate for %s failed: %d %s", user, rec.Code, rec.Body.String())
		}
		var forest prover.ProofForest
		_ = json.Unmarshal(rec.Body.Bytes(), &forest)
		if len(forest.Diagnostics) != 1 {
			t.Fatalf("expected 1 diagnostic, got %+v", forest.Diagnostics)
		}
		diagMsgs = append(diagMsgs, forest.Diagnostics[0].Message)
	}
	if got := unrestrictedAd.counter.Load(); got != 3 {
		t.Fatalf("expected all 3 unrestricted elaborations to bypass in-memory ForestCache, got %d worker calls", got)
	}
	if !strings.Contains(diagMsgs[2], "actor=user:bob") || diagMsgs[0] == diagMsgs[1] {
		t.Fatalf("expected fresh per-call/per-actor unrestricted diagnostics, got %v", diagMsgs)
	}

	// 4. Publishing an owner's `unrestricted` workspace as `public` still persists `.forest-cache`
	// so unauthenticated zero-compute static link readers receive the pre-verified forest.
	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice", map[string]string{
		"title":         "Mathlib Public Proof",
		"environmentId": "lean4-mathlib",
	}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("create mathlib workspace: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var created WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &created)

	recPublish := httptest.NewRecorder()
	mux.ServeHTTP(recPublish, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+created.ID, "alice", map[string]string{
		"visibility": VisibilityPublic,
	}))
	if recPublish.Code != http.StatusOK {
		t.Fatalf("publish mathlib workspace: %d %s", recPublish.Code, recPublish.Body.String())
	}
	hitsBeforeAnon := unrestrictedAd.counter.Load()

	recAnon := httptest.NewRecorder()
	mux.ServeHTTP(recAnon, newProxyReq(t, http.MethodGet, "/api/workspaces/"+created.ID, "", nil))
	if recAnon.Code != http.StatusOK {
		t.Fatalf("anonymous static read of mathlib public workspace: %d %s", recAnon.Code, recAnon.Body.String())
	}
	var anonSnap WorkspaceSnapshot
	_ = json.Unmarshal(recAnon.Body.Bytes(), &anonSnap)
	if anonSnap.Forest == nil || anonSnap.ElaborationSkipped != "" {
		t.Fatalf("expected static `.forest-cache` hit on public mathlib workspace, got forest=%v skipped=%q", anonSnap.Forest, anonSnap.ElaborationSkipped)
	}
	if unrestrictedAd.counter.Load() != hitsBeforeAnon {
		t.Fatalf("expected zero worker calls on anonymous static public read")
	}
}

func TestBackgroundSourceAutoSaveSkipsElaborationEvenWhenPublic(t *testing.T) {
	ad := &dynamicEvalMockAdapter{
		env: prover.EnvironmentInfo{
			ID:              "lean4-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean 4.37.1",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyProofOnly,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
	}
	reg := prover.NewRegistry()
	reg.RegisterLocalAdapter(ad)

	auth, err := NewAuthenticator(AuthConfig{
		Mode:              AuthModeProxy,
		TrustedProxyCIDRs: "127.0.0.1/32",
	})
	if err != nil {
		t.Fatal(err)
	}
	rootFS, webSub := fixtureAssetsFS(t)
	srv, err := NewWithWorkspaces(
		rootFS,
		t.TempDir(),
		WithAuthenticator(auth),
		WithProverRegistry(reg),
		WithEnableForestCache(false),
	)
	if err != nil {
		t.Fatal(err)
	}
	srv.AddAllowedHosts("proof.example.edu")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice", map[string]string{
		"title": "Auto-Save Public Workspace",
	}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("create workspace: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var created WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &created)

	recPub := httptest.NewRecorder()
	mux.ServeHTTP(recPub, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+created.ID, "alice", map[string]any{
		"visibility": VisibilityPublic,
	}))
	if recPub.Code != http.StatusOK {
		t.Fatalf("publish workspace: %d %s", recPub.Code, recPub.Body.String())
	}

	callsBeforeAutoSave := ad.counter.Load()
	autoSavedSrc := "-- mid-typing unverified draft\ntheorem wip_goal (P : Prop) : P := by\n  sorry\n"

	// Background auto-save (`elaborate: false`) persists source immediately with ZERO kernel calls,
	// even on a `visibility: "public"` workspace.
	recAutoSave := httptest.NewRecorder()
	mux.ServeHTTP(recAutoSave, newProxyReq(t, http.MethodPut, "/api/workspaces/"+created.ID+"/files", "alice", map[string]any{
		"files": []map[string]any{{
			"path":         "Main.lean",
			"source":       autoSavedSrc,
			"updateLayout": true,
		}},
		"activeFile": "Main.lean",
		"elaborate":  false,
		"setActive":  false,
	}))
	if recAutoSave.Code != http.StatusOK {
		t.Fatalf("background auto-save PUT failed: %d %s", recAutoSave.Code, recAutoSave.Body.String())
	}
	if got := ad.counter.Load(); got != callsBeforeAutoSave {
		t.Fatalf("expected background auto-save (`elaborate: false`) to perform 0 kernel calls, got delta=%d", got-callsBeforeAutoSave)
	}

	// Re-opening from another browser/device (`elaborate: false`) immediately resumes the auto-saved source.
	recReload := httptest.NewRecorder()
	mux.ServeHTTP(recReload, newProxyReq(t, http.MethodGet, "/api/workspaces/"+created.ID+"?elaborate=false", "alice", nil))
	if recReload.Code != http.StatusOK {
		t.Fatalf("reload workspace: %d %s", recReload.Code, recReload.Body.String())
	}
	var reloaded WorkspaceSnapshot
	_ = json.Unmarshal(recReload.Body.Bytes(), &reloaded)
	if len(reloaded.Files) != 1 || reloaded.Files[0].Source != autoSavedSrc {
		t.Fatalf("expected reloaded source to match auto-saved edit, got %+v", reloaded.Files)
	}

	// Explicit save & verify (`elaborate: true`) runs the kernel and refreshes the public `.forest-cache`.
	recVerify := httptest.NewRecorder()
	mux.ServeHTTP(recVerify, newProxyReq(t, http.MethodPut, "/api/workspaces/"+created.ID+"/files", "alice", map[string]any{
		"files": []map[string]any{{
			"path":         "Main.lean",
			"source":       autoSavedSrc,
			"updateLayout": false,
		}},
		"activeFile": "Main.lean",
		"elaborate":  true,
		"setActive":  true,
	}))
	if recVerify.Code != http.StatusOK {
		t.Fatalf("explicit verify PUT failed: %d %s", recVerify.Code, recVerify.Body.String())
	}
	if ad.counter.Load() <= callsBeforeAutoSave {
		t.Fatalf("expected explicit `elaborate: true` save to invoke kernel elaboration")
	}

	callsBeforeAnon := ad.counter.Load()
	recAnon := httptest.NewRecorder()
	mux.ServeHTTP(recAnon, newProxyReq(t, http.MethodGet, "/api/workspaces/"+created.ID, "", nil))
	if recAnon.Code != http.StatusOK {
		t.Fatalf("anonymous static read after verify failed: %d %s", recAnon.Code, recAnon.Body.String())
	}
	var anonSnap WorkspaceSnapshot
	_ = json.Unmarshal(recAnon.Body.Bytes(), &anonSnap)
	if anonSnap.Forest == nil || anonSnap.Files[0].Source != autoSavedSrc || ad.counter.Load() != callsBeforeAnon {
		t.Fatalf("expected refreshed zero-compute static public cache after explicit verify")
	}
}

type countingForestCacheStore struct {
	*WorkspaceStore
	reads  atomic.Int64
	writes atomic.Int64
}

func (c *countingForestCacheStore) ReadCachedWorkspaceForest(ctx context.Context, wsID, relPath, wantFilesSig, wantEnvSig string) (json.RawMessage, bool, error) {
	c.reads.Add(1)
	return c.WorkspaceStore.ReadCachedWorkspaceForest(ctx, wsID, relPath, wantFilesSig, wantEnvSig)
}

func (c *countingForestCacheStore) WriteCachedWorkspaceForest(ctx context.Context, wsID string, entry ForestCacheEntry) error {
	c.writes.Add(1)
	return c.WorkspaceStore.WriteCachedWorkspaceForest(ctx, wsID, entry)
}

type versionedMockAdapter struct {
	version string
	calls   atomic.Int64
}

func (a *versionedMockAdapter) Info(_ context.Context) prover.WorkerInfoResponse {
	info := funcAdapter(nil).Info(context.Background())
	info.LeanVersion = a.version
	info.Environment.EngineVersion = a.version
	return info
}

func (a *versionedMockAdapter) Elaborate(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
	a.calls.Add(1)
	return syntheticForest(in.Filename, in.Source), nil
}

func (a *versionedMockAdapter) Mutate(ctx context.Context, meta prover.DispatchContext, in prover.MutateInput) (*prover.MutateResponse, error) {
	return funcAdapter(a.Elaborate).Mutate(ctx, meta, in)
}

type errAuthenticator struct {
	err error
}

func (e errAuthenticator) Mode() string { return AuthModeProxy }
func (e errAuthenticator) ResolveActor(_ *http.Request) RequestActor {
	return RequestActor{Key: "actor:err"}
}
func (e errAuthenticator) ResolvePrincipal(_ *http.Request) (Principal, error) {
	return Principal{}, e.err
}

func TestWriteBehindForestCacheCoalescingShutdownAndAttackSurface(t *testing.T) {
	rootFS, webSub := fixtureAssetsFS(t)
	wsDir := t.TempDir()
	authCfg := AuthConfig{Mode: AuthModeProxy, AllowPublicPlayground: true}
	storeCfg := DefaultStoreConfig(AuthModeProxy)

	baseStore, err := NewWorkspaceStore(rootFS, wsDir, storeCfg)
	if err != nil {
		t.Fatalf("NewWorkspaceStore: %v", err)
	}
	t.Cleanup(func() { _ = baseStore.Close() })
	cStore := &countingForestCacheStore{WorkspaceStore: baseStore}

	auth, err := NewAuthenticator(authCfg)
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}
	adV1 := &versionedMockAdapter{version: "Lean 4.36.0"}
	srv1, err := NewWithWorkspaces(
		rootFS,
		"",
		WithStore(cStore),
		WithAuthenticator(auth),
		WithProverAdapter(adV1),
		WithEnableForestCache(true),
		WithForestCacheFlushInterval(1*time.Hour), // Disable timer ticks during burst test
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces srv1: %v", err)
	}
	srv1.AddAllowedHosts("proof.example.edu")
	mux1 := http.NewServeMux()
	srv1.RegisterRoutes(mux1, webSub)

	// 1. Private workspace rapid edits coalesce in memory with ZERO immediate Store writes.
	recCreate := httptest.NewRecorder()
	mux1.ServeHTTP(recCreate, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice", map[string]any{
		"title": "Alice Private Cache Coalescing",
	}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("create workspace: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var wsSnap WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &wsSnap)
	if wsSnap.Visibility != VisibilityPrivate {
		t.Fatalf("expected private workspace by default, got %q", wsSnap.Visibility)
	}

	var finalSrc string
	for i := 1; i <= 3; i++ {
		finalSrc = fmt.Sprintf("theorem step_%d : True := trivial\n", i)
		recPut := httptest.NewRecorder()
		mux1.ServeHTTP(recPut, newProxyReq(t, http.MethodPut, "/api/workspaces/"+wsSnap.ID+"/files", "alice", map[string]any{
			"files": []map[string]any{{
				"path":         "Main.lean",
				"source":       finalSrc,
				"updateLayout": false,
			}},
			"activeFile": "Main.lean",
			"elaborate":  true,
		}))
		if recPut.Code != http.StatusOK {
			t.Fatalf("PUT edit %d failed: %d %s", i, recPut.Code, recPut.Body.String())
		}
	}
	if got := cStore.writes.Load(); got != 0 {
		t.Fatalf("expected 0 immediate ForestCacheStore writes during rapid edits, got %d", got)
	}

	// Evict L1 cache to prove Read-Your-Own-Writes serves directly from in-memory write-behind buffer.
	srv1.cache = prover.NewForestCache(256, 32<<20)

	callsBeforeRYOW := adV1.calls.Load()
	recRYOW := httptest.NewRecorder()
	mux1.ServeHTTP(recRYOW, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsSnap.ID, "alice", nil))
	if recRYOW.Code != http.StatusOK {
		t.Fatalf("GET RYOW failed: %d %s", recRYOW.Code, recRYOW.Body.String())
	}
	if adV1.calls.Load() != callsBeforeRYOW {
		t.Fatalf("expected Read-Your-Own-Writes hit from pending write-behind buffer without kernel call")
	}

	// Non-owner / playground overlay elaborate on a shared workspace must NEVER stage persistent cache writes.
	recShare := httptest.NewRecorder()
	mux1.ServeHTTP(recShare, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsSnap.ID, "alice", map[string]any{
		"visibility": VisibilityMembers,
	}))
	if recShare.Code != http.StatusOK {
		t.Fatalf("PATCH members failed: %d %s", recShare.Code, recShare.Body.String())
	}
	recOverlay := httptest.NewRecorder()
	mux1.ServeHTTP(recOverlay, newProxyReq(t, http.MethodPost, "/api/elaborate", "bob", map[string]any{
		"workspaceId":    wsSnap.ID,
		"filename":       "Main.lean",
		"source":         "theorem bob_overlay_poison : False := sorry\n",
		"workspaceFiles": map[string]string{"Main.lean": "theorem bob_overlay_poison : False := sorry\n"},
	}))
	if recOverlay.Code != http.StatusOK {
		t.Fatalf("POST overlay elaborate failed: %d %s", recOverlay.Code, recOverlay.Body.String())
	}

	// Graceful node shutdown flushes all coalesced edits for Main.lean in ONE single Store write.
	shutCtx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
	defer cancel()
	if err := srv1.Shutdown(shutCtx); err != nil {
		t.Fatalf("srv1.Shutdown: %v", err)
	}
	if got := cStore.writes.Load(); got != 1 {
		t.Fatalf("expected 4 rapid edits to coalesce into exactly 1 persistent cache write on Shutdown, got %d", got)
	}

	// 2. Simulated node restart (`srv2` with fresh empty L1 cache) hits persisted `.forest-cache` with 0 kernel calls,
	//    and confirm bob's overlay never poisoned alice's cached workspace.
	adRestart := &versionedMockAdapter{version: "Lean 4.36.0"}
	srv2, err := NewWithWorkspaces(
		rootFS,
		wsDir,
		WithStoreConfig(storeCfg),
		WithAuthenticator(auth),
		WithProverAdapter(adRestart),
		WithEnableForestCache(true),
		WithForestCacheFlushInterval(1*time.Hour),
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces srv2: %v", err)
	}
	defer func() { _ = srv2.Shutdown(context.Background()) }()
	srv2.AddAllowedHosts("proof.example.edu")
	mux2 := http.NewServeMux()
	srv2.RegisterRoutes(mux2, webSub)

	recAfterRestart := httptest.NewRecorder()
	mux2.ServeHTTP(recAfterRestart, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsSnap.ID, "alice", nil))
	if recAfterRestart.Code != http.StatusOK {
		t.Fatalf("GET after restart failed: %d %s", recAfterRestart.Code, recAfterRestart.Body.String())
	}
	var restartSnap WorkspaceSnapshot
	_ = json.Unmarshal(recAfterRestart.Body.Bytes(), &restartSnap)
	if restartSnap.Forest == nil || restartSnap.Forest.Source != finalSrc {
		t.Fatalf("expected persisted forest for %q after restart, got %+v", finalSrc, restartSnap.Forest)
	}
	if got := adRestart.calls.Load(); got != 0 {
		t.Fatalf("expected 0 kernel calls on persisted L2 cache hit after restart, got %d", got)
	}

	// 3. Prover toolchain upgrade (`Lean 4.36.0` -> `Lean 4.37.0`) invalidates `EnvSignature` automatically.
	adUpgraded := &versionedMockAdapter{version: "Lean 4.37.0"}
	srv3, err := NewWithWorkspaces(
		rootFS,
		wsDir,
		WithStoreConfig(storeCfg),
		WithAuthenticator(auth),
		WithProverAdapter(adUpgraded),
		WithEnableForestCache(true),
		WithForestCacheFlushInterval(1*time.Hour),
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces srv3: %v", err)
	}
	srv3.AddAllowedHosts("proof.example.edu")
	mux3 := http.NewServeMux()
	srv3.RegisterRoutes(mux3, webSub)

	recUpgraded := httptest.NewRecorder()
	mux3.ServeHTTP(recUpgraded, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsSnap.ID, "alice", nil))
	if recUpgraded.Code != http.StatusOK {
		t.Fatalf("GET after toolchain upgrade failed: %d %s", recUpgraded.Code, recUpgraded.Body.String())
	}
	if got := adUpgraded.calls.Load(); got != 1 {
		t.Fatalf("expected EnvSignature mismatch on toolchain upgrade to re-run kernel once, got %d", got)
	}

	// 4. Epoch-based zombie write defense: deleting a workspace before write-behind flush must drop pending entries
	//    and never resurrect `.forest-cache/<wsID>` on Shutdown.
	recDel := httptest.NewRecorder()
	mux3.ServeHTTP(recDel, newProxyReq(t, http.MethodDelete, "/api/workspaces/"+wsSnap.ID, "alice", nil))
	if recDel.Code != http.StatusOK {
		t.Fatalf("DELETE workspace failed: %d %s", recDel.Code, recDel.Body.String())
	}
	if err := srv3.Shutdown(context.Background()); err != nil {
		t.Fatalf("srv3.Shutdown: %v", err)
	}
	if _, statErr := os.Stat(filepath.Join(wsDir, ".forest-cache", wsSnap.ID)); !os.IsNotExist(statErr) {
		t.Fatalf("expected deleted workspace .forest-cache directory not to be resurrected on Shutdown, stat err=%v", statErr)
	}

	// 5. Background auto-save (`updateLayout: false`, `elaborate: false`) rescues pasted embedded `@proof-forest` layout.
	recCreate2 := httptest.NewRecorder()
	mux2.ServeHTTP(recCreate2, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice", map[string]any{
		"title": "Embedded Layout Rescue",
	}))
	var ws2 WorkspaceSnapshot
	_ = json.Unmarshal(recCreate2.Body.Bytes(), &ws2)

	pastedWithLayout := "theorem rescued : True := trivial\n\n/-! @proof-forest\n{\"version\":1,\"orientation\":\"topdown\",\"treeOffsets\":{\"tree_ok\":{\"x\":77,\"y\":-33}}}\n-/\n"
	recRescue := httptest.NewRecorder()
	mux2.ServeHTTP(recRescue, newProxyReq(t, http.MethodPut, "/api/workspaces/"+ws2.ID+"/files", "alice", map[string]any{
		"files": []map[string]any{{
			"path":         "Main.lean",
			"source":       pastedWithLayout,
			"updateLayout": false,
		}},
		"activeFile": "Main.lean",
		"elaborate":  false,
		"setActive":  false,
	}))
	if recRescue.Code != http.StatusOK {
		t.Fatalf("PUT embedded layout auto-save failed: %d %s", recRescue.Code, recRescue.Body.String())
	}
	var rescueRes struct {
		Workspace WorkspaceSnapshot `json:"workspace"`
	}
	_ = json.Unmarshal(recRescue.Body.Bytes(), &rescueRes)
	if len(rescueRes.Workspace.Files) != 1 {
		t.Fatalf("expected 1 file in rescued workspace, got %d", len(rescueRes.Workspace.Files))
	}
	gotEntry := rescueRes.Workspace.Files[0]
	if strings.Contains(gotEntry.Source, "@proof-forest") {
		t.Fatalf("expected embedded @proof-forest comment stripped from persisted source, got %q", gotEntry.Source)
	}
	if gotEntry.Layout == nil || gotEntry.Layout.TreeOffsets["tree_ok"].X != 77 {
		t.Fatalf("expected embedded layout extracted into sidecar on updateLayout=false, got %+v", gotEntry.Layout)
	}

	// 6. Custom Authenticator `*APIError` and `ErrAuthRequired` propagation in guardAPI.
	srvCustomAuth, muxCustomAuth := newTestServer(t, t.TempDir(), WithAuthenticator(errAuthenticator{
		err: &APIError{
			Status:      http.StatusPaymentRequired,
			Message:     "Seat subscription expired",
			Code:        "seat_expired",
			ActionLabel: "Renew Seat",
			ActionURL:   "/billing/renew",
		},
	}))
	srvCustomAuth.AddAllowedHosts("proof.example.edu")
	recSeat := httptest.NewRecorder()
	muxCustomAuth.ServeHTTP(recSeat, newProxyReq(t, http.MethodGet, "/api/workspaces", "alice", nil))
	if recSeat.Code != http.StatusPaymentRequired {
		t.Fatalf("expected custom Authenticator APIError HTTP 402, got %d: %s", recSeat.Code, recSeat.Body.String())
	}
	var seatErr APIErrorResponse
	_ = json.Unmarshal(recSeat.Body.Bytes(), &seatErr)
	if seatErr.Code != "seat_expired" || seatErr.ActionURL != "/billing/renew" {
		t.Fatalf("unexpected custom Authenticator APIError payload: %+v", seatErr)
	}

	srvAuthReq, muxAuthReq := newTestServer(t, t.TempDir(), WithAuthenticator(errAuthenticator{err: ErrAuthRequired}))
	srvAuthReq.AddAllowedHosts("proof.example.edu")
	recUnauth := httptest.NewRecorder()
	muxAuthReq.ServeHTTP(recUnauth, newProxyReq(t, http.MethodGet, "/api/workspaces", "", nil))
	if recUnauth.Code != http.StatusUnauthorized {
		t.Fatalf("expected ErrAuthRequired from Authenticator to return HTTP 401, got %d", recUnauth.Code)
	}
}

func TestWithEnvironmentPolicyPerPrincipalAuthorizationAndFallbacks(t *testing.T) {
	var (
		mathlibHits atomic.Int32
		proof37Hits atomic.Int32
		proof36Hits atomic.Int32
	)
	reg := prover.NewRegistry()
	reg.SetAllowUnrestricted(true)
	// Configure an unrestricted environment as the global registry default so fallback paths are exercised.
	reg.SetDefaultEnvironmentID("lean4-4.37.1-mathlib")
	reg.RegisterLocalAdapter(&customMockWorkerAdapter{
		hits: &mathlibHits,
		env: prover.EnvironmentInfo{
			ID:              "lean4-4.37.1-mathlib",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean (version 4.37.1)",
			EngineMode:      "lean4-kernel",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyUnrestricted,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
		},
	})
	reg.RegisterLocalAdapter(&customMockWorkerAdapter{
		hits: &proof37Hits,
		env: prover.EnvironmentInfo{
			ID:              "lean4-4.37.1-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean (version 4.37.1)",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyProofOnly,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
		},
	})
	reg.RegisterLocalAdapter(&customMockWorkerAdapter{
		hits: &proof36Hits,
		env: prover.EnvironmentInfo{
			ID:              "lean4-4.36.0-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4.36.0",
			EngineVersion:   "Lean (version 4.36.0)",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyProofOnly,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
		},
	})

	proxyAuth, err := NewAuthenticator(AuthConfig{
		Mode:                     AuthModeProxy,
		TrustedProxyCIDRs:        "127.0.0.0/8,::1/128",
		ProxyUserHeader:          "X-Forwarded-User",
		AllowPublicPlayground:    true,
		AllowUnrestrictedWorkers: true,
	})
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}

	ghZip := buildMockGitHubZip(t, "mathlib-demo-1234567890abcdef1234567890abcdef12345678", "", map[string]string{
		"lean-toolchain": "leanprover/lean4:v4.36.0\n",
		"Main.lean":      "import Mathlib\n\ntheorem gh_demo : True := trivial\n",
	})
	mockGHClient := &http.Client{
		Transport: roundTripFunc(func(_ *http.Request) (*http.Response, error) {
			return &http.Response{
				StatusCode: http.StatusOK,
				Body:       io.NopCloser(bytes.NewReader(ghZip)),
				Header:     make(http.Header),
			}, nil
		}),
	}

	policy := func(r *http.Request, p Principal, env prover.EnvironmentInfo) *EnvironmentRestriction {
		// Return nil for `!p.Authenticated` on purpose to verify fail-closed anonymous protection.
		if !p.Authenticated {
			return nil
		}
		role := ""
		if r != nil {
			role = strings.TrimSpace(r.Header.Get("X-Lab-Role"))
		}
		if env.ExecutionPolicy == prover.PolicyUnrestricted && role != "faculty" {
			return &EnvironmentRestriction{
				Badge:   "FACULTY",
				Message: "Mathlib verification requires faculty access.",
				Err: &APIError{
					Status:      http.StatusForbidden,
					Code:        "faculty_role_required",
					Message:     "Mathlib verification requires faculty access.",
					ActionLabel: "Request Access",
					ActionURL:   "/access/request",
				},
			}
		}
		return nil
	}

	rootFS, webSub := fixtureAssetsFS(t)
	srv, err := NewWithWorkspaces(
		rootFS,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverRegistry(reg),
		WithEnvironmentPolicy(policy),
		WithGitHubConfig(GitHubConfig{HTTPClient: mockGHClient}),
		WithVCSConfig(VCSConfig{
			AllowFileProtocol: true,
			MasterKeyRaw:      "env-policy-test-key",
		}),
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces: %v", err)
	}
	t.Cleanup(func() { _ = srv.Shutdown(context.Background()) })
	srv.AddAllowedHosts("proof.example.edu")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	makeReq := func(method, path, user, role string, body any) *http.Request {
		req := newProxyReq(t, method, path, user, body)
		if role != "" {
			req.Header.Set("X-Lab-Role", role)
		}
		return req
	}

	// 1. Anonymous visitor remains fail-closed (`SIGN IN` / 401) even when custom callback returned nil.
	recAnonSt := httptest.NewRecorder()
	mux.ServeHTTP(recAnonSt, makeReq(http.MethodGet, "/api/status", "", "", nil))
	if recAnonSt.Code != http.StatusOK {
		t.Fatalf("anonymous /api/status failed: %d", recAnonSt.Code)
	}
	var anonSt StatusResponse
	_ = json.Unmarshal(recAnonSt.Body.Bytes(), &anonSt)
	if anonSt.DefaultEnvironmentID != "lean4-4.37.1-proof-only" || anonSt.LeanMode != prover.PolicyProofOnly {
		t.Fatalf("expected anonymous default fallback to lean4-4.37.1-proof-only, got %+v", anonSt)
	}

	// 2. Authenticated restricted principal (`bob` without `X-Lab-Role: faculty`):
	//    `/api/status` marks `lean4-4.37.1-mathlib` restricted with custom badge/message and falls back to `proof-only`.
	recBobSt := httptest.NewRecorder()
	mux.ServeHTTP(recBobSt, makeReq(http.MethodGet, "/api/status", "bob", "student", nil))
	if recBobSt.Code != http.StatusOK {
		t.Fatalf("bob /api/status failed: %d %s", recBobSt.Code, recBobSt.Body.String())
	}
	var bobSt StatusResponse
	if err := json.Unmarshal(recBobSt.Body.Bytes(), &bobSt); err != nil {
		t.Fatal(err)
	}
	if !bobSt.Authenticated ||
		bobSt.DefaultEnvironmentID != "lean4-4.37.1-proof-only" ||
		bobSt.EngineMode != "lean4-proof-only" ||
		bobSt.LeanMode != prover.PolicyProofOnly {
		t.Fatalf("expected bob status to fall back to proof-only default, got %+v", bobSt)
	}
	foundMathlib := false
	for _, env := range bobSt.Environments {
		if env.ID == "lean4-4.37.1-mathlib" {
			foundMathlib = true
			if !env.Restricted || env.RestrictionBadge != "FACULTY" || env.RestrictionMessage != "Mathlib verification requires faculty access." {
				t.Fatalf("expected custom restriction badge/message on mathlib env, got %+v", env)
			}
		} else if env.Restricted {
			t.Fatalf("expected proof-only env %q to remain selectable for bob, got %+v", env.ID, env)
		}
	}
	if !foundMathlib {
		t.Fatalf("expected lean4-4.37.1-mathlib in catalog, got %+v", bobSt.Environments)
	}

	// Default `POST /api/elaborate` (empty `environmentId`) falls back to `lean4-4.37.1-proof-only`.
	recBobDefaultElab := httptest.NewRecorder()
	mux.ServeHTTP(recBobDefaultElab, makeReq(http.MethodPost, "/api/elaborate", "bob", "student", map[string]any{
		"filename": "Main.lean",
		"source":   "theorem ok : True := trivial\n",
	}))
	if recBobDefaultElab.Code != http.StatusOK {
		t.Fatalf("expected default /api/elaborate fallback 200 OK for bob, got %d: %s", recBobDefaultElab.Code, recBobDefaultElab.Body.String())
	}
	var bobDefaultForest prover.ProofForest
	_ = json.Unmarshal(recBobDefaultElab.Body.Bytes(), &bobDefaultForest)
	if bobDefaultForest.EnvironmentID != "lean4-4.37.1-proof-only" || mathlibHits.Load() != 0 {
		t.Fatalf("expected default elaborate on lean4-4.37.1-proof-only with 0 mathlib hits, got env=%q mathlibHits=%d",
			bobDefaultForest.EnvironmentID, mathlibHits.Load())
	}

	// Explicit restricted `environmentId` is rejected with structured `403` `APIErrorResponse` across endpoints.
	assertForbiddenPolicyErr := func(label string, rec *httptest.ResponseRecorder) {
		t.Helper()
		if rec.Code != http.StatusForbidden {
			t.Fatalf("%s: expected 403 Forbidden, got %d: %s", label, rec.Code, rec.Body.String())
		}
		var errResp APIErrorResponse
		if err := json.Unmarshal(rec.Body.Bytes(), &errResp); err != nil {
			t.Fatalf("%s: decode APIErrorResponse: %v", label, err)
		}
		if errResp.Code != "faculty_role_required" ||
			errResp.ActionLabel != "Request Access" ||
			errResp.ActionURL != "/access/request" ||
			errResp.Error != "Mathlib verification requires faculty access." {
			t.Fatalf("%s: unexpected APIErrorResponse: %+v", label, errResp)
		}
	}

	recBobElab := httptest.NewRecorder()
	mux.ServeHTTP(recBobElab, makeReq(http.MethodPost, "/api/elaborate", "bob", "student", map[string]any{
		"environmentId": "lean4-4.37.1-mathlib",
		"filename":      "Main.lean",
		"source":        "theorem blocked : True := trivial\n",
	}))
	assertForbiddenPolicyErr("POST /api/elaborate", recBobElab)

	recBobMut := httptest.NewRecorder()
	mux.ServeHTTP(recBobMut, makeReq(http.MethodPost, "/api/mutate", "bob", "student", prover.MutateRequest{
		EnvironmentID: "lean4-4.37.1-mathlib",
		Filename:      "Main.lean",
		Source:        "theorem blocked : True := trivial\n",
		Operation:     "add_theorem",
		DeclName:      "t2",
		Goal:          "True",
	}))
	assertForbiddenPolicyErr("POST /api/mutate", recBobMut)

	recBobCreate := httptest.NewRecorder()
	mux.ServeHTTP(recBobCreate, makeReq(http.MethodPost, "/api/workspaces", "bob", "student", map[string]any{
		"title":         "Blocked Mathlib WS",
		"environmentId": "lean4-4.37.1-mathlib",
	}))
	assertForbiddenPolicyErr("POST /api/workspaces", recBobCreate)

	recBobImportJSON := httptest.NewRecorder()
	mux.ServeHTTP(recBobImportJSON, makeReq(http.MethodPost, "/api/workspaces/import", "bob", "student", map[string]any{
		"title":         "Blocked Import",
		"environmentId": "lean4-4.37.1-mathlib",
		"files": []map[string]string{{
			"path":    "Main.lean",
			"content": "theorem t : True := trivial\n",
		}},
	}))
	assertForbiddenPolicyErr("POST /api/workspaces/import (JSON)", recBobImportJSON)

	zipPayload, zErr := BuildZipArchive([]WorkspaceFileEntry{{Path: "Main.lean", Source: "theorem z : True := trivial\n"}}, "demo", "sidecar")
	if zErr != nil {
		t.Fatal(zErr)
	}
	zipReq := httptest.NewRequest(http.MethodPost, "/api/workspaces/import?environmentId=lean4-4.37.1-mathlib", bytes.NewReader(zipPayload))
	zipReq.Host = "proof.example.edu"
	zipReq.RemoteAddr = "127.0.0.1:4242"
	zipReq.Header.Set("X-Forwarded-Proto", "https")
	zipReq.Header.Set("X-Forwarded-User", "bob")
	zipReq.Header.Set("X-Lab-Role", "student")
	zipReq.Header.Set("Content-Type", "application/zip")
	recBobImportZip := httptest.NewRecorder()
	mux.ServeHTTP(recBobImportZip, zipReq)
	assertForbiddenPolicyErr("POST /api/workspaces/import (ZIP)", recBobImportZip)

	// Create an allowed workspace for Bob and verify PATCH to restricted `environmentId` is rejected.
	recBobAllowedCreate := httptest.NewRecorder()
	mux.ServeHTTP(recBobAllowedCreate, makeReq(http.MethodPost, "/api/workspaces", "bob", "student", map[string]any{
		"title": "Bob Standard WS",
	}))
	if recBobAllowedCreate.Code != http.StatusCreated {
		t.Fatalf("expected allowed create 201, got %d: %s", recBobAllowedCreate.Code, recBobAllowedCreate.Body.String())
	}
	var bobWs WorkspaceSnapshot
	_ = json.Unmarshal(recBobAllowedCreate.Body.Bytes(), &bobWs)

	recBobPatch := httptest.NewRecorder()
	mux.ServeHTTP(recBobPatch, makeReq(http.MethodPatch, "/api/workspaces/"+bobWs.ID, "bob", "student", map[string]any{
		"environmentId": "lean4-4.37.1-mathlib",
	}))
	assertForbiddenPolicyErr("PATCH /api/workspaces/{ws}", recBobPatch)

	// 3. Auto-selection (`GET /api/github/snapshot`, `POST /api/workspaces/import`, `POST /api/workspaces/clone`)
	//    on sources with `import Mathlib` never selects or invokes `lean4-4.37.1-mathlib` for Bob, and skips
	//    futile `proof-only` fallback elaboration with the Mathlib restriction message (`ElaborationSkipped`).
	recBobGH := httptest.NewRecorder()
	mux.ServeHTTP(recBobGH, makeReq(http.MethodGet, "/api/github/snapshot?gh=demo/mathlib-repo", "bob", "student", nil))
	if recBobGH.Code != http.StatusOK {
		t.Fatalf("bob /api/github/snapshot failed: %d: %s", recBobGH.Code, recBobGH.Body.String())
	}
	var bobGHSnap WorkspaceSnapshot
	_ = json.Unmarshal(recBobGH.Body.Bytes(), &bobGHSnap)
	if bobGHSnap.EnvironmentID != "lean4-4.36.0-proof-only" || bobGHSnap.AutoEnvironmentReason != "lean-toolchain v4.36.0" {
		t.Fatalf("expected GitHub snapshot for restricted user to auto-select lean4-4.36.0-proof-only via toolchain without Mathlib, got env=%q reason=%q",
			bobGHSnap.EnvironmentID, bobGHSnap.AutoEnvironmentReason)
	}
	if bobGHSnap.Forest != nil || bobGHSnap.ElaborationSkipped != "Mathlib verification requires faculty access." {
		t.Fatalf("expected GitHub snapshot with import Mathlib to skip futile proof-only elaboration with restriction reason, got forest=%+v skipped=%q",
			bobGHSnap.Forest, bobGHSnap.ElaborationSkipped)
	}

	recBobAutoImport := httptest.NewRecorder()
	mux.ServeHTTP(recBobAutoImport, makeReq(http.MethodPost, "/api/workspaces/import", "bob", "student", map[string]any{
		"title": "Mathlib Source Auto Import",
		"files": []map[string]string{{
			"path":    "Main.lean",
			"content": "import Mathlib\n\ntheorem auto_imp : True := trivial\n",
		}},
	}))
	if recBobAutoImport.Code != http.StatusCreated {
		t.Fatalf("expected auto-import 201 Created for bob, got %d: %s", recBobAutoImport.Code, recBobAutoImport.Body.String())
	}
	var bobImpSnap WorkspaceSnapshot
	_ = json.Unmarshal(recBobAutoImport.Body.Bytes(), &bobImpSnap)
	if bobImpSnap.EnvironmentID == "lean4-4.37.1-mathlib" || bobImpSnap.Forest != nil || bobImpSnap.ElaborationSkipped != "Mathlib verification requires faculty access." {
		t.Fatalf("expected auto-import to avoid restricted Mathlib worker and skip futile proof-only elaboration, got env=%q forest=%+v skipped=%q",
			bobImpSnap.EnvironmentID, bobImpSnap.Forest, bobImpSnap.ElaborationSkipped)
	}

	if vcs.DetectGit() {
		bareRepo := filepath.Join(t.TempDir(), "mathlib-upstream.git")
		seedDir := filepath.Join(t.TempDir(), "seed")
		if err := os.MkdirAll(seedDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if out, gErr := exec.Command("git", "init", "--bare", "--initial-branch=main", bareRepo).CombinedOutput(); gErr != nil {
			t.Fatalf("git init --bare: %v (%s)", gErr, string(out))
		}
		if err := os.WriteFile(filepath.Join(seedDir, "lean-toolchain"), []byte("leanprover/lean4:v4.36.0\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(seedDir, "Main.lean"), []byte("import Mathlib\n\ntheorem cloned : True := trivial\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		for _, args := range [][]string{
			{"init", "-b", "main"},
			{"config", "user.name", "Test"},
			{"config", "user.email", "test@example.edu"},
			{"add", "lean-toolchain", "Main.lean"},
			{"commit", "-m", "seed"},
			{"remote", "add", "origin", "file://" + bareRepo},
			{"push", "-u", "origin", "main"},
		} {
			cmd := exec.Command("git", args...)
			cmd.Dir = seedDir
			if out, gErr := cmd.CombinedOutput(); gErr != nil {
				t.Fatalf("git %v: %v (%s)", args, gErr, string(out))
			}
		}

		recBobClone := httptest.NewRecorder()
		mux.ServeHTTP(recBobClone, makeReq(http.MethodPost, "/api/workspaces/clone", "bob", "student", map[string]any{
			"remoteUrl": "file://" + bareRepo,
		}))
		if recBobClone.Code != http.StatusCreated {
			t.Fatalf("bob clone failed: %d: %s", recBobClone.Code, recBobClone.Body.String())
		}
		var cloneRes struct {
			Workspace WorkspaceSnapshot `json:"workspace"`
		}
		_ = json.Unmarshal(recBobClone.Body.Bytes(), &cloneRes)
		if cloneRes.Workspace.EnvironmentID != "lean4-4.36.0-proof-only" ||
			cloneRes.Workspace.Forest != nil ||
			cloneRes.Workspace.ElaborationSkipped != "Mathlib verification requires faculty access." {
			t.Fatalf("expected clone for restricted user to auto-select lean4-4.36.0-proof-only and skip futile proof-only elaboration, got env=%q forest=%+v skipped=%q",
				cloneRes.Workspace.EnvironmentID, cloneRes.Workspace.Forest, cloneRes.Workspace.ElaborationSkipped)
		}
	}

	if mathlibHits.Load() != 0 {
		t.Fatalf("expected 0 hits on unrestricted Mathlib worker across all restricted principal requests, got %d", mathlibHits.Load())
	}

	// 4. Unrestricted principal (`prof` with `X-Lab-Role: faculty`) creates & publishes a Mathlib workspace;
	//    restricted principal (`bob`) can view it read-only (with `elaborationSkipped`) and fork it cleanly
	//    (resetting `environmentId` to `""` when omitted, while rejecting explicit restricted `environmentId`).
	recProfCreate := httptest.NewRecorder()
	mux.ServeHTTP(recProfCreate, makeReq(http.MethodPost, "/api/workspaces", "prof", "faculty", map[string]any{
		"title":         "Faculty Mathlib Proof",
		"environmentId": "lean4-4.37.1-mathlib",
	}))
	if recProfCreate.Code != http.StatusCreated {
		t.Fatalf("prof create failed: %d: %s", recProfCreate.Code, recProfCreate.Body.String())
	}
	var profWs WorkspaceSnapshot
	_ = json.Unmarshal(recProfCreate.Body.Bytes(), &profWs)
	if profWs.EnvironmentID != "lean4-4.37.1-mathlib" || mathlibHits.Load() != 1 {
		t.Fatalf("expected prof workspace elaborated on mathlib (hits=1), got env=%q hits=%d", profWs.EnvironmentID, mathlibHits.Load())
	}

	recProfPub := httptest.NewRecorder()
	mux.ServeHTTP(recProfPub, makeReq(http.MethodPatch, "/api/workspaces/"+profWs.ID, "prof", "faculty", map[string]any{
		"visibility": VisibilityPublic,
	}))
	if recProfPub.Code != http.StatusOK {
		t.Fatalf("prof publish failed: %d: %s", recProfPub.Code, recProfPub.Body.String())
	}
	hitsAfterProfPublish := mathlibHits.Load()

	// Bob views Prof's public Mathlib workspace -> 200 OK with source files and `elaborationSkipped`.
	recBobView := httptest.NewRecorder()
	mux.ServeHTTP(recBobView, makeReq(http.MethodGet, "/api/workspaces/"+profWs.ID, "bob", "student", nil))
	if recBobView.Code != http.StatusOK {
		t.Fatalf("expected bob read-only view 200 OK, got %d: %s", recBobView.Code, recBobView.Body.String())
	}
	var bobViewSnap WorkspaceSnapshot
	_ = json.Unmarshal(recBobView.Body.Bytes(), &bobViewSnap)
	if bobViewSnap.Forest != nil || bobViewSnap.ElaborationSkipped != "Mathlib verification requires faculty access." {
		t.Fatalf("expected read-only view to skip unrestricted elaboration with policy reason, got forest=%+v skipped=%q",
			bobViewSnap.Forest, bobViewSnap.ElaborationSkipped)
	}
	if mathlibHits.Load() != hitsAfterProfPublish {
		t.Fatalf("expected 0 mathlib worker hits when restricted user views shared workspace, got %d -> %d",
			hitsAfterProfPublish, mathlibHits.Load())
	}

	// Bob explicitly passing restricted `environmentId` on fork is rejected (403).
	recBobForkExplicit := httptest.NewRecorder()
	mux.ServeHTTP(recBobForkExplicit, makeReq(http.MethodPost, "/api/workspaces/"+profWs.ID+"/fork", "bob", "student", map[string]any{
		"environmentId": "lean4-4.37.1-mathlib",
	}))
	assertForbiddenPolicyErr("POST /api/workspaces/{ws}/fork (explicit restricted env)", recBobForkExplicit)

	// Bob forking with omitted `environmentId` resets forked workspace's `environmentId` to `""` and verifies on `proof-only`.
	recBobForkDefault := httptest.NewRecorder()
	mux.ServeHTTP(recBobForkDefault, makeReq(http.MethodPost, "/api/workspaces/"+profWs.ID+"/fork", "bob", "student", map[string]any{}))
	if recBobForkDefault.Code != http.StatusCreated {
		t.Fatalf("expected bob fork 201 Created, got %d: %s", recBobForkDefault.Code, recBobForkDefault.Body.String())
	}
	var bobForkSnap WorkspaceSnapshot
	_ = json.Unmarshal(recBobForkDefault.Body.Bytes(), &bobForkSnap)
	if bobForkSnap.EnvironmentID != "" {
		t.Fatalf("expected forked workspace environmentId reset to \"\", got %q", bobForkSnap.EnvironmentID)
	}
	if bobForkSnap.Forest == nil || bobForkSnap.Forest.EnvironmentID != "lean4-4.37.1-proof-only" {
		t.Fatalf("expected forked workspace verified on lean4-4.37.1-proof-only, got %+v", bobForkSnap.Forest)
	}
	if mathlibHits.Load() != hitsAfterProfPublish {
		t.Fatalf("expected 0 mathlib hits during restricted user fork, got %d -> %d",
			hitsAfterProfPublish, mathlibHits.Load())
	}

	// 5. If the workspace owner (`prof`) loses access to the pinned environment, saving edits still succeeds
	//    with `elaborationSkipped` (zero data loss, zero Mathlib hits), and resetting `environmentId: ""` via PATCH
	//    restores verification on the selectable `proof-only` default.
	recProfSaveDowngraded := httptest.NewRecorder()
	mux.ServeHTTP(recProfSaveDowngraded, makeReq(http.MethodPut, "/api/workspaces/"+profWs.ID+"/files", "prof", "student", map[string]any{
		"files": []map[string]any{{
			"path":   "Main.lean",
			"source": "theorem saved_while_restricted : True := trivial\n",
		}},
		"activeFile": "Main.lean",
		"elaborate":  true,
		"setActive":  true,
	}))
	if recProfSaveDowngraded.Code != http.StatusOK {
		t.Fatalf("expected downgraded owner save 200 OK, got %d: %s", recProfSaveDowngraded.Code, recProfSaveDowngraded.Body.String())
	}
	var saveDowngradedRes struct {
		ElaborationSkipped string              `json:"elaborationSkipped"`
		Forest             *prover.ProofForest `json:"forest"`
	}
	_ = json.Unmarshal(recProfSaveDowngraded.Body.Bytes(), &saveDowngradedRes)
	if saveDowngradedRes.Forest != nil || saveDowngradedRes.ElaborationSkipped != "Mathlib verification requires faculty access." {
		t.Fatalf("expected save while restricted to skip Mathlib elaboration cleanly, got %+v", saveDowngradedRes)
	}
	if mathlibHits.Load() != hitsAfterProfPublish {
		t.Fatalf("expected 0 mathlib hits on downgraded owner save, got %d -> %d", hitsAfterProfPublish, mathlibHits.Load())
	}

	recProfResetEnv := httptest.NewRecorder()
	mux.ServeHTTP(recProfResetEnv, makeReq(http.MethodPatch, "/api/workspaces/"+profWs.ID, "prof", "student", map[string]any{
		"environmentId": "",
		"elaborate":     true,
	}))
	if recProfResetEnv.Code != http.StatusOK {
		t.Fatalf("expected resetting environmentId to \"\" via PATCH to succeed, got %d: %s", recProfResetEnv.Code, recProfResetEnv.Body.String())
	}
	var resetSnap WorkspaceSnapshot
	_ = json.Unmarshal(recProfResetEnv.Body.Bytes(), &resetSnap)
	if resetSnap.EnvironmentID != "" || resetSnap.Forest == nil || resetSnap.Forest.EnvironmentID != "lean4-4.37.1-proof-only" {
		t.Fatalf("expected reset workspace to verify on lean4-4.37.1-proof-only, got env=%q forest=%+v", resetSnap.EnvironmentID, resetSnap.Forest)
	}

	// 6. Zero-value `&EnvironmentRestriction{}` synthesizes default `RESTRICTED` badge, message, and 403 `environment_restricted`.
	_, minMux := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithProverRegistry(reg),
		WithEnvironmentPolicy(func(_ *http.Request, p Principal, env prover.EnvironmentInfo) *EnvironmentRestriction {
			if p.Authenticated && env.ID == "lean4-4.36.0-proof-only" {
				return &EnvironmentRestriction{}
			}
			return nil
		}),
	)
	minStReq := newProxyReq(t, http.MethodGet, "/api/status", "alice", nil)
	minStReq.Host = "127.0.0.1:8420"
	recMinSt := httptest.NewRecorder()
	minMux.ServeHTTP(recMinSt, minStReq)
	var minSt StatusResponse
	_ = json.Unmarshal(recMinSt.Body.Bytes(), &minSt)
	for _, env := range minSt.Environments {
		if env.ID == "lean4-4.36.0-proof-only" {
			if !env.Restricted || env.RestrictionBadge != "RESTRICTED" || env.RestrictionMessage != "Lean 4.36.0 is restricted for this session." {
				t.Fatalf("unexpected default EnvironmentRestriction synthesis: %+v", env)
			}
		}
	}
	minElabReq := newProxyReq(t, http.MethodPost, "/api/elaborate", "alice", map[string]any{
		"environmentId": "lean4-4.36.0-proof-only",
		"filename":      "Main.lean",
		"source":        "theorem t : True := trivial\n",
	})
	minElabReq.Host = "127.0.0.1:8420"
	recMinElab := httptest.NewRecorder()
	minMux.ServeHTTP(recMinElab, minElabReq)
	if recMinElab.Code != http.StatusForbidden {
		t.Fatalf("expected default 403 on zero-value EnvironmentRestriction, got %d: %s", recMinElab.Code, recMinElab.Body.String())
	}
	var minErr APIErrorResponse
	_ = json.Unmarshal(recMinElab.Body.Bytes(), &minErr)
	if minErr.Code != "environment_restricted" {
		t.Fatalf("expected default code environment_restricted, got %+v", minErr)
	}
}

func TestStatusBuildInfoAndSourceURLOverride(t *testing.T) {
	// 1. Invalid source URL schemes or relative paths are rejected on server construction.
	rootFS, _ := fixtureAssetsFS(t)
	for _, bad := range []string{"javascript:alert(1)", "/local/path", "//evil.example.com/repo", "ftp://example.com/src"} {
		if _, err := NewWithWorkspaces(rootFS, t.TempDir(), WithSourceURL(bad)); err == nil {
			t.Fatalf("expected NewWithWorkspaces to reject invalid WithSourceURL(%q)", bad)
		}
	}

	// 2. Default server exposes version, license (`AGPL-3.0-or-later`), and upstream sourceUrl on `/api/status`
	//    even for unauthenticated guests on a closed proxy deployment (AGPL-3.0 Section 13).
	closedAuth, err := NewAuthenticator(AuthConfig{Mode: AuthModeProxy, AllowPublicPlayground: false})
	if err != nil {
		t.Fatal(err)
	}
	defaultSrv, defaultMux := newTestServer(t, t.TempDir(), WithAuthenticator(closedAuth), WithStoreConfig(StoreConfig{SharedMode: true}))
	defaultSrv.AddAllowedHosts("proof.example.edu")
	recDefault := httptest.NewRecorder()
	defaultMux.ServeHTTP(recDefault, newProxyReq(t, http.MethodGet, "/api/status", "", nil))
	if recDefault.Code != http.StatusOK {
		t.Fatalf("guest /api/status got %d: %s", recDefault.Code, recDefault.Body.String())
	}
	var defSt StatusResponse
	if err := json.Unmarshal(recDefault.Body.Bytes(), &defSt); err != nil {
		t.Fatalf("decode default /api/status: %v", err)
	}
	if defSt.Version == "" {
		t.Fatalf("expected non-empty version in /api/status, got %+v", defSt)
	}
	if defSt.License != "AGPL-3.0-or-later" {
		t.Fatalf("expected license AGPL-3.0-or-later, got %q", defSt.License)
	}
	if !strings.HasPrefix(defSt.SourceURL, "https://github.com/mobiusone-org/proof-forest") {
		t.Fatalf("expected default sourceUrl under upstream repository, got %q", defSt.SourceURL)
	}

	// 3. Operator-configured `WithSourceURL` overrides `sourceUrl` cleanly.
	customRepo := "https://git.example.edu/formal-methods/proof-forest-custom"
	_, customMux := newTestServer(t, t.TempDir(), WithSourceURL(customRepo))
	recCustom := httptest.NewRecorder()
	customMux.ServeHTTP(recCustom, newJSONReq(t, http.MethodGet, "/api/status", nil))
	if recCustom.Code != http.StatusOK {
		t.Fatalf("custom /api/status got %d: %s", recCustom.Code, recCustom.Body.String())
	}
	var custSt StatusResponse
	if err := json.Unmarshal(recCustom.Body.Bytes(), &custSt); err != nil {
		t.Fatalf("decode custom /api/status: %v", err)
	}
	if custSt.SourceURL != customRepo || custSt.License != "AGPL-3.0-or-later" {
		t.Fatalf("expected custom sourceUrl=%q and license=AGPL-3.0-or-later, got %+v", customRepo, custSt)
	}
}
