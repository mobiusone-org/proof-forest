package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"proof-forest/internal/lean"
	"proof-forest/internal/server"
)

type headerActorResolver struct{}

func (headerActorResolver) ResolveActor(r *http.Request) server.RequestActor {
	if act := strings.TrimSpace(r.Header.Get("X-Test-Actor")); act != "" {
		return server.RequestActor{Key: act}
	}
	return server.RequestActor{Key: "actor:default"}
}

type funcDispatcher func(ctx context.Context, meta lean.DispatchContext, filename, cleanSource string, res lean.WorkspaceResolution) (*lean.ProofForest, error)

func (f funcDispatcher) Dispatch(ctx context.Context, meta lean.DispatchContext, filename, cleanSource string, res lean.WorkspaceResolution) (*lean.ProofForest, error) {
	return f(ctx, meta, filename, cleanSource, res)
}

func newTestServerWithOpts(t *testing.T, wsDir string, opts ...server.ServerOption) *http.ServeMux {
	t.Helper()
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("failed to sub web fs: %v", err)
	}
	store, err := server.NewWorkspaceStore(embeddedAssets, wsDir, server.StoreConfig{})
	if err != nil {
		t.Fatalf("NewWorkspaceStore failed: %v", err)
	}
	allOpts := append([]server.ServerOption{server.WithStore(store)}, opts...)
	srv, err := server.NewWithWorkspaces(embeddedAssets, "", allOpts...)
	if err != nil {
		t.Fatalf("NewWithWorkspaces failed: %v", err)
	}
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)
	return mux
}

func syntheticForest(filename, cleanSource string) *lean.ProofForest {
	return &lean.ProofForest{
		EngineMode: "lean4-proof-only",
		Trees: []lean.DerivationTree{{
			ID:        "tree_ok",
			Name:      "ok",
			DeclKind:  "theorem",
			Statement: "True",
			Verdict:   "verified",
			RootID:    "tree_ok_r",
			Nodes: []*lean.DerivationNode{{
				ID:       "tree_ok_r",
				TreeID:   "tree_ok",
				Goal:     "True",
				Tactic:   "trivial",
				RuleName: "trivial",
				RuleKind: "axiom",
				Status:   "closed",
			}},
		}},
		Stats: lean.ForestStats{TotalTrees: 1, TotalNodes: 1},
	}
}

func TestFairQueuePerActorCapRoundRobinAndLimits(t *testing.T) {
	// 1. Per-actor concurrency cap on a 2-slot pool:
	// Actor A starts 2 slow elaborations; A's 1st occupies 1 slot and A's 2nd queues,
	// leaving slot #2 immediately open for Actor B without waiting behind Actor A.
	a1Started := make(chan struct{})
	releaseA := make(chan struct{})
	var bCompletedBeforeAReleased atomic.Bool

	disp2 := funcDispatcher(func(ctx context.Context, meta lean.DispatchContext, filename, cleanSource string, _ lean.WorkspaceResolution) (*lean.ProofForest, error) {
		if meta.ActorKey == "user:alice" {
			select {
			case a1Started <- struct{}{}:
			default:
			}
			<-releaseA
		} else if meta.ActorKey == "user:bob" {
			select {
			case <-releaseA:
			default:
				bCompletedBeforeAReleased.Store(true)
			}
		}
		return syntheticForest(filename, cleanSource), nil
	})

	mux2 := newTestServerWithOpts(
		t,
		t.TempDir(),
		server.WithActorResolver(headerActorResolver{}),
		server.WithWorkerDispatcher(disp2),
		server.WithQueueConfig(server.QueueConfig{
			MaxConcurrency:      2,
			MaxQueueDepth:       8,
			MaxPerActorInFlight: 1,
			MaxPerActorQueued:   3,
		}),
	)

	var wg sync.WaitGroup
	for i := 0; i < 2; i++ {
		wg.Add(1)
		go func(seq int) {
			defer wg.Done()
			req := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
				"filename": fmt.Sprintf("Alice%d.lean", seq),
				"source":   fmt.Sprintf("theorem alice_%d : True := by trivial\n", seq),
			})
			req.Header.Set("X-Test-Actor", "user:alice")
			rec := httptest.NewRecorder()
			mux2.ServeHTTP(rec, req)
			if rec.Code != http.StatusOK {
				t.Errorf("alice req %d expected 200, got %d (%s)", seq, rec.Code, rec.Body.String())
			}
		}(i)
	}

	<-a1Started
	time.Sleep(15 * time.Millisecond) // Let Alice's 2nd request enter her actor queue

	bobReq := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
		"filename": "BobFast.lean",
		"source":   "theorem bob_fast : True := by trivial\n",
	})
	bobReq.Header.Set("X-Test-Actor", "user:bob")
	bobRec := httptest.NewRecorder()
	mux2.ServeHTTP(bobRec, bobReq)
	if bobRec.Code != http.StatusOK {
		t.Fatalf("bob expected 200, got %d: %s", bobRec.Code, bobRec.Body.String())
	}
	if !bCompletedBeforeAReleased.Load() {
		t.Fatalf("expected Bob to execute immediately on spare slot while Alice's 1st request was still running")
	}

	close(releaseA)
	wg.Wait()

	// 2. Round-Robin fairness on a 1-slot pool + per-actor queue cap (429) + global queue cap (503)
	blockerStarted := make(chan struct{})
	releaseBlocker := make(chan struct{})
	var executionOrderMu sync.Mutex
	var executionOrder []string

	disp1 := funcDispatcher(func(_ context.Context, meta lean.DispatchContext, filename, cleanSource string, _ lean.WorkspaceResolution) (*lean.ProofForest, error) {
		if filename == "Blocker.lean" {
			close(blockerStarted)
			<-releaseBlocker
			return syntheticForest(filename, cleanSource), nil
		}
		executionOrderMu.Lock()
		executionOrder = append(executionOrder, filename)
		executionOrderMu.Unlock()
		time.Sleep(5 * time.Millisecond)
		return syntheticForest(filename, cleanSource), nil
	})

	mux1 := newTestServerWithOpts(
		t,
		t.TempDir(),
		server.WithActorResolver(headerActorResolver{}),
		server.WithWorkerDispatcher(disp1),
		server.WithQueueConfig(server.QueueConfig{
			MaxConcurrency:      1,
			MaxQueueDepth:       3,
			MaxPerActorInFlight: 1,
			MaxPerActorQueued:   1,
		}),
	)

	var rrWG sync.WaitGroup
	rrWG.Add(1)
	go func() {
		defer rrWG.Done()
		req := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
			"filename": "Blocker.lean",
			"source":   "theorem blk : True := by trivial\n",
		})
		req.Header.Set("X-Test-Actor", "user:init")
		rec := httptest.NewRecorder()
		mux1.ServeHTTP(rec, req)
	}()
	<-blockerStarted

	sendAsync := func(actor, file string) <-chan *httptest.ResponseRecorder {
		ch := make(chan *httptest.ResponseRecorder, 1)
		go func() {
			req := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
				"filename": file,
				"source":   "-- " + file + "\ntheorem t : True := by trivial\n",
			})
			req.Header.Set("X-Test-Actor", actor)
			rec := httptest.NewRecorder()
			mux1.ServeHTTP(rec, req)
			ch <- rec
		}()
		return ch
	}

	chA1 := sendAsync("user:alice", "A1.lean")
	time.Sleep(10 * time.Millisecond)
	chA2 := sendAsync("user:alice", "A2.lean")
	time.Sleep(10 * time.Millisecond)

	// Alice now has 2 queued items (reaching MaxPerActorInFlight(1) + MaxPerActorQueued(1) = 2),
	// so Alice's 3rd request MUST be rejected with HTTP 429 even though global queue (2/3) still has space!
	reqAliceOver := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
		"filename": "A3.lean",
		"source":   "theorem a3 : True := by trivial\n",
	})
	reqAliceOver.Header.Set("X-Test-Actor", "user:alice")
	recAliceOver := httptest.NewRecorder()
	mux1.ServeHTTP(recAliceOver, reqAliceOver)
	if recAliceOver.Code != http.StatusTooManyRequests {
		t.Fatalf("expected 429 Too Many Requests when single actor exceeds per-actor cap, got %d (%s)", recAliceOver.Code, recAliceOver.Body.String())
	}

	// Meanwhile Bob CAN still enqueue into the 3rd global queue slot!
	chB1 := sendAsync("user:bob", "B1.lean")
	time.Sleep(10 * time.Millisecond)

	// Queue now has 3 items (A1, A2, B1 == MaxQueueDepth=3).
	// A 4th queued item from Charlie must immediately fail with 503 Service Unavailable (ErrQueueFull)!
	reqFull := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
		"filename": "C1.lean",
		"source":   "theorem c1 : True := by trivial\n",
	})
	reqFull.Header.Set("X-Test-Actor", "user:charlie")
	recFull := httptest.NewRecorder()
	mux1.ServeHTTP(recFull, reqFull)
	if recFull.Code != http.StatusServiceUnavailable {
		t.Fatalf("expected 503 Service Unavailable when queue full, got %d (%s)", recFull.Code, recFull.Body.String())
	}
	if recFull.Header().Get("Retry-After") == "" {
		t.Fatalf("expected Retry-After header on 503 queue-full response")
	}

	// Release blocker: Round-Robin must schedule A1 -> B1 -> A2 (Bob is NOT starved behind A2!)
	close(releaseBlocker)
	rrWG.Wait()
	for name, ch := range map[string]<-chan *httptest.ResponseRecorder{"A1": chA1, "A2": chA2, "B1": chB1} {
		rec := <-ch
		if rec.Code != http.StatusOK {
			t.Fatalf("%s expected 200, got %d (%s)", name, rec.Code, rec.Body.String())
		}
	}

	executionOrderMu.Lock()
	gotOrder := append([]string(nil), executionOrder...)
	executionOrderMu.Unlock()
	wantOrder := []string{"A1.lean", "B1.lean", "A2.lean"}
	if strings.Join(gotOrder, ",") != strings.Join(wantOrder, ",") {
		t.Fatalf("expected Round-Robin execution order %v, got %v", wantOrder, gotOrder)
	}
}

func TestCancelWhileQueuedDropsWithoutWorkerCallAndActiveFinishes(t *testing.T) {
	firstStarted := make(chan struct{})
	releaseFirst := make(chan struct{})
	firstCompleted := make(chan struct{})
	var workerCallsForCanceled atomic.Int32
	var forceAllBusy atomic.Bool

	mockWorker := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		if forceAllBusy.Load() {
			w.WriteHeader(http.StatusServiceUnavailable)
			_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{
				Error: "all Lean 4 worker slots are busy",
				Busy:  true,
			})
			return
		}
		var req lean.WorkerElaborateRequest
		_ = json.NewDecoder(r.Body).Decode(&req)
		if req.Filename == "ActiveFirst.lean" {
			close(firstStarted)
			<-releaseFirst
			if r.Context().Err() != nil {
				t.Errorf("expected in-flight worker HTTP request to stay alive after browser disconnect, got %v", r.Context().Err())
			}
			close(firstCompleted)
		} else if req.Filename == "QueuedCancel.lean" {
			workerCallsForCanceled.Add(1)
		}
		_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{
			Forest: syntheticForest(req.Filename, req.Source),
		})
	}))
	defer mockWorker.Close()

	t.Cleanup(func() { lean.SetRemoteWorkerURL("") })
	lean.SetRemoteWorkerURL(mockWorker.URL)

	mux := newTestServerWithOpts(
		t,
		t.TempDir(),
		server.WithActorResolver(headerActorResolver{}),
		server.WithQueueConfig(server.QueueConfig{
			MaxConcurrency:      1,
			MaxQueueDepth:       8,
			MaxPerActorInFlight: 1,
			MaxPerActorQueued:   4,
		}),
	)

	// 1. Start ActiveFirst.lean, then cancel its HTTP context AFTER worker execution began:
	// the remote worker call MUST still run to completion (preserving warm EnvCache per §7.1.3).
	ctx1, cancel1 := context.WithCancel(context.Background())
	done1 := make(chan struct{})
	go func() {
		defer close(done1)
		req := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
			"filename": "ActiveFirst.lean",
			"source":   "theorem active_one : True := by trivial\n",
		}).WithContext(ctx1)
		req.Header.Set("X-Test-Actor", "user:one")
		mux.ServeHTTP(httptest.NewRecorder(), req)
	}()
	<-firstStarted

	// 2. While ActiveFirst holds the single worker slot, enqueue QueuedCancel.lean and cancel its context BEFORE releaseFirst!
	ctx2, cancel2 := context.WithCancel(context.Background())
	done2 := make(chan struct{})
	go func() {
		defer close(done2)
		req := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
			"filename": "QueuedCancel.lean",
			"source":   "theorem queued_two : True := by trivial\n",
		}).WithContext(ctx2)
		req.Header.Set("X-Test-Actor", "user:two")
		mux.ServeHTTP(httptest.NewRecorder(), req)
	}()
	time.Sleep(15 * time.Millisecond)
	cancel2() // Cancel while waiting in the API queue
	<-done2   // Must return immediately even while ActiveFirst is still running!

	// Cancel ActiveFirst's HTTP context mid-flight, then allow the worker to finish
	cancel1()
	time.Sleep(10 * time.Millisecond)
	close(releaseFirst)
	<-firstCompleted
	<-done1

	if got := workerCallsForCanceled.Load(); got != 0 {
		t.Fatalf("expected 0 backend worker calls for request canceled while queued, got %d", got)
	}

	// 3. Also verify pre-execution cancellation during HTTP 503 Busy retry backoff!
	forceAllBusy.Store(true)
	ctx3, cancel3 := context.WithCancel(context.Background())
	done3 := make(chan struct{})
	go func() {
		defer close(done3)
		req := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
			"filename": "BusyRetryCancel.lean",
			"source":   "theorem busy_retry : True := by trivial\n",
		}).WithContext(ctx3)
		req.Header.Set("X-Test-Actor", "user:three")
		mux.ServeHTTP(httptest.NewRecorder(), req)
	}()
	time.Sleep(30 * time.Millisecond)
	cancel3()
	select {
	case <-done3:
	case <-time.After(500 * time.Millisecond):
		t.Fatalf("expected request in 503 busy retry loop to abort immediately on context cancellation")
	}
	lean.SetRemoteWorkerURL("")
}

func TestRepeatedTimeoutAndMemoryCooldownPerActor(t *testing.T) {
	var nowMu sync.Mutex
	fakeNow := time.Date(2026, 12, 5, 18, 0, 0, 0, time.UTC)
	nowFn := func() time.Time {
		nowMu.Lock()
		defer nowMu.Unlock()
		return fakeNow
	}
	advanceClock := func(d time.Duration) {
		nowMu.Lock()
		fakeNow = fakeNow.Add(d)
		nowMu.Unlock()
	}

	var strikeCount atomic.Int32
	disp := funcDispatcher(func(_ context.Context, meta lean.DispatchContext, filename, cleanSource string, _ lean.WorkspaceResolution) (*lean.ProofForest, error) {
		if meta.ActorKey == "user:heavy" && strings.HasPrefix(filename, "Runaway") {
			n := strikeCount.Add(1)
			if n == 1 {
				return nil, fmt.Errorf("%w (simulated timeout)", lean.ErrWorkerTimeout)
			}
			return nil, fmt.Errorf("%w (simulated RSS overrun)", lean.ErrWorkerMemoryLimit)
		}
		return syntheticForest(filename, cleanSource), nil
	})

	mux := newTestServerWithOpts(
		t,
		t.TempDir(),
		server.WithActorResolver(headerActorResolver{}),
		server.WithWorkerDispatcher(disp),
		server.WithQueueConfig(server.QueueConfig{
			MaxConcurrency:   2,
			CooldownStrikes:  2,
			CooldownWindow:   60 * time.Second,
			CooldownDuration: 20 * time.Second,
			Now:              nowFn,
		}),
	)

	// Strikes 1 & 2 (timeout + memory limit) return diagnostic ProofForests, then activate 20s cooldown for user:heavy
	for i := 1; i <= 2; i++ {
		req := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
			"filename": fmt.Sprintf("Runaway%d.lean", i),
			"source":   fmt.Sprintf("theorem r_%d : True := by trivial\n", i),
		})
		req.Header.Set("X-Test-Actor", "user:heavy")
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, req)
		if rec.Code != http.StatusOK {
			t.Fatalf("strike %d expected 200 diagnostic forest, got %d", i, rec.Code)
		}
	}

	// Next request from user:heavy during cooldown MUST be rejected with HTTP 429 + Retry-After!
	blockedReq := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
		"filename": "Blocked.lean",
		"source":   "theorem blocked_now : True := by trivial\n",
	})
	blockedReq.Header.Set("X-Test-Actor", "user:heavy")
	blockedRec := httptest.NewRecorder()
	mux.ServeHTTP(blockedRec, blockedReq)
	if blockedRec.Code != http.StatusTooManyRequests {
		t.Fatalf("expected 429 Too Many Requests for cooled-down actor, got %d (%s)", blockedRec.Code, blockedRec.Body.String())
	}
	if blockedRec.Header().Get("Retry-After") != "20" {
		t.Fatalf("expected Retry-After=20, got %q", blockedRec.Header().Get("Retry-After"))
	}

	// Meanwhile user:normal is completely unaffected (HTTP 200 OK)!
	otherReq := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
		"filename": "NormalUser.lean",
		"source":   "theorem normal_ok : True := by trivial\n",
	})
	otherReq.Header.Set("X-Test-Actor", "user:normal")
	otherRec := httptest.NewRecorder()
	mux.ServeHTTP(otherRec, otherReq)
	if otherRec.Code != http.StatusOK {
		t.Fatalf("expected unaffected user:normal to get 200 OK, got %d (%s)", otherRec.Code, otherRec.Body.String())
	}

	// Advance clock past 20s cooldown -> user:heavy recovers cleanly!
	advanceClock(21 * time.Second)
	recoveredReq := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
		"filename": "Recovered.lean",
		"source":   "theorem recovered_ok : True := by trivial\n",
	})
	recoveredReq.Header.Set("X-Test-Actor", "user:heavy")
	recoveredRec := httptest.NewRecorder()
	mux.ServeHTTP(recoveredRec, recoveredReq)
	if recoveredRec.Code != http.StatusOK {
		t.Fatalf("expected user:heavy to recover after cooldown expiry, got %d (%s)", recoveredRec.Code, recoveredRec.Body.String())
	}
}

func TestWorkerPoolNonBlockingBusySoftAffinityAndRSSHygiene(t *testing.T) {
	// 1. Remote replica soft affinity + HTTP 503 Busy fallback across 2 mock `lean-worker` replicas
	var rep0Hits, rep1Hits atomic.Int32
	var rep0ForceBusy atomic.Bool

	makeMockWorker := func(hits *atomic.Int32, forceBusy *atomic.Bool) *httptest.Server {
		return httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Content-Type", "application/json")
			if r.URL.Path == "/healthz" {
				_ = json.NewEncoder(w).Encode(map[string]any{
					"ok":           true,
					"workerActive": true,
					"workerSlots":  1,
					"busySlots":    0,
					"leanMode":     "proof-only",
					"engineMode":   "lean4-proof-only",
				})
				return
			}
			if forceBusy != nil && forceBusy.Load() {
				w.WriteHeader(http.StatusServiceUnavailable)
				_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{
					Error: "all Lean 4 worker slots are busy",
					Busy:  true,
				})
				return
			}
			hits.Add(1)
			var req lean.WorkerElaborateRequest
			_ = json.NewDecoder(r.Body).Decode(&req)
			_ = json.NewEncoder(w).Encode(lean.WorkerElaborateResponse{
				Forest: syntheticForest(req.Filename, req.Source),
			})
		}))
	}

	srv0 := makeMockWorker(&rep0Hits, &rep0ForceBusy)
	defer srv0.Close()
	srv1 := makeMockWorker(&rep1Hits, nil)
	defer srv1.Close()

	t.Cleanup(func() {
		lean.SetRemoteWorkerURL("")
		lean.SetWorkerProcs(0)
	})
	lean.SetRemoteWorkerURL(srv0.URL + "," + srv1.URL)

	st := lean.DetectLeanToolchain()
	if !st.LeanDetected || st.WorkerSlots != 2 {
		t.Fatalf("expected aggregate WorkerSlots=2 across 2 remote replicas, got %+v", st)
	}

	// Repeated elaborations for the same workspace stick deterministically to the same replica
	disp := lean.DefaultWorkerDispatcher()
	for i := 0; i < 4; i++ {
		_, err := lean.ElaborateLeanSourceWithDispatcher(
			context.Background(),
			lean.DispatchContext{WorkspaceID: "ws-sticky-check"},
			disp,
			fmt.Sprintf("Sticky%d.lean", i),
			fmt.Sprintf("theorem sticky_%d : True := by trivial\n", i),
			nil,
		)
		if err != nil {
			t.Fatalf("sticky elaborate %d failed: %v", i, err)
		}
	}
	if !(rep0Hits.Load() == 4 && rep1Hits.Load() == 0) && !(rep0Hits.Load() == 0 && rep1Hits.Load() == 4) {
		t.Fatalf("expected all 4 same-workspace calls to stick to 1 replica, got rep0=%d rep1=%d", rep0Hits.Load(), rep1Hits.Load())
	}

	// If replica 0 returns HTTP 503 Busy, traffic seamlessly falls back to replica 1!
	rep0ForceBusy.Store(true)
	beforeRep1 := rep1Hits.Load()
	for i := 0; i < 3; i++ {
		_, err := lean.ElaborateLeanSourceWithDispatcher(
			context.Background(),
			lean.DispatchContext{WorkspaceID: fmt.Sprintf("ws-any-%d", i)},
			disp,
			fmt.Sprintf("Fallback%d.lean", i),
			fmt.Sprintf("theorem fb_%d : True := by trivial\n", i),
			nil,
		)
		if err != nil {
			t.Fatalf("fallback elaborate %d failed: %v", i, err)
		}
	}
	if rep1Hits.Load()-beforeRep1 != 3 {
		t.Fatalf("expected all 3 calls to fall back to replica 1 when replica 0 returned 503, got delta=%d", rep1Hits.Load()-beforeRep1)
	}
	lean.SetRemoteWorkerURL("")

	// 2. Local multi-process pool:
	//   (a) TryElaborateWithLocalWorkerDeps returns ErrWorkerBusy immediately when the 1 slot is occupied
	//   (b) Mid-flight RSS overrun triggers ErrWorkerMemoryLimit
	//   (c) Post-request RSS soft recycle cleanly restarts the subprocess for subsequent calls
	lean.SetWorkerProcs(1)
	if err := lean.WarmupLocalWorkerSync(); err != nil {
		t.Fatalf("WarmupLocalWorkerSync: %v", err)
	}

	var simulateHighRSS atomic.Bool
	var simulateHardRSS atomic.Bool
	inRSSPoll := make(chan struct{})
	releaseRSSPoll := make(chan struct{})
	var blockRSSOnce sync.Once

	restoreLimits := lean.SetSubprocessLimitsForTest(
		1024<<20, // 1 GiB hard limit
		256<<20,  // 256 MiB soft recycle threshold
		100,
		func(pid int) (int64, bool) {
			if pid > 0 && simulateHardRSS.Load() {
				blockRSSOnce.Do(func() {
					close(inRSSPoll)
					<-releaseRSSPoll
				})
				return 1536 << 20, true // 1.5 GiB > 1 GiB -> hard kill with ErrWorkerMemoryLimit
			}
			if pid > 0 && simulateHighRSS.Load() {
				return 512 << 20, true // 512 MiB > 256 MiB -> triggers post-request recycle
			}
			return 128 << 20, true
		},
	)
	defer restoreLimits()

	// Hold the single slot inside an elaboration long enough to hit the RSS poll (>200ms) so we can simultaneously verify:
	// - concurrent `TryElaborateWithLocalWorkerDeps` returns `ErrWorkerBusy` immediately
	// - hard RSS exceedance kills the runaway subprocess with `ErrWorkerMemoryLimit`
	scaleBytes, rErr := embeddedAssets.ReadFile("examples/ScaleVerification.lean")
	if rErr != nil {
		t.Fatalf("read ScaleVerification.lean: %v", rErr)
	}
	simulateHardRSS.Store(true)
	hardErrCh := make(chan error, 1)
	go func() {
		_, hErr := lean.TryElaborateWithLocalWorkerDeps("ws-local", "HardRSS.lean", string(scaleBytes), lean.WorkspaceResolution{MainModule: "HardRSS"})
		hardErrCh <- hErr
	}()

	<-inRSSPoll
	_, busyErr := lean.TryElaborateWithLocalWorkerDeps("ws-local", "WhileBusy.lean", "theorem wb : True := by trivial\n", lean.WorkspaceResolution{MainModule: "WhileBusy"})
	if !errors.Is(busyErr, lean.ErrWorkerBusy) {
		t.Fatalf("expected immediate ErrWorkerBusy while sole worker slot is active, got %v", busyErr)
	}
	close(releaseRSSPoll)

	if hardErr := <-hardErrCh; !errors.Is(hardErr, lean.ErrWorkerMemoryLimit) {
		t.Fatalf("expected ErrWorkerMemoryLimit on mid-flight RSS overrun, got %v", hardErr)
	}
	simulateHardRSS.Store(false)

	simulateHighRSS.Store(true)
	f1, err := lean.TryElaborateWithLocalWorkerDeps("ws-local", "Recycle1.lean", "theorem rec1 : True := by trivial\n", lean.WorkspaceResolution{MainModule: "Recycle1"})
	if err != nil || len(f1.Trees) != 1 {
		t.Fatalf("expected Recycle1 to succeed before soft recycle, got f=%+v err=%v", f1, err)
	}
	// After soft RSS recycle, WorkerActive drops to false until next request transparently restarts the slot!
	if cur := lean.DetectLocalLeanToolchain(); cur.WorkerActive {
		t.Fatalf("expected worker subprocess to be recycled after exceeding soft RSS threshold")
	}
	simulateHighRSS.Store(false)
	f2, err := lean.TryElaborateWithLocalWorkerDeps("ws-local", "Recycle2.lean", "theorem rec2 : True := by trivial\n", lean.WorkspaceResolution{MainModule: "Recycle2"})
	if err != nil || len(f2.Trees) != 1 || f2.Trees[0].Verdict != "verified" {
		t.Fatalf("expected transparent restart on Recycle2, got f=%+v err=%v", f2, err)
	}
}

func TestReducedMutationElaborationsAndExpandedForestLRU(t *testing.T) {
	// 1. Verify typical whiteboard mutations (`intro`, `constructor_and`, `left`, `exact`, and replacing an `error` tactic)
	// execute in EXACTLY 1 kernel elaboration per click (with `curForest` served from `globalForestLRU`)!
	src0 := "theorem single_pass_demo (P Q : Prop) : (P ∧ Q) → (P ∨ Q) ∧ P := by\n  sorry\n"

	beforeInit := lean.WorkerElaborationCount()
	f0 := mustElaborateLeanForTest(t, "SinglePass.lean", src0, nil)
	if delta := lean.WorkerElaborationCount() - beforeInit; delta != 1 {
		t.Fatalf("expected 1 kernel elaboration for initial source, got %d", delta)
	}

	assertOneElabMutate := func(stepName string, req lean.MutateRequest) *lean.MutateResponse {
		t.Helper()
		before := lean.WorkerElaborationCount()
		res, err := mutateLeanForTest(req, nil)
		if err != nil {
			t.Fatalf("%s failed: %v", stepName, err)
		}
		delta := lean.WorkerElaborationCount() - before
		if delta != 1 {
			t.Fatalf("%s expected EXACTLY 1 kernel elaboration, got %d\nsource:\n%s", stepName, delta, res.Forest.Source)
		}
		return res
	}

	// Click 1: `intro` (`→I`) -> pre-scaffolds `sorry` -> 1 kernel elaboration!
	m1 := assertOneElabMutate("intro hpq", lean.MutateRequest{
		Filename:   "SinglePass.lean",
		Source:     f0.Source,
		SourceHash: f0.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_single_pass_demo_r",
		ActionID:   "intro",
		Tactic:     "intro hpq",
	})

	// Click 2: `constructor_and` (`∧I`) -> pre-scaffolds `· sorry\n· sorry` -> 1 kernel elaboration!
	m2 := assertOneElabMutate("constructor_and", lean.MutateRequest{
		Filename:   "SinglePass.lean",
		Source:     m1.Forest.Source,
		SourceHash: m1.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     m1.SelectedNodeID,
		ActionID:   "constructor_and",
		Tactic:     "constructor",
	})
	if m2.Forest.Stats.OpenGoals != 2 {
		t.Fatalf("expected 2 open goals after constructor_and, got %d", m2.Forest.Stats.OpenGoals)
	}

	// Click 3: `left` (`∨I₁`) inside bullet `· sorry` -> pre-scaffolds `sorry` -> 1 kernel elaboration!
	m3 := assertOneElabMutate("left inside bullet", lean.MutateRequest{
		Filename:   "SinglePass.lean",
		Source:     m2.Forest.Source,
		SourceHash: m2.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     m2.SelectedNodeID,
		ActionID:   "left",
		Tactic:     "left",
	})

	// Click 4: Apply an invalid tactic (`exact nonexistent_xyz`) -> 1 kernel elaboration (creates an `error` node)
	mErr := assertOneElabMutate("intentional error tactic", lean.MutateRequest{
		Filename:   "SinglePass.lean",
		Source:     m3.Forest.Source,
		SourceHash: m3.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     m3.SelectedNodeID,
		ActionID:   "custom_tactic",
		Tactic:     "exact nonexistent_xyz",
	})

	// Click 5: Fix the `error` node directly (`exact hpq.1`) -> MUST execute in 1 kernel elaboration (no intermediate `sorry` round-trip!)
	mFixed := assertOneElabMutate("replace error node directly", lean.MutateRequest{
		Filename:   "SinglePass.lean",
		Source:     mErr.Forest.Source,
		SourceHash: mErr.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     mErr.SelectedNodeID,
		ActionID:   "custom_tactic",
		Tactic:     "exact hpq.1",
	})

	// Click 6: Close 2nd conjunction branch (`exact hpq.1`) -> 1 kernel elaboration, 0 open goals, `verified`!
	mDone := assertOneElabMutate("close final branch", lean.MutateRequest{
		Filename:   "SinglePass.lean",
		Source:     mFixed.Forest.Source,
		SourceHash: mFixed.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     mFixed.SelectedNodeID,
		ActionID:   "custom_tactic",
		Tactic:     "exact hpq.1",
	})
	if mDone.Forest.Trees[0].Verdict != "verified" || mDone.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected verified theorem with 0 open goals, got verdict=%s stats=%+v\nsource:\n%s",
			mDone.Forest.Trees[0].Verdict, mDone.Forest.Stats, mDone.Forest.Source)
	}

	// 2. Expanded `globalForestLRU` (> 32 entries): caching 48 distinct forests via mock dispatcher retains entry #0!
	var mockCalls atomic.Int32
	mockDisp := funcDispatcher(func(_ context.Context, _ lean.DispatchContext, filename, cleanSource string, _ lean.WorkspaceResolution) (*lean.ProofForest, error) {
		mockCalls.Add(1)
		return syntheticForest(filename, cleanSource), nil
	})
	for i := 0; i < 48; i++ {
		_, err := lean.ElaborateLeanSourceWithDispatcher(
			context.Background(),
			lean.DispatchContext{},
			mockDisp,
			fmt.Sprintf("CacheCap%d.lean", i),
			fmt.Sprintf("theorem cap_%d : True := by trivial\n", i),
			nil,
		)
		if err != nil {
			t.Fatalf("cache populate %d: %v", i, err)
		}
	}
	callsAfterPopulate := mockCalls.Load()
	_, err := lean.ElaborateLeanSourceWithDispatcher(
		context.Background(),
		lean.DispatchContext{},
		mockDisp,
		"CacheCap0.lean",
		"theorem cap_0 : True := by trivial\n",
		nil,
	)
	if err != nil {
		t.Fatalf("cache re-read 0: %v", err)
	}
	if mockCalls.Load() != callsAfterPopulate {
		t.Fatalf("expected CacheCap0.lean to remain warm in 256-entry globalForestLRU after 48 inserts (evicted under old 32-entry cap)")
	}
}

func TestPerWorkspaceLockingAndInMemoryMetadataIndexConcurrency(t *testing.T) {
	store, err := server.NewWorkspaceStore(embeddedAssets, t.TempDir(), server.StoreConfig{})
	if err != nil {
		t.Fatalf("NewWorkspaceStore: %v", err)
	}

	// Probing nonexistent IDs must return ErrWorkspaceNotFound cleanly
	for i := 0; i < 100; i++ {
		_, lErr := store.LoadWorkspace(fmt.Sprintf("nonexistent-probe-%d", i))
		if !errors.Is(lErr, server.ErrWorkspaceNotFound) {
			t.Fatalf("expected ErrWorkspaceNotFound for probe %d, got %v", i, lErr)
		}
	}

	const workers = 6
	var wg sync.WaitGroup
	errCh := make(chan error, workers*10)

	localPrincipal := server.Principal{
		UserID:        server.OwnerLocal,
		Authenticated: true,
		CanPersist:    true,
		CanExecute:    true,
	}

	// Concurrently create, save, rename, list, read source map, update meta, and delete independent workspaces
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			title := fmt.Sprintf("Concurrent Lab %d", id)
			snap, cErr := store.CreateWorkspaceFor(server.OwnerLocal, title, "")
			if cErr != nil {
				errCh <- fmt.Errorf("worker %d CreateWorkspaceFor: %w", id, cErr)
				return
			}
			wsID := snap.ID

			for step := 0; step < 5; step++ {
				pathA := fmt.Sprintf("Mod%d/PartA.lean", step)
				pathB := fmt.Sprintf("Mod%d/PartB.lean", step)
				_, _, sErr := store.SaveFiles(wsID, []server.BatchFileUpdate{
					{Path: pathA, Source: fmt.Sprintf("theorem a_%d : True := by trivial\n", step), UpdateLayout: true},
					{Path: pathB, Source: fmt.Sprintf("theorem b_%d : True := by trivial\n", step), UpdateLayout: true},
				}, pathB, true)
				if sErr != nil {
					errCh <- fmt.Errorf("worker %d step %d SaveFiles: %w", id, step, sErr)
					return
				}

				if _, rErr := store.ReadSourceMap(wsID); rErr != nil {
					errCh <- fmt.Errorf("worker %d step %d ReadSourceMap: %w", id, step, rErr)
					return
				}

				if list, lErr := store.ListWorkspacesFor(localPrincipal); lErr != nil || len(list) == 0 {
					errCh <- fmt.Errorf("worker %d step %d ListWorkspacesFor: err=%v len=%d", id, step, lErr, len(list))
					return
				}
			}

			updSnap, uErr := store.UpdateWorkspaceMeta(wsID, fmt.Sprintf("Renamed Lab %d", id), "Mod4/PartA.lean", "")
			if uErr != nil {
				errCh <- fmt.Errorf("worker %d UpdateWorkspaceMeta: %w", id, uErr)
				return
			}
			if updSnap.Title != fmt.Sprintf("Renamed Lab %d", id) || updSnap.ActiveFile != "Mod4/PartA.lean" {
				errCh <- fmt.Errorf("worker %d unexpected updated meta: %+v", id, updSnap.WorkspaceMeta)
				return
			}

			if id%2 == 0 {
				if dErr := store.DeleteWorkspace(wsID); dErr != nil {
					errCh <- fmt.Errorf("worker %d DeleteWorkspace: %w", id, dErr)
					return
				}
			}
		}(w)
	}

	wg.Wait()
	close(errCh)
	for e := range errCh {
		t.Fatal(e)
	}

	finalList, err := store.ListWorkspacesFor(localPrincipal)
	if err != nil {
		t.Fatalf("final ListWorkspaces: %v", err)
	}
	// 5 seeded templates + 3 odd-numbered surviving lab workspaces = 8 workspaces
	if len(finalList) != 8 {
		t.Fatalf("expected 8 workspaces in in-memory index (5 templates + 3 surviving labs), got %d: %+v", len(finalList), finalList)
	}
}
