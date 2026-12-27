// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

func TestFairQueuePerActorCapRoundRobinAndLimits(t *testing.T) {
	// 1. Per-actor concurrency cap on a 2-slot pool:
	// Actor A starts 2 slow elaborations; A's 1st occupies 1 slot and A's 2nd queues,
	// leaving slot #2 immediately open for Actor B without waiting behind Actor A.
	a1Started := make(chan struct{})
	releaseA := make(chan struct{})
	var bCompletedBeforeAReleased atomic.Bool

	disp2 := funcAdapter(func(_ context.Context, meta prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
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
		return syntheticForest(in.Filename, in.Source), nil
	})

	_, mux2 := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(headerAuthenticator{}),
		WithProverAdapter(disp2),
		WithQueueConfig(QueueConfig{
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
	time.Sleep(15 * time.Millisecond)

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

	disp1 := funcAdapter(func(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
		if in.Filename == "Blocker.lean" {
			close(blockerStarted)
			<-releaseBlocker
			return syntheticForest(in.Filename, in.Source), nil
		}
		executionOrderMu.Lock()
		executionOrder = append(executionOrder, in.Filename)
		executionOrderMu.Unlock()
		time.Sleep(5 * time.Millisecond)
		return syntheticForest(in.Filename, in.Source), nil
	})

	_, mux1 := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(headerAuthenticator{}),
		WithProverAdapter(disp1),
		WithQueueConfig(QueueConfig{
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
	// so Alice's 3rd request is rejected with HTTP 429 even though global queue (2/3) still has space.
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

	// Meanwhile Bob can still enqueue into the 3rd global queue slot.
	chB1 := sendAsync("user:bob", "B1.lean")
	time.Sleep(10 * time.Millisecond)

	// Queue now has 3 items (A1, A2, B1 == MaxQueueDepth=3).
	// A 4th queued item from Charlie fails immediately with 503 Service Unavailable (ErrQueueFull).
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

	// Release blocker: Round-Robin schedules A1 -> B1 -> A2 (Bob is never starved behind A2).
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
		if r.URL.Path == "/v1/info" || r.URL.Path == "/healthz" {
			_ = json.NewEncoder(w).Encode(funcAdapter(nil).Info(r.Context()))
			return
		}
		if forceAllBusy.Load() {
			w.WriteHeader(http.StatusServiceUnavailable)
			_ = json.NewEncoder(w).Encode(prover.WorkerElaborateResponse{
				Error:     "all worker slots are busy",
				ErrorCode: "busy",
				Busy:      true,
			})
			return
		}
		var req prover.ElaborateInput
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
		_ = json.NewEncoder(w).Encode(prover.WorkerElaborateResponse{
			Forest: syntheticForest(req.Filename, req.Source),
		})
	}))
	defer mockWorker.Close()

	reg := prover.NewRegistry()
	reg.SetRemoteWorkerURLs(mockWorker.URL)

	_, mux := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(headerAuthenticator{}),
		WithProverRegistry(reg),
		WithEnableForestCache(false),
		WithQueueConfig(QueueConfig{
			MaxConcurrency:      1,
			MaxQueueDepth:       8,
			MaxPerActorInFlight: 1,
			MaxPerActorQueued:   4,
		}),
	)

	// 1. Start ActiveFirst.lean, then cancel its HTTP context AFTER worker execution began:
	//    the remote worker call still runs to completion so warm EnvCache state is preserved.
	ctx1, cancel1 := context.WithCancel(context.Background())
	done1 := make(chan struct{})
	var rec1Code int
	go func() {
		defer close(done1)
		req := newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]string{
			"filename": "ActiveFirst.lean",
			"source":   "theorem active_one : True := by trivial\n",
		}).WithContext(ctx1)
		req.Header.Set("X-Test-Actor", "user:one")
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, req)
		rec1Code = rec.Code
	}()
	select {
	case <-firstStarted:
	case <-done1:
		t.Skipf("loopback httptest worker unreachable in restricted test sandbox (HTTP %d); skipping socket worker test", rec1Code)
	}

	// 2. While ActiveFirst holds the single worker slot, enqueue QueuedCancel.lean and cancel its context before releaseFirst.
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
	cancel2()
	<-done2

	cancel1()
	time.Sleep(10 * time.Millisecond)
	close(releaseFirst)
	<-firstCompleted
	<-done1

	if got := workerCallsForCanceled.Load(); got != 0 {
		t.Fatalf("expected 0 backend worker calls for request canceled while queued, got %d", got)
	}

	// 3. Pre-execution cancellation during HTTP 503 Busy retry backoff aborts immediately.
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
	disp := funcAdapter(func(_ context.Context, meta prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
		if meta.ActorKey == "user:heavy" && strings.HasPrefix(in.Filename, "Runaway") {
			n := strikeCount.Add(1)
			if n == 1 {
				return nil, fmt.Errorf("%w (simulated timeout)", prover.ErrWorkerTimeout)
			}
			return nil, fmt.Errorf("%w (simulated RSS overrun)", prover.ErrWorkerMemoryLimit)
		}
		return syntheticForest(in.Filename, in.Source), nil
	})

	_, mux := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(headerAuthenticator{}),
		WithProverAdapter(disp),
		WithQueueConfig(QueueConfig{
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

	// Next request from user:heavy during cooldown is rejected with HTTP 429 + Retry-After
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

	// Meanwhile user:normal is completely unaffected (HTTP 200 OK)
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

	// Advance clock past 20s cooldown -> user:heavy recovers cleanly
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

func TestProxyQueueActorCooldownIsolation(t *testing.T) {
	auth, err := NewAuthenticator(AuthConfig{
		Mode:                  AuthModeProxy,
		TrustedProxyCIDRs:     "127.0.0.0/8",
		AllowPublicPlayground: true,
	})
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}
	disp := funcAdapter(func(_ context.Context, meta prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
		if meta.ActorKey == "user:alice@example.edu" && strings.Contains(in.Source, "boom") {
			return nil, prover.ErrWorkerTimeout
		}
		f := syntheticForest(in.Filename, in.Source)
		f.Source = in.Source
		return f, nil
	})
	srv, mux := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(auth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverAdapter(disp),
		WithQueueConfig(QueueConfig{
			MaxConcurrency:   2,
			CooldownStrikes:  2,
			CooldownWindow:   time.Minute,
			CooldownDuration: 20 * time.Second,
		}),
	)
	srv.AddAllowedHosts("proof.example.edu")

	// Alice triggers 2 timeout strikes -> 3rd request from Alice receives `429` (`Retry-After`),
	// while Bob (`user:bob@example.edu`) and Guest (`ip:203.0.113.55` via trusted XFF) succeed `200`.
	for i := 0; i < 2; i++ {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newProxyReq(t, http.MethodPost, "/api/elaborate", "alice@example.edu", map[string]string{
			"filename": "Main.lean",
			"source":   "-- boom",
		}))
	}

	recAliceCooled := httptest.NewRecorder()
	mux.ServeHTTP(recAliceCooled, newProxyReq(t, http.MethodPost, "/api/elaborate", "alice@example.edu", map[string]string{
		"filename": "Main.lean",
		"source":   "theorem ok : True := trivial",
	}))
	if recAliceCooled.Code != http.StatusTooManyRequests || recAliceCooled.Header().Get("Retry-After") == "" {
		t.Fatalf("expected Alice to hit 429 cooldown with Retry-After, got %d (hdr=%q)", recAliceCooled.Code, recAliceCooled.Header().Get("Retry-After"))
	}

	recBobOK := httptest.NewRecorder()
	mux.ServeHTTP(recBobOK, newProxyReq(t, http.MethodPost, "/api/elaborate", "bob@example.edu", map[string]string{
		"filename": "Main.lean",
		"source":   "theorem ok : True := trivial",
	}))
	if recBobOK.Code != http.StatusOK {
		t.Fatalf("expected Bob to remain unaffected by Alice cooldown, got %d: %s", recBobOK.Code, recBobOK.Body.String())
	}

	guestReq := newProxyReq(t, http.MethodPost, "/api/elaborate", "", map[string]string{
		"filename": "Main.lean",
		"source":   "theorem ok : True := trivial",
	})
	guestReq.Header.Set("X-Forwarded-For", "203.0.113.55")
	recGuestOK := httptest.NewRecorder()
	mux.ServeHTTP(recGuestOK, guestReq)
	if recGuestOK.Code != http.StatusOK {
		t.Fatalf("expected Guest IP 203.0.113.55 to remain unaffected by Alice cooldown, got %d: %s", recGuestOK.Code, recGuestOK.Body.String())
	}
}

func TestQueueFullWorkspaceEndpointsSkipElaborationCleanly(t *testing.T) {
	_, mux := buildAuthTestStack(t, t.TempDir(), AuthConfig{
		Mode: AuthModeProxy,
	}, StoreConfig{SharedMode: true}, alwaysBusyAdapter{})

	// 1. Direct `/api/elaborate` returns `503 Service Unavailable`.
	recElab := httptest.NewRecorder()
	mux.ServeHTTP(recElab, newProxyReq(t, http.MethodPost, "/api/elaborate", "alice@example.edu", map[string]string{
		"filename": "Main.lean",
		"source":   "theorem busy_test : True := trivial\n",
	}))
	if recElab.Code != http.StatusServiceUnavailable {
		t.Fatalf("expected 503 on /api/elaborate when busy, got %d (%s)", recElab.Code, recElab.Body.String())
	}

	// 2. Importing, opening, batch-saving, and forking uncached workspace sources succeed (`201`/`200`)
	//    with `forest == nil` and `elaborationSkipped != ""` — never fabricating a Line-1 Lean diagnostic.
	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newProxyReq(t, http.MethodPost, "/api/workspaces/import", "alice@example.edu", map[string]any{
		"title": "Busy Import",
		"files": []map[string]string{{"path": "Main.lean", "content": "theorem uncached_busy_open_1 : True := trivial\n"}},
	}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("import while busy failed: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var created WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &created)
	if created.Forest != nil || created.ElaborationSkipped == "" {
		t.Fatalf("expected Forest==nil and ElaborationSkipped set on import under load, got forest=%+v skip=%q", created.Forest, created.ElaborationSkipped)
	}

	recGet := httptest.NewRecorder()
	mux.ServeHTTP(recGet, newProxyReq(t, http.MethodGet, "/api/workspaces/"+created.ID, "alice@example.edu", nil))
	if recGet.Code != http.StatusOK {
		t.Fatalf("get while busy failed: %d", recGet.Code)
	}
	var opened WorkspaceSnapshot
	_ = json.Unmarshal(recGet.Body.Bytes(), &opened)
	if opened.Forest != nil || opened.ElaborationSkipped == "" {
		t.Fatalf("expected Forest==nil and ElaborationSkipped set on open under load, got forest=%+v skip=%q", opened.Forest, opened.ElaborationSkipped)
	}

	recSave := httptest.NewRecorder()
	mux.ServeHTTP(recSave, newProxyReq(t, http.MethodPut, "/api/workspaces/"+created.ID+"/files", "alice@example.edu", map[string]any{
		"files":     []map[string]any{{"path": "Main.lean", "source": "theorem uncached_busy_save_2 : True := trivial\n"}},
		"elaborate": true,
	}))
	if recSave.Code != http.StatusOK {
		t.Fatalf("save while busy failed: %d %s", recSave.Code, recSave.Body.String())
	}
	var saveResp struct {
		Forest             *prover.ProofForest `json:"forest"`
		ElaborationSkipped string              `json:"elaborationSkipped"`
		Workspace          WorkspaceSnapshot   `json:"workspace"`
	}
	_ = json.Unmarshal(recSave.Body.Bytes(), &saveResp)
	if saveResp.Forest != nil || saveResp.ElaborationSkipped == "" || saveResp.Workspace.Files[0].Source != "theorem uncached_busy_save_2 : True := trivial\n" {
		t.Fatalf("expected save under load to persist source with forest=nil & elaborationSkipped, got %+v", saveResp)
	}

	recFork := httptest.NewRecorder()
	mux.ServeHTTP(recFork, newProxyReq(t, http.MethodPost, "/api/workspaces/"+created.ID+"/fork", "alice@example.edu", map[string]any{
		"files": []map[string]any{{"path": "Main.lean", "source": "theorem uncached_busy_fork_3 : True := trivial\n"}},
	}))
	if recFork.Code != http.StatusCreated {
		t.Fatalf("fork while busy failed: %d %s", recFork.Code, recFork.Body.String())
	}
	var forked WorkspaceSnapshot
	_ = json.Unmarshal(recFork.Body.Bytes(), &forked)
	if forked.Forest != nil || forked.ElaborationSkipped == "" {
		t.Fatalf("expected Forest==nil and ElaborationSkipped set on fork under load, got forest=%+v skip=%q", forked.Forest, forked.ElaborationSkipped)
	}
}
