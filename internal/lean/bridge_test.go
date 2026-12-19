package lean

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"proof-forest/internal/prover"
)

func stubWorkerForest() *ProofForest {
	return &ProofForest{
		EngineMode: "lean4-proof-only",
		Trees: []DerivationTree{{
			ID:        "tree_ok",
			Name:      "ok",
			DeclKind:  "theorem",
			Statement: "True",
			Verdict:   "verified",
			RootID:    "tree_ok_r",
			Nodes: []*DerivationNode{{
				ID:       "tree_ok_r",
				TreeID:   "tree_ok",
				Goal:     "True",
				Tactic:   "trivial",
				RuleName: "trivial",
				RuleKind: "axiom",
				Status:   "closed",
			}},
		}},
		Stats: ForestStats{TotalTrees: 1, TotalNodes: 1},
	}
}

func TestWorkerPoolSoftAffinityBusyFallbackAndRSSHygiene(t *testing.T) {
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
				_ = json.NewEncoder(w).Encode(WorkerElaborateResponse{
					Error: "all Lean 4 worker slots are busy",
					Busy:  true,
				})
				return
			}
			hits.Add(1)
			var req WorkerElaborateRequest
			_ = json.NewDecoder(r.Body).Decode(&req)
			_ = json.NewEncoder(w).Encode(WorkerElaborateResponse{
				Forest: stubWorkerForest(),
			})
		}))
	}

	srv0 := makeMockWorker(&rep0Hits, &rep0ForceBusy)
	defer srv0.Close()
	srv1 := makeMockWorker(&rep1Hits, nil)
	defer srv1.Close()

	t.Cleanup(func() {
		SetRemoteWorkerURL("")
		SetWorkerProcs(0)
	})
	SetRemoteWorkerURL(srv0.URL + "," + srv1.URL)

	st := DetectLeanToolchain()
	if !st.LeanDetected || st.WorkerSlots != 2 {
		t.Fatalf("expected aggregate WorkerSlots=2 across 2 remote replicas, got %+v", st)
	}

	// Repeated elaborations for the same workspace stick deterministically to the same replica
	disp := DefaultWorkerDispatcher()
	for i := 0; i < 4; i++ {
		_, err := ElaborateLeanSource(
			context.Background(),
			DispatchContext{WorkspaceID: "ws-sticky-check"},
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

	// If replica 0 returns HTTP 503 Busy, traffic seamlessly falls back to replica 1
	rep0ForceBusy.Store(true)
	beforeRep1 := rep1Hits.Load()
	for i := 0; i < 3; i++ {
		_, err := ElaborateLeanSource(
			context.Background(),
			DispatchContext{WorkspaceID: fmt.Sprintf("ws-any-%d", i)},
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
	SetRemoteWorkerURL("")

	// 2. Local multi-process pool:
	//   (a) TryElaborateLocal returns ErrWorkerBusy immediately when the sole slot is occupied
	//   (b) Mid-flight RSS overrun triggers ErrWorkerMemoryLimit
	//   (c) Post-request RSS soft recycle cleanly restarts the subprocess for subsequent calls
	SetWorkerProcs(1)
	if err := WarmupLocalWorkerSync(); err != nil {
		t.Fatalf("WarmupLocalWorkerSync: %v", err)
	}

	var simulateHighRSS atomic.Bool
	var simulateHardRSS atomic.Bool
	inRSSPoll := make(chan struct{})
	releaseRSSPoll := make(chan struct{})
	var blockRSSOnce sync.Once

	restoreLimits := setSubprocessLimitsForTest(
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

	// Generate a self-contained multi-theorem omega batch (>200ms until killed on first RSS poll tick)
	var heavySrc strings.Builder
	for i := 0; i < 140; i++ {
		fmt.Fprintf(&heavySrc, "theorem rss_step_%d (a b c : Nat) (h1 : a < b) (h2 : b < c) : a + 1 ≤ c := by\n  omega\n\n", i)
	}
	simulateHardRSS.Store(true)
	hardErrCh := make(chan error, 1)
	go func() {
		_, hErr := TryElaborateLocal("ws-local", "HardRSS.lean", heavySrc.String(), WorkspaceResolution{MainModule: "HardRSS"})
		hardErrCh <- hErr
	}()

	<-inRSSPoll
	_, busyErr := TryElaborateLocal("ws-local", "WhileBusy.lean", "theorem wb : True := by trivial\n", WorkspaceResolution{MainModule: "WhileBusy"})
	if !errors.Is(busyErr, ErrWorkerBusy) {
		t.Fatalf("expected immediate ErrWorkerBusy while sole worker slot is active, got %v", busyErr)
	}
	close(releaseRSSPoll)

	if hardErr := <-hardErrCh; !errors.Is(hardErr, ErrWorkerMemoryLimit) {
		t.Fatalf("expected ErrWorkerMemoryLimit on mid-flight RSS overrun, got %v", hardErr)
	}
	simulateHardRSS.Store(false)

	simulateHighRSS.Store(true)
	f1, err := TryElaborateLocal("ws-local", "Recycle1.lean", "theorem rec1 : True := by trivial\n", WorkspaceResolution{MainModule: "Recycle1"})
	if err != nil || len(f1.Trees) != 1 {
		t.Fatalf("expected Recycle1 to succeed before soft recycle, got f=%+v err=%v", f1, err)
	}
	// After soft RSS recycle, WorkerActive drops to false until next request transparently restarts the slot
	if cur := DetectLocalLeanToolchain(); cur.WorkerActive {
		t.Fatalf("expected worker subprocess to be recycled after exceeding soft RSS threshold")
	}
	simulateHighRSS.Store(false)
	f2, err := TryElaborateLocal("ws-local", "Recycle2.lean", "theorem rec2 : True := by trivial\n", WorkspaceResolution{MainModule: "Recycle2"})
	if err != nil || len(f2.Trees) != 1 || f2.Trees[0].Verdict != "verified" {
		t.Fatalf("expected transparent restart on Recycle2, got f=%+v err=%v", f2, err)
	}
}

func TestSinglePassMutationElaborationsAndForestLRU(t *testing.T) {
	// 1. Verify interactive whiteboard mutations (`intro`, `constructor_and`, `left`, `exact`, and replacing an `error` tactic)
	// execute in EXACTLY 1 kernel elaboration per click (with `curForest` served from `globalForestLRU`).
	src0 := "theorem single_pass_demo (P Q : Prop) : (P ∧ Q) → (P ∨ Q) ∧ P := by\n  sorry\n"

	beforeInit := workerElaborationCount()
	f0 := mustElaborateLean(t, "SinglePass.lean", src0, nil)
	if delta := workerElaborationCount() - beforeInit; delta != 1 {
		t.Fatalf("expected 1 kernel elaboration for initial source, got %d", delta)
	}

	assertOneElabMutate := func(stepName string, req MutateRequest) *MutateResponse {
		t.Helper()
		before := workerElaborationCount()
		res, err := mutateLean(req, nil)
		if err != nil {
			t.Fatalf("%s failed: %v", stepName, err)
		}
		delta := workerElaborationCount() - before
		if delta != 1 {
			t.Fatalf("%s expected EXACTLY 1 kernel elaboration, got %d\nsource:\n%s", stepName, delta, res.Forest.Source)
		}
		return res
	}

	m1 := assertOneElabMutate("intro hpq", MutateRequest{
		Filename:   "SinglePass.lean",
		Source:     f0.Source,
		SourceHash: f0.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_single_pass_demo_r",
		ActionID:   "intro",
		Tactic:     "intro hpq",
	})

	m2 := assertOneElabMutate("constructor_and", MutateRequest{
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

	m3 := assertOneElabMutate("left inside bullet", MutateRequest{
		Filename:   "SinglePass.lean",
		Source:     m2.Forest.Source,
		SourceHash: m2.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     m2.SelectedNodeID,
		ActionID:   "left",
		Tactic:     "left",
	})

	mErr := assertOneElabMutate("intentional error tactic", MutateRequest{
		Filename:   "SinglePass.lean",
		Source:     m3.Forest.Source,
		SourceHash: m3.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     m3.SelectedNodeID,
		ActionID:   "custom_tactic",
		Tactic:     "exact nonexistent_xyz",
	})

	mFixed := assertOneElabMutate("replace error node directly", MutateRequest{
		Filename:   "SinglePass.lean",
		Source:     mErr.Forest.Source,
		SourceHash: mErr.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     mErr.SelectedNodeID,
		ActionID:   "custom_tactic",
		Tactic:     "exact hpq.1",
	})

	mDone := assertOneElabMutate("close final branch", MutateRequest{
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

	// 2. Bounded `forestCache` retains entries within capacity and evicts oldest entries past capacity
	cache := newForestCache(defaultForestCacheMaxEntries, defaultForestCacheMaxBytes)
	for i := 0; i < 48; i++ {
		cache.Put(fmt.Sprintf("k-%d", i), stubWorkerForest())
	}
	if cache.Get("k-0") == nil {
		t.Fatalf("expected k-0 to remain warm in 256-entry forestCache after 48 inserts")
	}
	smallCache := newForestCache(4, defaultForestCacheMaxBytes)
	for i := 0; i < 6; i++ {
		smallCache.Put(fmt.Sprintf("s-%d", i), stubWorkerForest())
	}
	if smallCache.Get("s-0") != nil || smallCache.Get("s-5") == nil {
		t.Fatalf("expected oldest entry s-0 evicted and s-5 retained in 4-entry forestCache")
	}
}

func TestWorkerTimeoutScalingShutdownRaceAndHealthPayload(t *testing.T) {
	t.Cleanup(func() {
		SetWorkerRequestTimeout(0)
		_ = SetLeanMode(LeanModeProofOnly)
	})

	// 1. Default timeouts preserve 65s HTTP client timeout and 75s HTTP server WriteTimeout
	SetWorkerRequestTimeout(0)
	if got := RecommendedHTTPWriteTimeout(); got != 75*time.Second {
		t.Fatalf("expected default RecommendedHTTPWriteTimeout=75s, got %s", got)
	}
	if got := effectiveRemoteHTTPTimeout(); got != 65*time.Second {
		t.Fatalf("expected default effectiveRemoteHTTPTimeout=65s, got %s", got)
	}

	// 2. Scaling when LEAN_WORKER_TIMEOUT > 60s
	SetWorkerRequestTimeout(90 * time.Second)
	if got := effectiveRemoteHTTPTimeout(); got != 100*time.Second {
		t.Fatalf("expected effectiveRemoteHTTPTimeout=100s (90s+10s), got %s", got)
	}
	if got := RecommendedHTTPWriteTimeout(); got != 110*time.Second {
		t.Fatalf("expected RecommendedHTTPWriteTimeout=110s (90s+20s), got %s", got)
	}

	// 3. `shutdownWhenIdle` race stress: concurrent releaseSlot vs shutdownWhenIdle never deadlocks
	pool := newWorkerPool()
	done := make(chan struct{})
	go func() {
		defer close(done)
		for iter := 0; iter < 500; iter++ {
			slot := &leanWorkerSlot{}
			slot.busy.Store(true)
			var wg sync.WaitGroup
			wg.Add(2)
			go func() {
				defer wg.Done()
				pool.releaseSlot(slot)
			}()
			go func() {
				defer wg.Done()
				slot.shutdownWhenIdle(pool)
			}()
			wg.Wait()
		}
	}()
	select {
	case <-done:
	case <-time.After(3 * time.Second):
		t.Fatalf("shutdownWhenIdle deadlocked on lost waitSignal wakeup")
	}

	// 4. Shared WorkerHealthResponse JSON fields
	hr := NewWorkerHealthResponse(RuntimeStatus{
		LeanDetected: true,
		WorkerActive: true,
		WorkerSlots:  2,
		BusySlots:    1,
		LeanVersion:  "Lean 4.36.0",
		LeanMode:     LeanModeProofOnly,
		EngineMode:   "lean4-proof-only",
		GoArch:       "linux/arm64",
	})
	raw, err := json.Marshal(hr)
	if err != nil {
		t.Fatalf("marshal WorkerHealthResponse: %v", err)
	}
	var decoded WorkerHealthResponse
	if err := json.Unmarshal(raw, &decoded); err != nil || !decoded.OK || decoded.WorkerSlots != 2 || decoded.BusySlots != 1 {
		t.Fatalf("unexpected round-tripped WorkerHealthResponse: %+v (err=%v)", decoded, err)
	}
}

func TestRocqStubProverDriverDiagnostics(t *testing.T) {
	drv := DriverForFilename("Example.v")
	forest, err := drv.Elaborate(context.Background(), DispatchContext{}, "Example.v", "Theorem t : True. Proof. exact I. Qed.\n", nil)
	if err != nil {
		t.Fatalf("Rocq stub Elaborate returned unexpected error: %v", err)
	}
	if forest == nil || len(forest.Diagnostics) != 1 {
		t.Fatalf("expected 1 info diagnostic from Rocq stub, got %+v", forest)
	}
	msg := forest.Diagnostics[0].Message
	if !strings.Contains(msg, "planned for a future release") || strings.Contains(msg, "not configured") {
		t.Fatalf("expected roadmap diagnostic message without 'not configured', got %q", msg)
	}
	if _, mErr := drv.Mutate(context.Background(), DispatchContext{}, MutateRequest{}, nil); mErr == nil || strings.Contains(mErr.Error(), "not configured") {
		t.Fatalf("expected roadmap mutation error without 'not configured', got %v", mErr)
	}
}

func TestProcStatusRssAnonUTF16ColumnsDiagnosticOrderAndStdoutIsolation(t *testing.T) {
	// 1. `/proc/<pid>/status` RssAnon parsing ignores huge mmap `.olean` RssFile pages
	statusSample := `Name:	lean
VmPeak:	 2410000 kB
VmRSS:	 1920000 kB
RssAnon:	   48000 kB
RssFile:	 1872000 kB
RssShmem:	       0 kB
`
	anonBytes, ok := parseProcStatusRssAnonBytes(statusSample)
	if !ok || anonBytes != 48000*1024 {
		t.Fatalf("expected RssAnon=48000 KiB, got bytes=%d ok=%v", anonBytes, ok)
	}
	fallbackSample := "Name:\tlean\nVmRSS:\t  512000 kB\n"
	fbBytes, fbOK := parseProcStatusRssAnonBytes(fallbackSample)
	if !fbOK || fbBytes != 512000*1024 {
		t.Fatalf("expected VmRSS fallback=512000 KiB, got bytes=%d ok=%v", fbBytes, fbOK)
	}

	// 2. Non-BMP math characters (`𝕜` = U+1D55C, 2 UTF-16 code units) produce exact 1-based UTF-16 columns,
	//    and diagnostics across skipped proof-only commands and type errors appear in document line order.
	nonBMPSrc := "theorem bad_early : 1 = 2 := rfl\n#eval 1 + 1\nexample (𝕜 : Nat) : 𝕜 = 𝕜 + 1 := rfl\n"
	f := mustElaborateLean(t, "NonBMP.lean", nonBMPSrc, nil)
	if len(f.Diagnostics) < 3 {
		t.Fatalf("expected >=3 diagnostics, got %+v", f.Diagnostics)
	}
	for i := 1; i < len(f.Diagnostics); i++ {
		if f.Diagnostics[i].Line < f.Diagnostics[i-1].Line {
			t.Fatalf("expected diagnostics sorted in document order, got %+v", f.Diagnostics)
		}
	}
	var line3Diag *Diagnostic
	for i := range f.Diagnostics {
		if f.Diagnostics[i].Line == 3 && f.Diagnostics[i].Severity == "error" {
			line3Diag = &f.Diagnostics[i]
			break
		}
	}
	if line3Diag == nil {
		t.Fatalf("expected error diagnostic on line 3, got %+v", f.Diagnostics)
	}
	// Line 3: `example (𝕜 : Nat) : 𝕜 = 𝕜 + 1 := rfl`
	// Preceding `rfl` has 33 runes including three `𝕜` (each 2 UTF-16 units) -> 36 UTF-16 units -> 1-based col 37..40.
	if line3Diag.Column != 37 || line3Diag.EndColumn != 40 {
		t.Fatalf("expected UTF-16 1-based column 37..40 on line 3 `rfl`, got col=%d endCol=%d (%+v)",
			line3Diag.Column, line3Diag.EndColumn, *line3Diag)
	}

	// 3. Dedicated IPC pipe isolates JSON protocol from direct stdout writes (`IO.println` & `/dev/stdout`) in full mode.
	t.Cleanup(func() { _ = SetLeanMode(LeanModeProofOnly) })
	if err := SetLeanMode(LeanModeFull); err != nil {
		t.Fatalf("SetLeanMode(full): %v", err)
	}
	noisyFullSrc := `import Lean

elab "noisy_stdout_tac" : tactic => do
  IO.println "{\"id\":99999,\"error\":\"injected fake worker json on stdout\"}"
  let h ← IO.FS.Handle.mk "/dev/stdout" .append
  h.putStrLn "RAW_FD1_NOISE"
  h.flush

#eval 20 + 22

theorem survives_stdout_noise : True := by
  noisy_stdout_tac
  trivial
`
	fullForest := mustElaborateLean(t, "NoisyFull.lean", noisyFullSrc, nil)
	if len(fullForest.Trees) != 1 || fullForest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected verified tree in full mode despite direct stdout writes, got trees=%+v diags=%+v",
			fullForest.Trees, fullForest.Diagnostics)
	}
	sawEval42 := false
	for _, d := range fullForest.Diagnostics {
		if d.Severity == "info" && strings.TrimSpace(d.Message) == "42" {
			sawEval42 = true
		}
	}
	if !sawEval42 {
		t.Fatalf("expected #eval info diagnostic '42' to remain intact, got %+v", fullForest.Diagnostics)
	}
}

func TestLeanAdapterConformanceProofOnlyFullAndOverHTTP(t *testing.T) {
	t.Cleanup(func() {
		_ = SetLeanMode(LeanModeProofOnly)
		SetEnvironmentIdentity("", "")
	})

	fx := prover.ConformanceFixture{
		ValidFilename: "Conform.lean",
		ValidSource:   "theorem conf_id (P : Prop) (hp : P) : P := by\n  exact hp\n",
		InvalidSource: "theorem conf_bad : 1 = 2 := by\n  rfl\n",
		ImportFiles: map[string]string{
			"Pkg/Base.lean": "theorem pkg_base_true : True := by\n  trivial\n",
			"Pkg/Main.lean": "import Pkg.Base\n\ntheorem pkg_use : True := by\n  exact pkg_base_true\n",
		},
		ImportMainFile:  "Pkg/Main.lean",
		ImportMainSrc:   "import Pkg.Base\n\ntheorem pkg_use : True := by\n  exact pkg_base_true\n",
		MutateOpenSrc:   "theorem conf_open (P : Prop) : P → P := by\n  sorry\n",
		MutateOperation: "apply_tactic",
		MutateTactic:    "intro hp",
	}

	// 1. In-process `proof-only` mode
	if err := SetLeanMode(LeanModeProofOnly); err != nil {
		t.Fatal(err)
	}
	localAdapter := NewLocalAdapter()
	prover.RunAdapterConformanceSuite(t, localAdapter, fx)

	// 2. Remote HTTP Worker API v1 (`NewDaemonAdapter` + `prover.NewWorkerHTTPHandler` + `prover.RemotePoolAdapter`)
	daemon := NewDaemonAdapter()
	httpSrv := httptest.NewServer(prover.NewWorkerHTTPHandler(daemon))
	defer httpSrv.Close()

	probedInfo, ok := prover.ProbeWorkerInfo(httpSrv.URL)
	if !ok {
		t.Fatalf("expected HTTP daemon /v1/info probe to succeed")
	}
	remotePool := prover.NewRemotePoolAdapter([]string{httpSrv.URL}, probedInfo.Environment, nil)
	prover.RunAdapterConformanceSuite(t, remotePool, fx)

	// 3. In-process `full` mode
	if err := SetLeanMode(LeanModeFull); err != nil {
		t.Fatal(err)
	}
	prover.RunAdapterConformanceSuite(t, localAdapter, fx)
}
