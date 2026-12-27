// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package lean

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"net/http/httptest"
	"os"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/prover"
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

func TestWorkerPoolBusyRejectionAndRSSHygiene(t *testing.T) {
	rt := requireLocalLean(t)
	t.Cleanup(func() {
		SetWorkerProcs(0)
	})

	// Local multi-process pool:
	//   (a) Non-blocking `tryElaborate` (used by `NewDaemonAdapter`) returns ErrWorkerBusy immediately when the sole slot is occupied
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
		_, hErr := globalWorkerPool.tryElaborate(context.Background(), rt.LeanPath, "", "ws-local", "HardRSS.lean", heavySrc.String(), WorkspaceResolution{MainModule: "HardRSS"})
		hardErrCh <- hErr
	}()

	<-inRSSPoll
	_, busyErr := globalWorkerPool.tryElaborate(context.Background(), rt.LeanPath, "", "ws-local", "WhileBusy.lean", "theorem wb : True := by trivial\n", WorkspaceResolution{MainModule: "WhileBusy"})
	if !errors.Is(busyErr, ErrWorkerBusy) {
		t.Fatalf("expected immediate ErrWorkerBusy while sole worker slot is active, got %v", busyErr)
	}
	close(releaseRSSPoll)

	if hardErr := <-hardErrCh; !errors.Is(hardErr, ErrWorkerMemoryLimit) {
		t.Fatalf("expected ErrWorkerMemoryLimit on mid-flight RSS overrun, got %v", hardErr)
	}
	simulateHardRSS.Store(false)

	simulateHighRSS.Store(true)
	f1, err := globalWorkerPool.tryElaborate(context.Background(), rt.LeanPath, "", "ws-local", "Recycle1.lean", "theorem rec1 : True := by trivial\n", WorkspaceResolution{MainModule: "Recycle1"})
	if err != nil || len(f1.Trees) != 1 {
		t.Fatalf("expected Recycle1 to succeed before soft recycle, got f=%+v err=%v", f1, err)
	}
	// After soft RSS recycle, WorkerActive drops to false until next request transparently restarts the slot
	if cur := DetectLocalLeanToolchain(); cur.WorkerActive {
		t.Fatalf("expected worker subprocess to be recycled after exceeding soft RSS threshold")
	}
	simulateHighRSS.Store(false)
	f2, err := globalWorkerPool.tryElaborate(context.Background(), rt.LeanPath, "", "ws-local", "Recycle2.lean", "theorem rec2 : True := by trivial\n", WorkspaceResolution{MainModule: "Recycle2"})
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

	// 2. Bounded `forestCache` (24-entry hot mutation window) retains entries within capacity and evicts oldest past capacity
	cache := newForestCache(defaultForestCacheMaxEntries, defaultForestCacheMaxBytes)
	for i := 0; i < 16; i++ {
		cache.Put(fmt.Sprintf("k-%d", i), stubWorkerForest())
	}
	if cache.Get("k-0") == nil {
		t.Fatalf("expected k-0 to remain warm in %d-entry forestCache after 16 inserts", defaultForestCacheMaxEntries)
	}
	for i := 16; i < 30; i++ {
		cache.Put(fmt.Sprintf("k-%d", i), stubWorkerForest())
	}
	if cache.Get("k-1") != nil || cache.Get("k-29") == nil {
		t.Fatalf("expected oldest unpromoted entry k-1 evicted and k-29 retained in %d-entry forestCache", defaultForestCacheMaxEntries)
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
	if got := RecommendedRemoteHTTPTimeout(); got != 65*time.Second {
		t.Fatalf("expected default RecommendedRemoteHTTPTimeout=65s, got %s", got)
	}

	// 2. Scaling when LEAN_WORKER_TIMEOUT > 60s
	SetWorkerRequestTimeout(90 * time.Second)
	if got := RecommendedRemoteHTTPTimeout(); got != 100*time.Second {
		t.Fatalf("expected RecommendedRemoteHTTPTimeout=100s (90s+10s), got %s", got)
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
	stub := prover.NewStubAdapter(prover.RocqSpec)
	forest, err := stub.Elaborate(context.Background(), DispatchContext{}, prover.ElaborateInput{
		Filename: "Example.v",
		Source:   "Theorem t : True. Proof. exact I. Qed.\n",
	})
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
	if _, mErr := stub.Mutate(context.Background(), DispatchContext{}, prover.MutateInput{}); mErr == nil || strings.Contains(mErr.Error(), "not configured") {
		t.Fatalf("expected roadmap mutation error without 'not configured', got %v", mErr)
	}
}

func TestNamespaceCollisionDisambiguationBinderParsingAndDAGClosure(t *testing.T) {
	// 1. Disambiguating same-named theorems across namespaces (`bar` vs `Ns.bar`)
	f := &ProofForest{
		EngineMode: "lean4-proof-only",
		Trees: []DerivationTree{
			{
				ID:            "tree_bar_root",
				Name:          "bar",
				QualifiedName: "bar",
				DeclKind:      "theorem",
				Statement:     "True",
				Verdict:       "error",
				RootID:        "tree_bar_root_r",
				Nodes: []*DerivationNode{{
					ID:     "tree_bar_root_r",
					TreeID: "tree_bar_root",
					Goal:   "True",
					Status: "error",
				}},
			},
			{
				ID:            "tree_Ns_bar",
				Name:          "bar",
				QualifiedName: "Ns.bar",
				DeclKind:      "theorem",
				Statement:     "True",
				Verdict:       "incomplete",
				RootID:        "tree_Ns_bar_r",
				Nodes: []*DerivationNode{{
					ID:        "tree_Ns_bar_r",
					TreeID:    "tree_Ns_bar",
					Goal:      "True",
					RawTactic: "exact Other.helper",
					Status:    "closed",
				}},
			},
			{
				ID:            "tree_Other_helper",
				Name:          "helper",
				QualifiedName: "Other.helper",
				DeclKind:      "theorem",
				Statement:     "True",
				Verdict:       "verified",
				RootID:        "tree_Other_helper_r",
				Nodes: []*DerivationNode{{
					ID:     "tree_Other_helper_r",
					TreeID: "tree_Other_helper",
					Goal:   "True",
					Status: "closed",
				}},
			},
		},
	}
	if treeHasError(f, &f.Trees[1]) {
		t.Fatalf("expected Ns.bar not to inherit root bar's error verdict")
	}
	if gotFocus := pickNextFocusNode(f, &f.Trees[1], "nonexistent"); gotFocus != "tree_Ns_bar_r" {
		t.Fatalf("expected focus fallback to stay inside Ns.bar, got %q", gotFocus)
	}
	enrichForestForEditing(f)
	if len(f.LemmaLinks) != 1 || f.LemmaLinks[0].FromTreeID != "tree_Other_helper" || f.LemmaLinks[0].ToTreeID != "tree_Ns_bar" {
		t.Fatalf("expected qualified reference Other.helper to produce LemmaLink, got %+v", f.LemmaLinks)
	}
	if gotRef := formatScopedTheoremRef("Ns", &f.Trees[2]); gotRef != "Other.helper" {
		t.Fatalf("expected cross-namespace theorem reference to be qualified as Other.helper, got %q", gotRef)
	}

	// 2. Instance binder `[DecidableEq α]` without `:` does not emit `"DecidableEq"` as variable name
	vars := extractBinderVarNames("{α : Type} [DecidableEq α] [inst : Ord α] (x y : α)")
	wantVars := "α,inst,x,y"
	if got := strings.Join(vars, ","); got != wantVars {
		t.Fatalf("extractBinderVarNames got %q, want %q", got, wantVars)
	}

	// 3. `activeNamespaceAtEOF` ignores string literals containing `"/-"` or `"end"` and anonymous `section` vs named `end`
	nsSrc := "namespace Outer\ndef s := \"/- end Outer\"\nsection\ndef x := 1\nend\n"
	if gotNs := activeNamespaceAtEOF(nsSrc); gotNs != "Outer" {
		t.Fatalf("expected activeNamespaceAtEOF=%q, got %q", "Outer", gotNs)
	}

	// 4. `runeIndentAtByte` counts Unicode runes rather than UTF-16 code units on non-BMP math lines
	nonBMPLine := "  | mk 𝕜₁ 𝕜₂ => sorry\n"
	sorryIdx := strings.Index(nonBMPLine, "sorry")
	if gotIndent := runeIndentAtByte(nonBMPLine, sorryIdx); gotIndent != 16 {
		t.Fatalf("expected 16-rune indent before sorry on non-BMP line, got %d", gotIndent)
	}

	// 5. `ResolveWorkspaceImports` records exact per-dependency transitive DAG closures
	res := ResolveWorkspaceImports("Main.lean", "import A\nimport B\n", map[string]string{
		"Base.lean": "import Std\ndef b := 1\n",
		"A.lean":    "import Base\ndef a := b\n",
		"B.lean":    "def indep := 2\n",
	})
	if len(res.Deps) != 3 {
		t.Fatalf("expected 3 topological deps, got %+v", res.Deps)
	}
	for _, d := range res.Deps {
		switch d.Module {
		case "A":
			if len(d.DepModules) != 1 || d.DepModules[0] != "Base" || len(d.StdlibImports) != 1 || d.StdlibImports[0].Module != "Std" {
				t.Fatalf("unexpected A closure: %+v", d)
			}
		case "B":
			if len(d.DepModules) != 0 || len(d.StdlibImports) != 0 {
				t.Fatalf("expected independent sibling B to have empty closure, got %+v", d)
			}
		}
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
	requireLocalLean(t)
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

func TestMathlibStyleLemmaMacroImportsAndHoisting(t *testing.T) {
	t.Cleanup(func() {
		_ = SetLeanMode(LeanModeProofOnly)
	})
	if err := SetLeanMode(LeanModeFull); err != nil {
		t.Fatal(err)
	}

	// Emulate Mathlib/Batteries `lemma` command macro without requiring Mathlib installed on the Go test host.
	lemmaMacroSrc := `import Lean

open Lean in
syntax (name := lemma) (priority := default + 1) declModifiers
  group("lemma " declId ppIndent(declSig) declVal) : command

open Lean in
@[macro «lemma»] def expandLemma : Macro := fun stx => do
  let stx := stx.modifyArg 1 fun stx =>
    let stx := stx.modifyArg 0 (mkAtomFrom · "theorem" (canonical := true))
    stx.setKind ` + "``" + `Parser.Command.theorem
  pure <| stx.setKind ` + "``" + `Parser.Command.declaration
`
	helperSrc := `import Macro.LemmaSyntax

lemma imported_helper (P : Prop) (hp : P) : P := by
  exact hp
`
	mainSrc := `import Std
import Macro.Helpers

theorem needs_hoisted_lemma (Q : Prop) (hq : Q) : Q := by
  sorry

lemma hoisted_later_lemma (Q : Prop) : Q → Q := by
  rintro hq
  exact imported_helper Q hq
`
	wsFiles := map[string]string{
		"Macro/LemmaSyntax.lean": lemmaMacroSrc,
		"Macro/Helpers.lean":     helperSrc,
		"Macro/Main.lean":        mainSrc,
	}

	f0 := mustElaborateLean(t, "Macro/Main.lean", mainSrc, wsFiles)
	foundImported := false
	for _, impThm := range f0.ImportedTheorems {
		if impThm.Name == "imported_helper" && impThm.Verdict == "verified" {
			foundImported = true
			break
		}
	}
	if !foundImported {
		t.Fatalf("expected `lemma imported_helper` from sibling module in ImportedTheorems, got %+v (diags=%+v)",
			f0.ImportedTheorems, f0.Diagnostics)
	}

	// Verify `connect_lemma` hoists `lemma hoisted_later_lemma` above `theorem needs_hoisted_lemma`
	mutRes, err := mutateLean(MutateRequest{
		Filename:   "Macro/Main.lean",
		Source:     f0.Source,
		SourceHash: f0.SourceHash,
		Operation:  "connect_lemma",
		DeclName:   "hoisted_later_lemma",
		NodeID:     "tree_needs_hoisted_lemma_r",
	}, wsFiles)
	if err != nil {
		t.Fatalf("connect_lemma hoisting `lemma` declaration failed: %v", err)
	}
	for _, d := range mutRes.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected error after hoisting `lemma`: %+v\nsource:\n%s", d, mutRes.Forest.Source)
		}
	}
	if mutRes.Forest.Stats.OpenGoals != 1 {
		t.Fatalf("expected 1 open premise subgoal after connecting hoisted `lemma`, got %d\nsource:\n%s",
			mutRes.Forest.Stats.OpenGoals, mutRes.Forest.Source)
	}
	if !strings.HasPrefix(strings.TrimSpace(strings.Split(mutRes.Forest.Source, "theorem needs_hoisted_lemma")[0]), "import Std\nimport Macro.Helpers\n\nlemma hoisted_later_lemma") {
		t.Fatalf("expected `lemma hoisted_later_lemma` hoisted before `theorem needs_hoisted_lemma`, got:\n%s", mutRes.Forest.Source)
	}

	// Verify `rintro` inside hoisted `lemma` classified as `→I` (`intro`) and closing the premise yields `verified`
	if mutRes.Forest.Trees[0].Name != "hoisted_later_lemma" || len(mutRes.Forest.Trees[0].Nodes) == 0 || mutRes.Forest.Trees[0].Nodes[len(mutRes.Forest.Trees[0].Nodes)-1].RuleName != "→I" {
		t.Fatalf("expected hoisted `lemma` root ruleName='→I' for `rintro`, got %+v", mutRes.Forest.Trees[0])
	}
	closedRes, err := mutateLean(MutateRequest{
		Filename:   "Macro/Main.lean",
		Source:     mutRes.Forest.Source,
		SourceHash: mutRes.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     mutRes.SelectedNodeID,
		ActionID:   "custom_tactic",
		Tactic:     "exact hq",
	}, wsFiles)
	if err != nil {
		t.Fatalf("close premise after connecting hoisted `lemma` failed: %v", err)
	}
	if closedRes.Forest.Stats.OpenGoals != 0 || closedRes.Forest.Trees[1].Verdict != "verified" {
		t.Fatalf("expected verified consumer theorem with 0 open goals, got trees=%+v", closedRes.Forest.Trees)
	}
}

type staticErrorDispatcher struct {
	err error
}

func (d staticErrorDispatcher) Dispatch(_ context.Context, _ DispatchContext, _, _ string, _ WorkspaceResolution) (*ProofForest, error) {
	return nil, d.err
}

func TestHasLeanModuleHeaderAndMemoryLimitHints(t *testing.T) {
	headerCases := []struct {
		name   string
		source string
		want   bool
	}{
		{"plain_module", "module\nimport Mathlib\n", true},
		{"comments_before_module", "-- header note\n/- nested /- block -/ -/\nmodule\nimport Mathlib\n", true},
		{"legacy_import", "import Mathlib\n", false},
		{"module_only_in_ident_or_body", "import Std\ntheorem module_helper : True := trivial\n", false},
		{"empty", "\n  -- comment only\n", false},
	}
	for _, tc := range headerCases {
		if got := HasLeanModuleHeader(tc.source); got != tc.want {
			t.Fatalf("HasLeanModuleHeader(%s) = %v, want %v", tc.name, got, tc.want)
		}
	}

	baseErr := fmt.Errorf("%w (2610 MiB > 2560 MiB); worker restarted", ErrWorkerMemoryLimit)
	disp := staticErrorDispatcher{err: baseErr}

	// 1. Legacy `import Mathlib` without `module`: strict path (used by `Adapter.Elaborate` / `Mutate`)
	_, err := elaborateLeanSourceStrict(context.Background(), DispatchContext{}, disp, "Main.lean", "import Mathlib\nexample : True := trivial\n", nil)
	if !errors.Is(err, ErrWorkerMemoryLimit) {
		t.Fatalf("expected ErrWorkerMemoryLimit, got %v", err)
	}
	for _, frag := range []string{"Hint:", "add 'module' at line 1", "skip private module data", "import Mathlib.Tactic", "LEAN_SUBPROCESS_MAX_RSS_MB"} {
		if !strings.Contains(err.Error(), frag) {
			t.Fatalf("expected %q in memory-limit error, got %q", frag, err.Error())
		}
	}

	// Idempotent when wrapped a second time (e.g. across remote worker -> client dispatcher)
	onceMsg := err.Error()
	res := ResolveWorkspaceImports("Main.lean", "import Mathlib\n", nil)
	if got := enrichMemoryLimitError(err, "import Mathlib\n", res).Error(); got != onceMsg {
		t.Fatalf("expected idempotent hint enrichment, got %q vs %q", got, onceMsg)
	}

	// 2. Submodule `import Mathlib.Algebra.Ring.Basic` without `module`
	_, subErr := elaborateLeanSourceStrict(context.Background(), DispatchContext{}, disp, "Main.lean", "import Mathlib.Algebra.Ring.Basic\n", nil)
	if !errors.Is(subErr, ErrWorkerMemoryLimit) || !strings.Contains(subErr.Error(), "add 'module' at line 1") {
		t.Fatalf("expected module hint for Mathlib submodule without module, got %v", subErr)
	}

	// 3. `module` already present: do not suggest adding `module` again
	_, modErr := elaborateLeanSourceStrict(context.Background(), DispatchContext{}, disp, "Main.lean", "module\nimport Mathlib\n", nil)
	if !errors.Is(modErr, ErrWorkerMemoryLimit) || strings.Contains(modErr.Error(), "add 'module'") || !strings.Contains(modErr.Error(), "LEAN_SUBPROCESS_MAX_RSS_MB") {
		t.Fatalf("expected generic memory hint when module is already present, got %v", modErr)
	}
}

func TestMultiFileModuleHeaderElaborationInFullMode(t *testing.T) {
	rt := DetectLocalLeanToolchain()
	if !rt.LeanDetected {
		t.Skip("Lean 4 toolchain not installed locally")
	}

	prevMode := GetLeanMode()
	t.Cleanup(func() {
		_ = SetLeanMode(prevMode)
	})
	if err := SetLeanMode(LeanModeProofOnly); err != nil {
		t.Fatalf("SetLeanMode(proof-only): %v", err)
	}
	if err := SetLeanMode(LeanModeFull); err != nil {
		t.Fatalf("SetLeanMode(full): %v", err)
	}

	wsFiles := map[string]string{
		"Mod/LegacyHelper.lean": "import Std\ntheorem legacy_helper (p : Prop) (hp : p) : p := by exact hp\n",
		"Mod/ModuleHelper.lean": "module\npublic import Std\npublic theorem mod_helper (p : Prop) (hp : p) : p := by exact hp\n",
		"Mod/Main.lean":         "module\nimport Std\nimport Mod.LegacyHelper\nimport Mod.ModuleHelper\n\ntheorem combined (p : Prop) (hp : p) : p := by\n  exact mod_helper p (legacy_helper p hp)\n",
	}

	f, err := ElaborateLeanSource(context.Background(), DispatchContext{}, nil, "Mod/Main.lean", wsFiles["Mod/Main.lean"], wsFiles)
	if err != nil {
		t.Fatalf("multi-file module elaboration failed: %v", err)
	}
	for _, d := range f.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected diagnostic in multi-file module elaboration: %+v", d)
		}
	}
	if len(f.Trees) != 1 || f.Trees[0].Verdict != "verified" {
		t.Fatalf("expected verified `combined` theorem in multi-file module workspace, got %+v", f.Trees)
	}
	if len(f.ImportedTheorems) != 2 {
		t.Fatalf("expected 2 imported theorems (legacy_helper & mod_helper), got %+v", f.ImportedTheorems)
	}
}

func inspectActiveSlotState(idx int) (pid int, lastActor string, tmpDir string, alive bool) {
	slots := globalWorkerPool.snapshotSlots()
	if idx < 0 || idx >= len(slots) {
		return 0, "", "", false
	}
	sl := slots[idx]
	sl.mu.Lock()
	defer sl.mu.Unlock()
	alive = sl.alive.Load()
	lastActor = sl.getLastActor()
	tmpDir = sl.slotTmpDir
	if sl.cmd != nil && sl.cmd.Process != nil {
		pid = sl.cmd.Process.Pid
	}
	return pid, lastActor, tmpDir, alive
}

func TestUnrestrictedActorSubprocessAndTmpDirIsolation(t *testing.T) {
	rt := DetectLocalLeanToolchain()
	if !rt.LeanDetected {
		t.Skip("Lean 4 toolchain not installed locally")
	}

	prevMode := GetLeanMode()
	prevProcs := GetWorkerProcs()
	t.Cleanup(func() {
		SetIsolateActors(nil)
		_ = SetLeanMode(prevMode)
		SetWorkerProcs(prevProcs)
	})

	SetIsolateActors(nil)
	if err := SetLeanMode(LeanModeProofOnly); err != nil {
		t.Fatal(err)
	}
	if ShouldIsolateActors() {
		t.Fatalf("expected ShouldIsolateActors() == false by default in proof-only mode")
	}
	if err := SetLeanMode(LeanModeFull); err != nil {
		t.Fatal(err)
	}
	if !ShouldIsolateActors() {
		t.Fatalf("expected ShouldIsolateActors() == true by default in full mode")
	}

	// 1. Single-slot full worker: pre-warmed virgin slot (`servedReqs == 0`) is claimed directly by the
	//    first actor without a redundant cold restart; same actor stays warm; different actor or empty
	//    ActorKey recycles subprocess and purges slot-scoped TMPDIR & working directory.
	SetWorkerProcs(1)
	if err := WarmupLocalWorkerSync(); err != nil {
		t.Fatalf("WarmupLocalWorkerSync in full mode: %v", err)
	}
	warmBootPID, warmBootAct, _, warmBootAlive := inspectActiveSlotState(0)
	if !warmBootAlive || warmBootPID <= 0 || warmBootAct != "" {
		t.Fatalf("expected virgin pre-warmed full slot, got pid=%d act=%q alive=%v", warmBootPID, warmBootAct, warmBootAlive)
	}
	adapter := NewLocalAdapter()

	writeProbeSrc := `def writeActorProbe : IO String := do
  IO.FS.writeFile "cwd_secret.txt" "alice-cwd-secret"
  let td := (← IO.getEnv "TMPDIR").getD "."
  IO.FS.writeFile (td ++ "/tmp_secret.txt") "alice-tmp-secret"
  return "wrote:" ++ td

#eval writeActorProbe

theorem probe_goal (P : Prop) : P → P := by
  sorry
`
	readProbeSrc := `def readActorProbe : IO String := do
  let cwdExists ← System.FilePath.pathExists "cwd_secret.txt"
  let td := (← IO.getEnv "TMPDIR").getD "."
  let tmpExists ← System.FilePath.pathExists (td ++ "/tmp_secret.txt")
  return s!"cwd={cwdExists},tmp={tmpExists}"

#eval readActorProbe

theorem probe_read_ok : True := by
  trivial
`

	fAlice1, err := adapter.Elaborate(
		context.Background(),
		prover.DispatchContext{ActorKey: "user:alice", WorkspaceID: "ws-alice"},
		prover.ElaborateInput{AffinityKey: "ws-alice", Filename: "Probe.lean", Source: writeProbeSrc},
	)
	if err != nil {
		t.Fatalf("alice initial full elaborate failed: %v", err)
	}
	alicePID1, lastAct1, aliceTmpDir, alive1 := inspectActiveSlotState(0)
	if !alive1 || alicePID1 != warmBootPID || lastAct1 != "user:alice" || aliceTmpDir == "" {
		t.Fatalf("expected first actor user:alice to claim virgin pre-warmed PID %d without cold restart, got pid=%d actor=%q tmp=%q alive=%v",
			warmBootPID, alicePID1, lastAct1, aliceTmpDir, alive1)
	}

	// Consecutive request by the same ActorKey reuses the warm subprocess (identical PID & slot temp dir)
	fAlice2, err := adapter.Elaborate(
		context.Background(),
		prover.DispatchContext{ActorKey: "user:alice", WorkspaceID: "ws-alice"},
		prover.ElaborateInput{AffinityKey: "ws-alice", Filename: "ReadProbe.lean", Source: readProbeSrc},
	)
	if err != nil {
		t.Fatalf("alice second full elaborate failed: %v", err)
	}
	alicePID2, _, _, _ := inspectActiveSlotState(0)
	if alicePID2 != alicePID1 {
		t.Fatalf("expected consecutive user:alice request to reuse warm PID %d, got %d", alicePID1, alicePID2)
	}
	sawWarmFiles := false
	for _, d := range fAlice2.Diagnostics {
		if strings.Contains(d.Message, "cwd=true,tmp=true") {
			sawWarmFiles = true
		}
	}
	if !sawWarmFiles {
		t.Fatalf("expected same-actor warm slot to retain its own working/temp files, got diags=%+v", fAlice2.Diagnostics)
	}

	// Interactive mutation by the same ActorKey still hits the actor-scoped pre-mutation cache (1 kernel pass)
	beforeMutElabs := workerElaborationCount()
	mutRes, err := adapter.Mutate(
		context.Background(),
		prover.DispatchContext{ActorKey: "user:alice", WorkspaceID: "ws-alice"},
		prover.MutateInput{
			AffinityKey: "ws-alice",
			Request: prover.MutateRequest{
				Filename:   "Probe.lean",
				Source:     fAlice1.Source,
				SourceHash: fAlice1.SourceHash,
				Operation:  "apply_tactic",
				NodeID:     "tree_probe_goal_r",
				ActionID:   "intro",
				Tactic:     "intro hp",
			},
		},
	)
	if err != nil || mutRes == nil || mutRes.Forest == nil {
		t.Fatalf("alice full-mode mutate failed: %v", err)
	}
	if delta := workerElaborationCount() - beforeMutElabs; delta != 1 {
		t.Fatalf("expected same-actor full-mode mutate to run in 1 kernel elaboration, got %d", delta)
	}

	// Different ActorKey (`user:bob`) MUST recycle the subprocess and purge Alice's temp files
	fBob, err := adapter.Elaborate(
		context.Background(),
		prover.DispatchContext{ActorKey: "user:bob", WorkspaceID: "ws-bob"},
		prover.ElaborateInput{AffinityKey: "ws-bob", Filename: "ReadProbe.lean", Source: readProbeSrc},
	)
	if err != nil {
		t.Fatalf("bob full elaborate failed: %v", err)
	}
	bobPID, lastActBob, _, aliveBob := inspectActiveSlotState(0)
	if !aliveBob || bobPID <= 0 || bobPID == alicePID1 || lastActBob != "user:bob" {
		t.Fatalf("expected cross-actor request to spawn fresh subprocess for user:bob (oldPID=%d newPID=%d actor=%q alive=%v)",
			alicePID1, bobPID, lastActBob, aliveBob)
	}
	sawCleanFiles := false
	for _, d := range fBob.Diagnostics {
		if strings.Contains(d.Message, "cwd=false,tmp=false") {
			sawCleanFiles = true
		}
	}
	if !sawCleanFiles {
		t.Fatalf("expected user:bob isolated from user:alice temp files (cwd=false,tmp=false), got diags=%+v", fBob.Diagnostics)
	}

	// Empty ActorKey (`""`) recycles before executing AND immediately shuts down + purges slot temp dir afterward
	_, err = adapter.Elaborate(
		context.Background(),
		prover.DispatchContext{ActorKey: "", WorkspaceID: "ws-anon"},
		prover.ElaborateInput{AffinityKey: "ws-anon", Filename: "Anon.lean", Source: readProbeSrc},
	)
	if err != nil {
		t.Fatalf("unattributed full elaborate failed: %v", err)
	}
	anonPID, anonActor, anonTmp, anonAlive := inspectActiveSlotState(0)
	if anonAlive || anonPID != 0 || anonActor != "" || anonTmp != "" {
		t.Fatalf("expected unattributed full request to leave slot shut down and unbound, got pid=%d actor=%q tmp=%q alive=%v",
			anonPID, anonActor, anonTmp, anonAlive)
	}
	if _, statErr := os.Stat(aliceTmpDir); !os.IsNotExist(statErr) {
		t.Fatalf("expected slot temp dir %q removed after shutdown, statErr=%v", aliceTmpDir, statErr)
	}

	// 2. Multi-slot (`procs=2`) actor affinity: interleaved requests from 2 actors stick to their own warm slots
	SetWorkerProcs(2)
	simpleSrc := "theorem quick_ok : True := by\n  trivial\n"
	if _, err := adapter.Elaborate(context.Background(), prover.DispatchContext{ActorKey: "user:alice", WorkspaceID: "ws-a"}, prover.ElaborateInput{Filename: "A.lean", Source: simpleSrc}); err != nil {
		t.Fatal(err)
	}
	if _, err := adapter.Elaborate(context.Background(), prover.DispatchContext{ActorKey: "user:bob", WorkspaceID: "ws-b"}, prover.ElaborateInput{Filename: "B.lean", Source: simpleSrc}); err != nil {
		t.Fatal(err)
	}
	pidSlot0Before, act0Before, _, _ := inspectActiveSlotState(0)
	pidSlot1Before, act1Before, _, _ := inspectActiveSlotState(1)
	if pidSlot0Before <= 0 || pidSlot1Before <= 0 || act0Before == act1Before {
		t.Fatalf("expected 2 distinct warm actor slots, got slot0=(%d,%q) slot1=(%d,%q)",
			pidSlot0Before, act0Before, pidSlot1Before, act1Before)
	}
	for round := 0; round < 2; round++ {
		for _, act := range []string{"user:alice", "user:bob"} {
			if _, err := adapter.Elaborate(context.Background(), prover.DispatchContext{ActorKey: act, WorkspaceID: "ws-" + act}, prover.ElaborateInput{Filename: "Loop.lean", Source: simpleSrc}); err != nil {
				t.Fatal(err)
			}
		}
	}
	pidSlot0After, _, _, _ := inspectActiveSlotState(0)
	pidSlot1After, _, _, _ := inspectActiveSlotState(1)
	if pidSlot0After != pidSlot0Before || pidSlot1After != pidSlot1Before {
		t.Fatalf("expected actor-aware slot selection to preserve both warm PIDs (%d,%d), got (%d,%d)",
			pidSlot0Before, pidSlot1Before, pidSlot0After, pidSlot1After)
	}

	// 3. `proof-only` mode continues sharing a single warm subprocess across different actors
	SetWorkerProcs(1)
	if err := SetLeanMode(LeanModeProofOnly); err != nil {
		t.Fatal(err)
	}
	if _, err := adapter.Elaborate(context.Background(), prover.DispatchContext{ActorKey: "user:alice", WorkspaceID: "ws-shared"}, prover.ElaborateInput{Filename: "Shared.lean", Source: simpleSrc}); err != nil {
		t.Fatal(err)
	}
	sharedPID1, _, _, sharedAlive1 := inspectActiveSlotState(0)
	if !sharedAlive1 || sharedPID1 <= 0 {
		t.Fatalf("expected warm proof-only slot after alice, got pid=%d alive=%v", sharedPID1, sharedAlive1)
	}
	for _, nextActor := range []string{"user:bob", ""} {
		if _, err := adapter.Elaborate(context.Background(), prover.DispatchContext{ActorKey: nextActor, WorkspaceID: "ws-shared"}, prover.ElaborateInput{Filename: "Shared2.lean", Source: simpleSrc}); err != nil {
			t.Fatal(err)
		}
		sharedPIDNext, _, _, sharedAliveNext := inspectActiveSlotState(0)
		if !sharedAliveNext || sharedPIDNext != sharedPID1 {
			t.Fatalf("expected proof-only slot to share warm PID %d across actor %q, got pid=%d alive=%v",
				sharedPID1, nextActor, sharedPIDNext, sharedAliveNext)
		}
	}
}

func TestInMemoryImportClearsLocalDeclRangesAcrossModules(t *testing.T) {
	st := DetectLocalLeanToolchain()
	if !st.LeanDetected || st.LeanPath == "" {
		t.Skip("local Lean 4 toolchain not available")
	}

	prevMode := GetLeanMode()
	prevProcs := GetWorkerProcs()
	t.Cleanup(func() {
		_ = SetLeanMode(prevMode)
		SetWorkerProcs(prevProcs)
		ShutdownWorkerPool()
	})
	ShutdownWorkerPool()
	SetWorkerProcs(1)
	if err := SetLeanMode(LeanModeFull); err != nil {
		t.Fatal(err)
	}

	adapter := NewDaemonAdapter()
	depSrc := "namespace MyNat\ndef MyNat.add (a b : Nat) : Nat := a + b\nend MyNat\n"
	mainSrc := strings.Join([]string{
		"import Lean",
		"import MyNat.Definition",
		"def localHelper : Nat := MyNat.MyNat.add 1 2",
		"#eval show Lean.Elab.Command.CommandElabM Unit from do",
		"  let drs := Lean.declRangeExt.getState (← Lean.getEnv) .local",
		"  IO.println s!\"hasImported={drs.contains `MyNat.MyNat.add},hasLocal={drs.contains `localHelper}\"",
		"",
	}, "\n")

	forest, err := adapter.Elaborate(
		context.Background(),
		prover.DispatchContext{ActorKey: "user:alice", WorkspaceID: "ws-declrange"},
		prover.ElaborateInput{
			Filename: "AdditionWorld.lean",
			Source:   mainSrc,
			Files: map[string]string{
				"MyNat/Definition.lean": depSrc,
			},
		},
	)
	if err != nil {
		t.Fatalf("Elaborate failed: %v", err)
	}

	foundProbe := false
	for _, d := range forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected error diagnostic: %+v", d)
		}
		if strings.Contains(d.Message, "hasImported=false,hasLocal=true") {
			foundProbe = true
		}
	}
	if !foundProbe {
		t.Fatalf("expected file-local declRangeExt to exclude imported declarations and retain local declarations, got diagnostics=%+v", forest.Diagnostics)
	}
}

func TestMultiBranchLargeHeaderDAGIsolationDoesNotEOF(t *testing.T) {
	st := DetectLocalLeanToolchain()
	if !st.LeanDetected || st.LeanPath == "" {
		t.Skip("local Lean 4 toolchain not available")
	}

	prevMode := GetLeanMode()
	prevProcs := GetWorkerProcs()
	t.Cleanup(func() {
		_ = SetLeanMode(prevMode)
		SetWorkerProcs(prevProcs)
		ShutdownWorkerPool()
	})
	ShutdownWorkerPool()
	SetWorkerProcs(1)
	if err := SetLeanMode(LeanModeFull); err != nil {
		t.Fatal(err)
	}

	adapter := NewDaemonAdapter()

	// `BranchHeavy` imports `Lean` (>= 800 transitive `.olean` modules), while `BranchLight`
	// sits after `BranchHeavy` in topological order (`hasUnimportedSibling == true`) with a
	// distinct narrower external import set (`import Std`). Previously Step 2a triggered a
	// mid-request `IO.Process.exit 0` (`prover worker unavailable: EOF`).
	files := map[string]string{
		"BranchHeavy.lean": "import Lean\ndef heavyVal : Nat := 42\n",
		"BranchLight.lean": "import Std\ndef lightVal : Nat := 7\n",
	}
	mainSrc := "import BranchHeavy\nimport BranchLight\ntheorem combined_ok : heavyVal + lightVal = 49 := by\n  rfl\n"

	forest, err := adapter.Elaborate(
		context.Background(),
		prover.DispatchContext{ActorKey: "user:alice", WorkspaceID: "ws-multibranch"},
		prover.ElaborateInput{
			Filename: "Main.lean",
			Source:   mainSrc,
			Files:    files,
		},
	)
	if err != nil {
		t.Fatalf("expected multi-branch >=800-module elaboration to succeed without EOF, got error: %v", err)
	}
	if len(forest.Trees) != 1 || forest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected verified tree 'combined_ok', got trees=%+v diags=%+v", forest.Trees, forest.Diagnostics)
	}

	// Verify intra-workspace sibling isolation is still strictly enforced when `BranchLight`
	// attempts to reference `heavyVal` from unimported sibling `BranchHeavy`.
	badFiles := map[string]string{
		"BranchHeavy.lean": "import Lean\ndef heavyVal : Nat := 42\n",
		"BranchLight.lean": "import Std\ndef leakedVal : Nat := heavyVal\n",
	}
	leakForest, err := adapter.Elaborate(
		context.Background(),
		prover.DispatchContext{ActorKey: "user:alice", WorkspaceID: "ws-multibranch"},
		prover.ElaborateInput{
			Filename: "Main.lean",
			Source:   "import BranchHeavy\nimport BranchLight\ntheorem check_leak : True := trivial\n",
			Files:    badFiles,
		},
	)
	if err != nil {
		t.Fatalf("expected sibling leak check to return diagnostic forest without worker crash, got error: %v", err)
	}
	sawLeakErr := false
	for _, d := range leakForest.Diagnostics {
		if d.Severity == "error" && strings.Contains(d.Message, "BranchLight.lean") {
			sawLeakErr = true
		}
	}
	if !sawLeakErr {
		t.Fatalf("expected unimported sibling reference in BranchLight.lean to be rejected, got diags=%+v", leakForest.Diagnostics)
	}

	// Verify transitive missing external `.olean` imports attribute the exact originating
	// dependency file & line (`In imported Dep/Level2.lean:3: ...`) and map to the active
	// file's corresponding `import` line (`L2`) instead of collapsing to `L1`.
	missingForest, err := adapter.Elaborate(
		context.Background(),
		prover.DispatchContext{ActorKey: "user:alice", WorkspaceID: "ws-multibranch"},
		prover.ElaborateInput{
			Filename: "Main.lean",
			Source:   "import Dep.Level1\nimport Dep.Level2\ntheorem t : True := trivial\n",
			Files: map[string]string{
				"Dep/Level1.lean": "import Std\ndef base : Nat := 1\n",
				"Dep/Level2.lean": "import Dep.Level1\n-- legacy tactic import\nimport NonExistentLegacyLib.Tactic.LeftRight\ndef lvl2 : Nat := base\n",
			},
		},
	)
	if err != nil {
		t.Fatalf("expected missing transitive external import to return diagnostic forest, got error: %v", err)
	}
	if len(missingForest.Diagnostics) == 0 ||
		missingForest.Diagnostics[0].Line != 2 ||
		!strings.HasPrefix(missingForest.Diagnostics[0].Message, "In imported Dep/Level2.lean:3: ") {
		t.Fatalf("expected L2 diagnostic prefixed with 'In imported Dep/Level2.lean:3: ', got %+v", missingForest.Diagnostics)
	}

	missingSubForest, err := adapter.Elaborate(
		context.Background(),
		prover.DispatchContext{ActorKey: "user:alice", WorkspaceID: "ws-multibranch"},
		prover.ElaborateInput{
			Filename: "Main.lean",
			Source:   "import Dep.Level1\nimport Dep.Level2\ntheorem t : True := trivial\n",
			Files: map[string]string{
				"Dep/Level1.lean": "import Std\ndef base : Nat := 1\n",
				"Dep/Level2.lean": "import Dep.Level1\n\n\nimport Std.Tactic.NonExistentLegacyLeftRight\ndef lvl2 : Nat := base\n",
			},
		},
	)
	if err != nil {
		t.Fatalf("expected missing submodule .olean import to return diagnostic forest, got error: %v", err)
	}
	if len(missingSubForest.Diagnostics) == 0 ||
		missingSubForest.Diagnostics[0].Line != 2 ||
		!strings.HasPrefix(missingSubForest.Diagnostics[0].Message, "In imported Dep/Level2.lean:4: ") {
		t.Fatalf("expected L2 diagnostic prefixed with 'In imported Dep/Level2.lean:4: ', got %+v", missingSubForest.Diagnostics)
	}
}

func TestSubprocessLimitsDefaultByModeAndExtractorKind(t *testing.T) {
	prevMode := GetLeanMode()
	prevExt := getExtractorBinaryPath()
	restoreLim := setSubprocessLimitsForTest(0, 0, 0, nil)
	t.Cleanup(func() {
		restoreLim()
		SetExtractorBinaryPath(prevExt)
		_ = SetLeanMode(prevMode)
	})

	SetExtractorBinaryPath("")
	if err := SetLeanMode(LeanModeProofOnly); err != nil {
		t.Fatal(err)
	}
	if lim := getSubprocessLimits(); lim.maxRSSBytes != defaultSubprocessMaxRSSBytes || lim.recycleRSSBytes != defaultSubprocessRecycleRSSByte {
		t.Fatalf("expected proof-only defaults (%d / %d), got %+v", defaultSubprocessMaxRSSBytes, defaultSubprocessRecycleRSSByte, lim)
	}

	if err := SetLeanMode(LeanModeFull); err != nil {
		t.Fatal(err)
	}
	if lim := getSubprocessLimits(); lim.maxRSSBytes != fullModeInterpretedSubprocessMaxRSS || lim.recycleRSSBytes != fullModeInterpretedSubprocessRecycle {
		t.Fatalf("expected full interpreted `lean --run` defaults (%d / %d), got %+v", fullModeInterpretedSubprocessMaxRSS, fullModeInterpretedSubprocessRecycle, lim)
	}

	SetExtractorBinaryPath("/opt/lean/bin/proof-forest-extractor")
	if lim := getSubprocessLimits(); lim.maxRSSBytes != defaultSubprocessMaxRSSBytes || lim.recycleRSSBytes != defaultSubprocessRecycleRSSByte {
		t.Fatalf("expected precompiled full-mode extractor to retain %d / %d defaults, got %+v", defaultSubprocessMaxRSSBytes, defaultSubprocessRecycleRSSByte, lim)
	}

	SetSubprocessLimits(2048<<20, 1280<<20, 100)
	SetExtractorBinaryPath("")
	if lim := getSubprocessLimits(); lim.maxRSSBytes != 2048<<20 || lim.recycleRSSBytes != 1280<<20 || lim.maxRequests != 100 {
		t.Fatalf("expected explicit SetSubprocessLimits override to take precedence, got %+v", lim)
	}
}
