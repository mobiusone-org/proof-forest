package main

import (
	"archive/zip"
	"bytes"
	"encoding/json"
	"io"
	"io/fs"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"prfrst/internal/lean"
	"prfrst/internal/server"
)

func newTestServer(t *testing.T, wsDir string) *http.ServeMux {
	t.Helper()
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("failed to sub web fs: %v", err)
	}
	srv, err := server.NewWithWorkspaces(embeddedAssets, "", wsDir)
	if err != nil {
		t.Fatalf("NewWithWorkspaces failed: %v", err)
	}
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)
	return mux
}

func newLoopbackReq(method, target string, body io.Reader, contentType string) *http.Request {
	req := httptest.NewRequest(method, target, body)
	req.Host = "127.0.0.1:8420"
	if contentType != "" {
		req.Header.Set("Content-Type", contentType)
	}
	return req
}

func newJSONReq(t *testing.T, method, target string, payload any) *http.Request {
	t.Helper()
	b, err := json.Marshal(payload)
	if err != nil {
		t.Fatalf("marshal payload: %v", err)
	}
	return newLoopbackReq(method, target, bytes.NewReader(b), "application/json")
}

func TestStaticAssetsTemplatesAndKernelHonesty(t *testing.T) {
	mux := newTestServer(t, t.TempDir())

	// 1. Verify embedded index.html & JS modules (including api.js & history.js) are served
	for _, path := range []string{
		"/", "/styles.css", "/js/app.js", "/js/api.js", "/js/history.js",
		"/js/workspace.js", "/js/rtree.js", "/js/layout.js", "/js/renderer.js",
	} {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newLoopbackReq(http.MethodGet, path, nil, ""))
		if rec.Code != http.StatusOK || rec.Body.Len() == 0 {
			t.Fatalf("GET %s failed: status=%d len=%d", path, rec.Code, rec.Body.Len())
		}
	}

	// 2. Verify all 5 seeded workspaces elaborate cleanly through the real Lean 4 kernel
	for _, wsID := range []string{"01-logic", "02-nat", "03-topology", "04-modular", "05-stress"} {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newLoopbackReq(http.MethodGet, "/api/workspaces/"+wsID, nil, ""))
		if rec.Code != http.StatusOK {
			t.Fatalf("workspace %s status=%d body=%s", wsID, rec.Code, rec.Body.String())
		}
		var snap server.WorkspaceSnapshot
		if err := json.Unmarshal(rec.Body.Bytes(), &snap); err != nil {
			t.Fatalf("unmarshal workspace %s: %v", wsID, err)
		}
		if snap.Forest == nil || len(snap.Forest.Trees) < 3 {
			t.Fatalf("workspace %s expected >=3 trees, got %+v", wsID, snap.Forest)
		}
		if wsID == "05-stress" && snap.Forest.Stats.TotalNodes < 1200 {
			t.Fatalf("expected StressBenchmark.lean to elaborate >=1200 nodes, got %d", snap.Forest.Stats.TotalNodes)
		}
		if wsID == "01-logic" {
			if len(snap.Forest.MetaLinks) == 0 {
				t.Fatalf("expected metavariable coupling links in 01-logic")
			}
			if len(snap.Forest.LemmaLinks) == 0 {
				t.Fatalf("expected cross-lemma links in 01-logic")
			}
			if snap.Forest.Stats.OpenGoals == 0 {
				t.Fatalf("expected open sorry goal in 01-logic")
			}
		}
	}

	// 3. Verify round-trip embedded layout comment preserves pure .lean code
	origLean := "theorem demo (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  apply hpq\n  exact hp\n"
	layout := &lean.SidecarLayout{
		Version:     1,
		Orientation: "gentzen",
		TreeOffsets: map[string]lean.Vec2{"demo": {X: 320, Y: -140}},
	}
	embedded := lean.EmbedLayoutComment(origLean, layout)
	if !strings.Contains(embedded, "/-! @prfrst") {
		t.Fatalf("expected embedded @prfrst doc comment")
	}
	if stripped := lean.StripEmbeddedLayout(embedded); stripped != origLean {
		t.Fatalf("round-trip strip mismatch:\ngot:  %q\nwant: %q", stripped, origLean)
	}
	extracted := lean.ExtractEmbeddedLayout(embedded)
	if extracted == nil || extracted.TreeOffsets["demo"].X != 320 {
		t.Fatalf("failed to extract embedded layout: %+v", extracted)
	}

	// 4. Verify `0-1` (`import Std` works repeatedly + `import NoSuchModule` reports 1 clean header error)
	stdForest := lean.ElaborateLeanSource("StdCheck.lean", "import Std\n\ntheorem std_ok (n : Nat) : n = n := by\n  rfl\n")
	if len(stdForest.Trees) != 1 || stdForest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected `import Std` theorem to elaborate verified, got trees=%+v diags=%+v", stdForest.Trees, stdForest.Diagnostics)
	}
	badImp := lean.ElaborateLeanSource("BadImport.lean", "import NoSuchModulePrfrstXYZ\n\ntheorem t : True := by\n  trivial\n")
	if len(badImp.Diagnostics) != 1 || badImp.Diagnostics[0].Line != 1 || badImp.Diagnostics[0].Severity != "error" {
		t.Fatalf("expected single line-1 header error for unknown import, got %+v", badImp.Diagnostics)
	}

	// 5. Verify `1-1` (`exact ⟨by sorry, hq⟩` is marked `incomplete`, never `verified`!)
	hiddenSorry := lean.ElaborateLeanSource("HiddenSorry.lean", "theorem sneaky (P Q : Prop) (hq : Q) : P ∧ Q := by\n  exact ⟨by sorry, hq⟩\n")
	if len(hiddenSorry.Trees) != 1 || hiddenSorry.Trees[0].Verdict != "incomplete" {
		t.Fatalf("expected `exact ⟨by sorry, hq⟩` verdict to be 'incomplete', got %+v", hiddenSorry.Trees)
	}
}

func TestSecurityGuardAndErrorSurfacing(t *testing.T) {
	mux := newTestServer(t, t.TempDir())

	// 1. Reject text/plain POST (`0-6`)
	recPlain := httptest.NewRecorder()
	mux.ServeHTTP(recPlain, newLoopbackReq(http.MethodPost, "/api/elaborate", strings.NewReader("{}"), "text/plain"))
	if recPlain.Code != http.StatusUnsupportedMediaType {
		t.Fatalf("expected 415 for text/plain POST, got %d", recPlain.Code)
	}

	// 2. Reject cross-origin Origin header (`0-6`)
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

	// 3. Reject non-loopback Host header (`0-6`)
	badHostReq := newJSONReq(t, http.MethodGet, "/api/status", nil)
	badHostReq.Host = "evil-rebind.example:8420"
	recHost := httptest.NewRecorder()
	mux.ServeHTTP(recHost, badHostReq)
	if recHost.Code != http.StatusForbidden {
		t.Fatalf("expected 403 for disallowed Host header, got %d", recHost.Code)
	}

	// 4. Reject unwritable workspace directory on startup instead of silently falling back to /tmp (`0-4`)
	blockingFile := filepath.Join(t.TempDir(), "not-a-directory")
	if err := os.WriteFile(blockingFile, []byte("x"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := server.NewWithWorkspaces(embeddedAssets, "", filepath.Join(blockingFile, "sub")); err == nil {
		t.Fatalf("expected NewWithWorkspaces to return error when workspacesDir cannot be created")
	}
}

func TestSpanBasedPatcherAndStaleGuard(t *testing.T) {
	mux := newTestServer(t, t.TempDir())

	postMutate := func(payload lean.MutateRequest) lean.MutateResponse {
		t.Helper()
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newJSONReq(t, http.MethodPost, "/api/mutate", payload))
		if rec.Code != http.StatusOK {
			t.Fatalf("POST /api/mutate (%s) status=%d body=%s", payload.Operation, rec.Code, rec.Body.String())
		}
		var out lean.MutateResponse
		if err := json.Unmarshal(rec.Body.Bytes(), &out); err != nil {
			t.Fatalf("unmarshal mutate response: %v", err)
		}
		return out
	}

	// 1. Symptom 1 (`2-2`): `constructor` leaving 2 unsolved goals without `sorry` -> applying rule to 2nd goal hits 2nd goal!
	unsolvedSrc := "theorem pair_unsolved (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by\n  constructor\n"
	f0 := lean.ElaborateLeanSource("Pair.lean", unsolvedSrc)
	_, secondGoal := findTestNode(f0, "tree_pair_unsolved_r_1")
	if secondGoal == nil || !secondGoal.CanEdit || secondGoal.Hole == nil || secondGoal.Hole.GoalIndex != 1 {
		t.Fatalf("expected 2nd unsolved goal with GoalIndex=1, got %+v", secondGoal)
	}
	afterSecond := postMutate(lean.MutateRequest{
		Filename:   "Pair.lean",
		Source:     f0.Source,
		SourceHash: f0.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_pair_unsolved_r_1",
		ActionID:   "exact_hq",
		Tactic:     "exact hq",
	})
	for _, d := range afterSecond.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error applying exact hq to 2nd unsolved goal: %+v\nsource:\n%s", d, afterSecond.Forest.Source)
		}
	}
	if afterSecond.Forest.Stats.OpenGoals != 1 || afterSecond.Forest.Trees[0].Verdict != "incomplete" {
		t.Fatalf("expected 1 remaining open goal (`· sorry`) and incomplete verdict, got stats=%+v verdict=%s\nsource:\n%s",
			afterSecond.Forest.Stats, afterSecond.Forest.Trees[0].Verdict, afterSecond.Forest.Source)
	}

	// 2. Symptom 2 (`2-2`): `by intro h; exact h` -> resetting `exact h` keeps `intro h` intact!
	inlineSeq := "theorem id_inline (P : Prop) : P → P := by intro h; exact h\n"
	fInline := lean.ElaborateLeanSource("Inline.lean", inlineSeq)
	afterResetLeaf := postMutate(lean.MutateRequest{
		Filename:   "Inline.lean",
		Source:     fInline.Source,
		SourceHash: fInline.SourceHash,
		Operation:  "prune_node",
		NodeID:     "tree_id_inline_r_0",
	})
	if !strings.Contains(afterResetLeaf.Forest.Source, "intro h; sorry") {
		t.Fatalf("expected `intro h; sorry` after pruning only leaf step, got:\n%s", afterResetLeaf.Forest.Source)
	}

	// 3. Stale `sourceHash` (`2-3`) is rejected with HTTP 409 Conflict
	staleRec := httptest.NewRecorder()
	mux.ServeHTTP(staleRec, newJSONReq(t, http.MethodPost, "/api/mutate", lean.MutateRequest{
		Filename:   "Inline.lean",
		Source:     afterResetLeaf.Forest.Source + "-- edited\n",
		SourceHash: fInline.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_id_inline_r_0",
		Tactic:     "exact h",
	}))
	if staleRec.Code != http.StatusConflict {
		t.Fatalf("expected HTTP 409 Conflict for stale sourceHash, got %d (%s)", staleRec.Code, staleRec.Body.String())
	}

	// 4. Full interactive lifecycle on `01-logic` (`apply`, `exact`, `prune`, `extract_lemma`, `add_theorem`, `have_cut`)
	recLogic := httptest.NewRecorder()
	mux.ServeHTTP(recLogic, newLoopbackReq(http.MethodGet, "/api/workspaces/01-logic", nil, ""))
	var logicSnap server.WorkspaceSnapshot
	_ = json.Unmarshal(recLogic.Body.Bytes(), &logicSnap)
	logic := *logicSnap.Forest

	openNodeID := "tree_disjunctive_frontier_r_1"
	siblingNodeID := "tree_disjunctive_frontier_r_0"

	step1 := postMutate(lean.MutateRequest{
		Filename:   logic.Filename,
		Source:     logic.Source,
		SourceHash: logic.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     openNodeID,
		ActionID:   "apply_hQR",
		Tactic:     "apply hQR",
	})
	if step1.SelectedNodeID != "tree_disjunctive_frontier_r_1_0" {
		t.Fatalf("expected focus to advance to tree_disjunctive_frontier_r_1_0, got %q", step1.SelectedNodeID)
	}
	if _, sib := findTestNode(step1.Forest, siblingNodeID); sib == nil {
		t.Fatalf("expected sibling node %s to remain stable", siblingNodeID)
	}

	step2 := postMutate(lean.MutateRequest{
		Filename:   step1.Forest.Filename,
		Source:     step1.Forest.Source,
		SourceHash: step1.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     step1.SelectedNodeID,
		ActionID:   "exact_hq",
		Tactic:     "exact hq",
	})
	if step2.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals, got %d\nsource:\n%s", step2.Forest.Stats.OpenGoals, step2.Forest.Source)
	}

	step3 := postMutate(lean.MutateRequest{
		Filename:   step2.Forest.Filename,
		Source:     step2.Forest.Source,
		SourceHash: step2.Forest.SourceHash,
		Operation:  "prune_node",
		NodeID:     openNodeID,
	})
	if step3.Forest.Stats.OpenGoals != 1 {
		t.Fatalf("expected 1 open goal after prune, got %d\nsource:\n%s", step3.Forest.Stats.OpenGoals, step3.Forest.Source)
	}

	step4 := postMutate(lean.MutateRequest{
		Filename:   step3.Forest.Filename,
		Source:     step3.Forest.Source,
		SourceHash: step3.Forest.SourceHash,
		Operation:  "extract_lemma",
		NodeID:     openNodeID,
		DeclName:   "disj_right_branch_lem",
	})
	if step4.CreatedTreeID != "tree_disj_right_branch_lem" {
		t.Fatalf("expected extracted tree_disj_right_branch_lem, got %q", step4.CreatedTreeID)
	}

	step5 := postMutate(lean.MutateRequest{
		Filename:   step4.Forest.Filename,
		Source:     step4.Forest.Source,
		SourceHash: step4.Forest.SourceHash,
		Operation:  "add_theorem",
		DeclKind:   "theorem",
		DeclName:   "fresh_board_thm",
		Binders:    "(P Q : Prop) (hp : P) (hpq : P → Q)",
		Goal:       "Q",
	})
	if step5.SelectedNodeID != "tree_fresh_board_thm_r" {
		t.Fatalf("expected selected root tree_fresh_board_thm_r, got %q", step5.SelectedNodeID)
	}

	step6 := postMutate(lean.MutateRequest{
		Filename:   step5.Forest.Filename,
		Source:     step5.Forest.Source,
		SourceHash: step5.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_fresh_board_thm_r",
		ActionID:   "have_cut",
		Tactic:     "have",
		UserInput:  "hq : Q",
	})
	for _, d := range step6.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after have_cut: %+v\nsource:\n%s", d, step6.Forest.Source)
		}
	}
}

func TestBottomUpConnectHoistingAndRangeDiagnostics(t *testing.T) {
	mux := newTestServer(t, t.TempDir())

	baseSrc := "theorem main_consumer (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  sorry\n"

	recAdd := httptest.NewRecorder()
	mux.ServeHTTP(recAdd, newJSONReq(t, http.MethodPost, "/api/mutate", lean.MutateRequest{
		Filename:  "BottomUp.lean",
		Source:    baseSrc,
		Operation: "add_theorem",
		DeclKind:  "theorem",
		DeclName:  "later_helper",
		Binders:   "{P Q : Prop} (hpq : P → Q) (hp : P)",
		Goal:      "Q",
	}))
	if recAdd.Code != http.StatusOK {
		t.Fatalf("add_theorem failed: %d %s", recAdd.Code, recAdd.Body.String())
	}
	var afterAdd lean.MutateResponse
	_ = json.Unmarshal(recAdd.Body.Bytes(), &afterAdd)

	_, consumerRoot := findTestNode(afterAdd.Forest, "tree_main_consumer_r")
	if consumerRoot == nil {
		t.Fatalf("missing tree_main_consumer_r")
	}
	offeredHelper := false
	for _, act := range consumerRoot.Actions {
		if act.ID == "lemma_later_helper" {
			offeredHelper = true
		}
	}
	if !offeredHelper {
		t.Fatalf("expected later_helper offered on main_consumer, got %+v", consumerRoot.Actions)
	}

	recConn := httptest.NewRecorder()
	mux.ServeHTTP(recConn, newJSONReq(t, http.MethodPost, "/api/mutate", lean.MutateRequest{
		Filename:   "BottomUp.lean",
		Source:     afterAdd.Forest.Source,
		SourceHash: afterAdd.Forest.SourceHash,
		Operation:  "connect_lemma",
		DeclName:   "later_helper",
		NodeID:     "tree_main_consumer_r",
	}))
	if recConn.Code != http.StatusOK {
		t.Fatalf("connect_lemma failed: %d %s", recConn.Code, recConn.Body.String())
	}
	var afterConn lean.MutateResponse
	_ = json.Unmarshal(recConn.Body.Bytes(), &afterConn)

	if strings.Index(afterConn.Forest.Source, "theorem later_helper") > strings.Index(afterConn.Forest.Source, "theorem main_consumer") {
		t.Fatalf("expected later_helper hoisted above main_consumer, got:\n%s", afterConn.Forest.Source)
	}

	// Reject circular connect_lemma
	recCycle := httptest.NewRecorder()
	mux.ServeHTTP(recCycle, newJSONReq(t, http.MethodPost, "/api/mutate", lean.MutateRequest{
		Filename:   "BottomUp.lean",
		Source:     afterConn.Forest.Source,
		SourceHash: afterConn.Forest.SourceHash,
		Operation:  "connect_lemma",
		DeclName:   "main_consumer",
		NodeID:     "tree_later_helper_r",
	}))
	if recCycle.Code == http.StatusOK || !strings.Contains(recCycle.Body.String(), "circular dependency") {
		t.Fatalf("expected circular dependency rejection, got %d %s", recCycle.Code, recCycle.Body.String())
	}

	// Byte-range diagnostic overlap onto errored node (`2-1`)
	errForest := lean.ElaborateLeanSource("Err.lean", "theorem err_demo (P : Prop) : P := by\n  exact nonexistent_hyp\n")
	if len(errForest.Trees) != 1 || errForest.Trees[0].Verdict != "error" {
		t.Fatalf("expected tree verdict 'error', got %+v", errForest.Trees)
	}
	errNode := errForest.Trees[0].Nodes[0]
	if !errNode.HasError || errNode.Status != "error" || !errNode.CanEdit || !errNode.CanPrune {
		t.Fatalf("expected errored node with HasError, Status='error', CanEdit, CanPrune; got %+v", errNode)
	}

	// Open Proof Obligation vs Rejected Step criterion:
	// 1. Valid partial derivation with `Tactic.unsolvedGoals` + `sorry` stays `incomplete` (never `error`)
	partialForest := lean.ElaborateLeanSource("Partial.lean", "theorem partial_demo (P Q : Prop) : P ∧ Q := by\n  constructor\n  · sorry\n")
	if len(partialForest.Trees) != 1 || partialForest.Trees[0].Verdict != "incomplete" {
		t.Fatalf("expected valid partial derivation verdict 'incomplete', got %+v", partialForest.Trees)
	}
	for _, d := range partialForest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("expected open proof obligations to emit warning diagnostics rather than error, got %+v", d)
		}
	}
	for _, n := range partialForest.Trees[0].Nodes {
		if n.HasError || n.Status == "error" {
			t.Fatalf("expected zero errored nodes in valid partial derivation, got %+v", n)
		}
	}

	// 2. Explicit `done` assertion failure IS a rejected tactic step (`error`)
	doneForest := lean.ElaborateLeanSource("DoneFail.lean", "theorem done_demo (P : Prop) : P := by\n  done\n")
	if len(doneForest.Trees) != 1 || doneForest.Trees[0].Verdict != "error" {
		t.Fatalf("expected failed explicit `done` assertion to yield verdict 'error', got %+v", doneForest.Trees)
	}

	// 3. Rejected tactic in one branch marks only the attempted tactic as `error`, leaving sibling `sorry` as `open`
	mixedBranchSrc := "theorem mixed_branch (P Q R : Prop) (h : P ∨ Q) : R := by\n  cases h with\n  | inl hp =>\n    exact hp\n  | inr hq =>\n    sorry\n"
	mixedForest := lean.ElaborateLeanSource("Mixed.lean", mixedBranchSrc)
	if len(mixedForest.Trees) != 1 || mixedForest.Trees[0].Verdict != "error" {
		t.Fatalf("expected mixed branch with type mismatch to have tree verdict 'error', got %+v", mixedForest.Trees)
	}
	_, leftErr := findTestNode(mixedForest, "tree_mixed_branch_r_0")
	_, rightSorry := findTestNode(mixedForest, "tree_mixed_branch_r_1")
	if leftErr == nil || !leftErr.HasError || leftErr.Status != "error" {
		t.Fatalf("expected rejected `exact hp` branch to have Status='error', got %+v", leftErr)
	}
	if rightSorry == nil || rightSorry.HasError || rightSorry.Status != "open" {
		t.Fatalf("expected unattempted sibling `sorry` branch to stay Status='open' without HasError, got %+v", rightSorry)
	}
}

func findTestNode(f *lean.ProofForest, id string) (*lean.DerivationTree, *lean.DerivationNode) {
	for i := range f.Trees {
		tr := &f.Trees[i]
		for _, n := range tr.Nodes {
			if n.ID == id {
				return tr, n
			}
		}
	}
	return nil, nil
}

func TestWorkspaceStoreMultiKernelPathsAndSidecarDecoupling(t *testing.T) {
	wsDir := t.TempDir()
	mux := newTestServer(t, wsDir)

	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newJSONReq(t, http.MethodPost, "/api/workspaces", map[string]string{"title": "Algebra Study"}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("POST /api/workspaces status=%d body=%s", recCreate.Code, recCreate.Body.String())
	}

	// 1. Save Lean file with SidecarLayout, then mutate via /api/mutate (`3-1`): sidecar on disk MUST survive untouched!
	recSave := httptest.NewRecorder()
	mux.ServeHTTP(recSave, newJSONReq(t, http.MethodPut, "/api/workspaces/algebra-study/file", map[string]any{
		"path":      "Algebra/Monoid.lean",
		"source":    "theorem id_refl (x : Nat) : x = x := by\n  sorry\n",
		"elaborate": true,
		"setActive": true,
		"layout": &lean.SidecarLayout{
			Version:     1,
			TreeOffsets: map[string]lean.Vec2{"id_refl": {X: 180, Y: -90}},
		},
	}))
	if recSave.Code != http.StatusOK {
		t.Fatalf("PUT file failed: %d %s", recSave.Code, recSave.Body.String())
	}

	recMut := httptest.NewRecorder()
	mux.ServeHTTP(recMut, newJSONReq(t, http.MethodPost, "/api/mutate", lean.MutateRequest{
		WorkspaceID: "algebra-study",
		Filename:    "Algebra/Monoid.lean",
		Source:      "theorem id_refl (x : Nat) : x = x := by\n  sorry\n",
		Operation:   "apply_tactic",
		NodeID:      "tree_id_refl_r",
		ActionID:    "rfl",
		Tactic:      "rfl",
	}))
	if recMut.Code != http.StatusOK {
		t.Fatalf("POST /api/mutate failed: %d %s", recMut.Code, recMut.Body.String())
	}
	if _, err := os.Stat(filepath.Join(wsDir, "algebra-study", "Algebra", "Monoid.prfrst.json")); err != nil {
		t.Fatalf("expected Monoid.prfrst.json sidecar preserved after server source mutation: %v", err)
	}

	// 2. Verify multi-kernel `.v` file path is preserved as `Logic/RocqDemo.v` (never `RocqDemo.v.lean`!)
	recRocq := httptest.NewRecorder()
	mux.ServeHTTP(recRocq, newJSONReq(t, http.MethodPut, "/api/workspaces/algebra-study/file", map[string]any{
		"path":      "Logic/RocqDemo.v",
		"source":    "Theorem id_prop : forall P : Prop, P -> P.\nProof. intro H. exact H. Qed.\n",
		"elaborate": true,
	}))
	if recRocq.Code != http.StatusOK {
		t.Fatalf("PUT .v file failed: %d %s", recRocq.Code, recRocq.Body.String())
	}
	if _, err := os.Stat(filepath.Join(wsDir, "algebra-study", "Logic", "RocqDemo.v")); err != nil {
		t.Fatalf("expected Logic/RocqDemo.v saved with .v extension: %v", err)
	}

	// 3. Reject path traversal
	recBad := httptest.NewRecorder()
	mux.ServeHTTP(recBad, newJSONReq(t, http.MethodPut, "/api/workspaces/algebra-study/file", map[string]any{
		"path":   "../escape.lean",
		"source": "theorem bad : True := by trivial\n",
	}))
	if recBad.Code == http.StatusOK {
		t.Fatalf("expected path traversal '../escape.lean' to be rejected")
	}
}

func TestWorkspaceImportResolutionAndZipRoundTrip(t *testing.T) {
	wsDir := t.TempDir()
	mux := newTestServer(t, wsDir)

	// 1. Open seeded multi-file `04-modular` workspace (`Modular/Basic.lean` + `Modular/Main.lean`)
	recWs := httptest.NewRecorder()
	mux.ServeHTTP(recWs, newLoopbackReq(http.MethodGet, "/api/workspaces/04-modular", nil, ""))
	if recWs.Code != http.StatusOK {
		t.Fatalf("GET /api/workspaces/04-modular status=%d body=%s", recWs.Code, recWs.Body.String())
	}
	var modSnap server.WorkspaceSnapshot
	_ = json.Unmarshal(recWs.Body.Bytes(), &modSnap)
	if modSnap.Forest == nil || len(modSnap.Forest.Trees) != 3 {
		t.Fatalf("expected 3 elaborated trees in Modular/Main.lean, got %+v", modSnap.Forest)
	}

	// 2. Connect imported `or_elim_step` via disk-backed workspace (`3-2`, no workspaceFiles in request!)
	recMut := httptest.NewRecorder()
	mux.ServeHTTP(recMut, newJSONReq(t, http.MethodPost, "/api/mutate", lean.MutateRequest{
		WorkspaceID: "04-modular",
		Filename:    "Modular/Main.lean",
		Source:      modSnap.Forest.Source,
		SourceHash:  modSnap.Forest.SourceHash,
		Operation:   "connect_lemma",
		DeclName:    "or_elim_step",
		NodeID:      "tree_modular_open_frontier_r",
	}))
	if recMut.Code != http.StatusOK {
		t.Fatalf("connect_lemma with imported theorem failed: %d %s", recMut.Code, recMut.Body.String())
	}
	var mutRes lean.MutateResponse
	_ = json.Unmarshal(recMut.Body.Bytes(), &mutRes)
	for _, d := range mutRes.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after applying imported lemma: %+v\nsource:\n%s", d, mutRes.Forest.Source)
		}
	}

	// 3. Circular workspace imports on disk emit a clean cycle diagnostic
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/04-modular/file", map[string]any{
		"path":   "Cycle/B.lean",
		"source": "import Cycle.A\ntheorem tb (P : Prop) (hp : P) : P := by exact hp\n",
	}))
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/04-modular/file", map[string]any{
		"path":   "Cycle/A.lean",
		"source": "import Cycle.B\ntheorem ta (P : Prop) (hp : P) : P := by exact hp\n",
	}))
	recCycle := httptest.NewRecorder()
	mux.ServeHTTP(recCycle, newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]any{
		"workspaceId": "04-modular",
		"filename":    "Cycle/A.lean",
		"source":      "import Cycle.B\ntheorem ta (P : Prop) (hp : P) : P := by exact hp\n",
	}))
	var cycleForest lean.ProofForest
	_ = json.Unmarshal(recCycle.Body.Bytes(), &cycleForest)
	hasCycle := false
	for _, d := range cycleForest.Diagnostics {
		if d.Severity == "error" && strings.Contains(d.Message, "circular workspace import") {
			hasCycle = true
		}
	}
	if !hasCycle {
		t.Fatalf("expected circular workspace import diagnostic, got %+v", cycleForest.Diagnostics)
	}

	// 4. ZIP Export & Import round-trip (`sidecar` and `embedded`) + Zip-Slip rejection
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodDelete, "/api/workspaces/04-modular/file?path=Cycle", nil))
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/04-modular/file", map[string]any{
		"path":   "Modular/Main.lean",
		"source": mutRes.Forest.Source,
		"layout": &lean.SidecarLayout{
			Version:     1,
			TreeOffsets: map[string]lean.Vec2{"composed_pipeline": {X: 410, Y: -220}},
			Notes: []lean.BoardNote{{
				ID: "note_zip_1", Body: "Preserved across ZIP round-trip", Color: "amber", X: 120, Y: 80,
			}},
		},
	}))

	for _, mode := range []string{"sidecar", "embedded"} {
		recZip := httptest.NewRecorder()
		mux.ServeHTTP(recZip, newLoopbackReq(http.MethodGet, "/api/workspaces/04-modular/export-zip?mode="+mode, nil, ""))
		if recZip.Code != http.StatusOK || recZip.Body.Len() == 0 {
			t.Fatalf("export-zip (%s) failed: code=%d", mode, recZip.Code)
		}

		reqImp := newLoopbackReq(http.MethodPost, "/api/workspaces/import?title=reimported-"+mode, bytes.NewReader(recZip.Body.Bytes()), "application/zip")
		recImp := httptest.NewRecorder()
		mux.ServeHTTP(recImp, reqImp)
		if recImp.Code != http.StatusCreated {
			t.Fatalf("import-zip (%s) failed: code=%d body=%s", mode, recImp.Code, recImp.Body.String())
		}
		var imported server.WorkspaceSnapshot
		_ = json.Unmarshal(recImp.Body.Bytes(), &imported)
		var gotMain *server.WorkspaceFileEntry
		for i := range imported.Files {
			if imported.Files[i].Path == "Modular/Main.lean" {
				gotMain = &imported.Files[i]
			}
		}
		if gotMain == nil || gotMain.Layout == nil || gotMain.Layout.TreeOffsets["composed_pipeline"].X != 410 {
			t.Fatalf("layout mismatch after %s round-trip: %+v", mode, gotMain)
		}
	}

	var slipBuf bytes.Buffer
	zw := zip.NewWriter(&slipBuf)
	w, _ := zw.Create("../../evil.lean")
	_, _ = w.Write([]byte("theorem evil : True := by trivial\n"))
	_ = zw.Close()

	recSlip := httptest.NewRecorder()
	mux.ServeHTTP(recSlip, newLoopbackReq(http.MethodPost, "/api/workspaces/import", bytes.NewReader(slipBuf.Bytes()), "application/zip"))
	if recSlip.Code == http.StatusCreated || recSlip.Code == http.StatusOK {
		t.Fatalf("expected Zip-Slip archive to be rejected, got %d", recSlip.Code)
	}
}
