package main

import (
	"bytes"
	"encoding/json"
	"io/fs"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"

	"prfrst/internal/lean"
	"prfrst/internal/server"
)

func TestPresetsAndElaboratorRoundTrip(t *testing.T) {
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("failed to sub web fs: %v", err)
	}
	srv := server.New(embeddedAssets, "")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	// 1. Verify embedded index.html & JS modules are served
	for _, path := range []string{"/", "/styles.css", "/js/app.js", "/js/rtree.js", "/js/layout.js", "/js/renderer.js"} {
		req := httptest.NewRequest(http.MethodGet, path, nil)
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, req)
		if rec.Code != http.StatusOK || rec.Body.Len() == 0 {
			t.Fatalf("GET %s failed: status=%d len=%d", path, rec.Code, rec.Body.Len())
		}
	}

	// 2. Verify all presets (including generated StressBenchmark.lean) elaborate cleanly
	for _, id := range []string{"logic", "nat", "topology", "stress"} {
		req := httptest.NewRequest(http.MethodGet, "/api/preset/"+id, nil)
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, req)
		if rec.Code != http.StatusOK {
			t.Fatalf("preset %s status=%d", id, rec.Code)
		}
		var forest lean.ProofForest
		if err := json.Unmarshal(rec.Body.Bytes(), &forest); err != nil {
			t.Fatalf("unmarshal preset %s: %v", id, err)
		}
		if len(forest.Trees) < 3 {
			t.Fatalf("preset %s expected >=3 trees, got %d", id, len(forest.Trees))
		}
		if id == "stress" && forest.Stats.TotalNodes < 1200 {
			t.Fatalf("expected StressBenchmark.lean preset to parse >=1200 nodes, got %d", forest.Stats.TotalNodes)
		}
		if id == "logic" {
			if len(forest.MetaLinks) == 0 {
				t.Fatalf("expected metavariable coupling links in logic preset")
			}
			if len(forest.LemmaLinks) == 0 {
				t.Fatalf("expected cross-lemma links in logic preset")
			}
			if forest.Stats.OpenGoals == 0 {
				t.Fatalf("expected open sorry goal in logic preset")
			}
		}
	}

	// 3. Verify round-trip embedded layout comment preserves pure .lean code and restores offsets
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
	stripped := lean.StripEmbeddedLayout(embedded)
	if stripped != origLean {
		t.Fatalf("round-trip strip mismatch:\ngot:  %q\nwant: %q", stripped, origLean)
	}
	reloaded := lean.ElaborateLeanSource("Demo.lean", embedded, nil)
	if len(reloaded.Trees) != 1 || reloaded.Trees[0].RootOffset == nil || reloaded.Trees[0].RootOffset.X != 320 {
		t.Fatalf("failed to restore RootOffset from embedded layout: %+v", reloaded.Trees)
	}

	// 4. Verify 1,400-node stress generator endpoint
	reqStress := httptest.NewRequest(http.MethodGet, "/api/stress?nodes=1400", nil)
	recStress := httptest.NewRecorder()
	mux.ServeHTTP(recStress, reqStress)
	if recStress.Code != http.StatusOK {
		t.Fatalf("stress endpoint failed: %d", recStress.Code)
	}
	var bench lean.ProofForest
	if err := json.Unmarshal(recStress.Body.Bytes(), &bench); err != nil {
		t.Fatalf("unmarshal stress forest: %v", err)
	}
	if bench.Stats.TotalNodes < 1000 {
		t.Fatalf("expected >=1000 stress nodes, got %d", bench.Stats.TotalNodes)
	}

	// 5. Verify POST /api/elaborate
	elabBody, _ := json.Marshal(map[string]any{
		"filename": "Custom.lean",
		"source":   origLean,
	})
	reqElab := httptest.NewRequest(http.MethodPost, "/api/elaborate", bytes.NewReader(elabBody))
	recElab := httptest.NewRecorder()
	mux.ServeHTTP(recElab, reqElab)
	if recElab.Code != http.StatusOK {
		t.Fatalf("POST /api/elaborate failed: %d", recElab.Code)
	}
}

func TestInteractiveProofMutationsAndDriverBoundary(t *testing.T) {
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("failed to sub web fs: %v", err)
	}
	srv := server.New(embeddedAssets, "")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	// Load LogicForest.lean preset
	reqPreset := httptest.NewRequest(http.MethodGet, "/api/preset/logic", nil)
	recPreset := httptest.NewRecorder()
	mux.ServeHTTP(recPreset, reqPreset)
	if recPreset.Code != http.StatusOK {
		t.Fatalf("GET /api/preset/logic status=%d", recPreset.Code)
	}
	var logic lean.ProofForest
	if err := json.Unmarshal(recPreset.Body.Bytes(), &logic); err != nil {
		t.Fatalf("unmarshal logic preset: %v", err)
	}
	if logic.Language != "lean4" || logic.FileExt != ".lean" {
		t.Fatalf("expected prover metadata lean4/.lean, got %q/%q", logic.Language, logic.FileExt)
	}

	// Verify stable path-based IDs and rule action suggestions on the open goal in `disjunctive_frontier`
	openNodeID := "tree_disjunctive_frontier_r_1"
	siblingNodeID := "tree_disjunctive_frontier_r_0"
	var openNode *lean.DerivationNode
	for _, tr := range logic.Trees {
		for _, nd := range tr.Nodes {
			if nd.ID == openNodeID {
				openNode = nd
			}
		}
	}
	if openNode == nil || !openNode.CanEdit || len(openNode.Actions) == 0 {
		t.Fatalf("expected editable open goal %s with suggested actions, got %+v", openNodeID, openNode)
	}

	postMutate := func(payload lean.MutateRequest) lean.MutateResponse {
		t.Helper()
		b, _ := json.Marshal(payload)
		req := httptest.NewRequest(http.MethodPost, "/api/mutate", bytes.NewReader(b))
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, req)
		if rec.Code != http.StatusOK {
			t.Fatalf("POST /api/mutate (%s) status=%d body=%s", payload.Operation, rec.Code, rec.Body.String())
		}
		var out lean.MutateResponse
		if err := json.Unmarshal(rec.Body.Bytes(), &out); err != nil {
			t.Fatalf("unmarshal mutate response: %v", err)
		}
		return out
	}

	// 1. Apply `apply hQR` on `tree_disjunctive_frontier_r_1` and verify sibling ID stability + focus step
	step1 := postMutate(lean.MutateRequest{
		Filename:  logic.Filename,
		Source:    logic.Source,
		Operation: "apply_tactic",
		NodeID:    openNodeID,
		ActionID:  "apply_hQR",
		Tactic:    "apply hQR\nsorry",
	})
	if step1.SelectedNodeID != "tree_disjunctive_frontier_r_1_0" {
		t.Fatalf("expected focus to advance to new subgoal tree_disjunctive_frontier_r_1_0, got %q", step1.SelectedNodeID)
	}
	hasSibling := false
	for _, tr := range step1.Forest.Trees {
		for _, nd := range tr.Nodes {
			if nd.ID == siblingNodeID {
				hasSibling = true
			}
		}
	}
	if !hasSibling {
		t.Fatalf("expected sibling node ID %s to remain unchanged after editing right branch", siblingNodeID)
	}

	// 2. Close `tree_disjunctive_frontier_r_1_0` with `exact hq` -> entire file has 0 open goals!
	step2 := postMutate(lean.MutateRequest{
		Filename:  step1.Forest.Filename,
		Source:    step1.Forest.Source,
		Operation: "apply_tactic",
		NodeID:    step1.SelectedNodeID,
		ActionID:  "exact_hq",
		Tactic:    "exact hq",
	})
	if step2.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals after closing proof, got %d (source:\n%s)", step2.Forest.Stats.OpenGoals, step2.Forest.Source)
	}
	for _, d := range step2.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after interactive proof completion: %+v", d)
		}
	}

	// 3. Prune `tree_disjunctive_frontier_r_1` back to `sorry` while keeping `r_0` intact
	step3 := postMutate(lean.MutateRequest{
		Filename:  step2.Forest.Filename,
		Source:    step2.Forest.Source,
		Operation: "prune_node",
		NodeID:    openNodeID,
	})
	if step3.Forest.Stats.OpenGoals != 1 {
		t.Fatalf("expected 1 open goal after pruning right branch back to sorry, got %d", step3.Forest.Stats.OpenGoals)
	}

	// 4. Extract open subgoal as a standalone linked theorem (`extract_lemma`)
	pos := &lean.Vec2{X: -320, Y: 40}
	step4 := postMutate(lean.MutateRequest{
		Filename:  step3.Forest.Filename,
		Source:    step3.Forest.Source,
		Operation: "extract_lemma",
		NodeID:    openNodeID,
		DeclName:  "disj_right_branch_lem",
		Position:  pos,
	})
	if step4.CreatedTreeID != "tree_disj_right_branch_lem" {
		t.Fatalf("expected extracted tree_disj_right_branch_lem, got %q", step4.CreatedTreeID)
	}
	foundLink := false
	for _, lk := range step4.Forest.LemmaLinks {
		if lk.LemmaName == "disj_right_branch_lem" {
			foundLink = true
		}
	}
	if !foundLink {
		t.Fatalf("expected cross-tree LemmaLink for extracted lemma, got %+v", step4.Forest.LemmaLinks)
	}
	for _, d := range step4.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after extract_lemma: %+v\nsource:\n%s", d, step4.Forest.Source)
		}
	}

	// 5. Add a brand-new theorem on the whiteboard (`add_theorem`) + expand with `have_cut`
	step5 := postMutate(lean.MutateRequest{
		Filename:  step4.Forest.Filename,
		Source:    step4.Forest.Source,
		Operation: "add_theorem",
		DeclKind:  "theorem",
		DeclName:  "fresh_board_thm",
		Binders:   "(P Q : Prop) (hp : P) (hpq : P → Q)",
		Goal:      "Q",
		Position:  &lean.Vec2{X: 600, Y: 0},
	})
	if step5.SelectedNodeID != "tree_fresh_board_thm_r" {
		t.Fatalf("expected selected root tree_fresh_board_thm_r, got %q", step5.SelectedNodeID)
	}

	step6 := postMutate(lean.MutateRequest{
		Filename:  step5.Forest.Filename,
		Source:    step5.Forest.Source,
		Operation: "apply_tactic",
		NodeID:    "tree_fresh_board_thm_r",
		ActionID:  "have_cut",
		Tactic:    "have",
		UserInput: "hq : Q",
	})
	for _, d := range step6.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after have_cut: %+v\nsource:\n%s", d, step6.Forest.Source)
		}
	}
}

func TestBottomUpConnectHoistingAndInlineDiagnostics(t *testing.T) {
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("failed to sub web fs: %v", err)
	}
	srv := server.New(embeddedAssets, "")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	// Start with consumer theorem at top of file
	baseSrc := "theorem main_consumer (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  sorry\n"
	baseLayout := &lean.SidecarLayout{
		Version:     1,
		TreeOffsets: map[string]lean.Vec2{"main_consumer": {X: 100, Y: 200}},
	}

	// 1. Add helper lemma AFTER `main_consumer` (bottom-up whiteboard creation order)
	addBody, _ := json.Marshal(lean.MutateRequest{
		Filename:  "BottomUp.lean",
		Source:    baseSrc,
		Layout:    baseLayout,
		Operation: "add_theorem",
		DeclKind:  "theorem",
		DeclName:  "later_helper",
		Binders:   "{P Q : Prop} (hpq : P → Q) (hp : P)",
		Goal:      "Q",
		Position:  &lean.Vec2{X: -260, Y: 200},
	})
	recAdd := httptest.NewRecorder()
	mux.ServeHTTP(recAdd, httptest.NewRequest(http.MethodPost, "/api/mutate", bytes.NewReader(addBody)))
	if recAdd.Code != http.StatusOK {
		t.Fatalf("add_theorem failed: %d %s", recAdd.Code, recAdd.Body.String())
	}
	var afterAdd lean.MutateResponse
	_ = json.Unmarshal(recAdd.Body.Bytes(), &afterAdd)

	// Verify `later_helper` currently sits below `main_consumer` in `.lean`, yet is already offered in `main_consumer`'s Actions!
	if strings.Index(afterAdd.Forest.Source, "theorem main_consumer") > strings.Index(afterAdd.Forest.Source, "theorem later_helper") {
		t.Fatalf("expected later_helper to initially appear after main_consumer")
	}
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
		t.Fatalf("expected later_helper to be offered as acyclic-callable lemma on main_consumer, got %+v", consumerRoot.Actions)
	}

	// 2. Drag-connect `later_helper` onto `tree_main_consumer_r` (`connect_lemma`)
	connLayout := &lean.SidecarLayout{
		Version: 1,
		TreeOffsets: map[string]lean.Vec2{
			"main_consumer": {X: 100, Y: 200},
			"later_helper":  {X: -260, Y: 200},
		},
	}
	connBody, _ := json.Marshal(lean.MutateRequest{
		Filename:  "BottomUp.lean",
		Source:    afterAdd.Forest.Source,
		Layout:    connLayout,
		Operation: "connect_lemma",
		DeclName:  "later_helper",
		NodeID:    "tree_main_consumer_r",
	})
	recConn := httptest.NewRecorder()
	mux.ServeHTTP(recConn, httptest.NewRequest(http.MethodPost, "/api/mutate", bytes.NewReader(connBody)))
	if recConn.Code != http.StatusOK {
		t.Fatalf("connect_lemma failed: %d %s", recConn.Code, recConn.Body.String())
	}
	var afterConn lean.MutateResponse
	_ = json.Unmarshal(recConn.Body.Bytes(), &afterConn)

	// Verify `later_helper` was automatically hoisted ABOVE `main_consumer` in `.lean` with zero compiler errors!
	idxHelper := strings.Index(afterConn.Forest.Source, "theorem later_helper")
	idxConsumer := strings.Index(afterConn.Forest.Source, "theorem main_consumer")
	if idxHelper < 0 || idxConsumer < 0 || idxHelper > idxConsumer {
		t.Fatalf("expected later_helper to be hoisted above main_consumer, got:\n%s", afterConn.Forest.Source)
	}
	for _, d := range afterConn.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after bottom-up connect_lemma: %+v\nsource:\n%s", d, afterConn.Forest.Source)
		}
	}
	hasLemmaLink := false
	for _, lk := range afterConn.Forest.LemmaLinks {
		if lk.LemmaName == "later_helper" && lk.ToTreeID == "tree_main_consumer" {
			hasLemmaLink = true
		}
	}
	if !hasLemmaLink {
		t.Fatalf("expected LemmaLink from later_helper to main_consumer, got %+v", afterConn.Forest.LemmaLinks)
	}

	// 3. Verify circular dependency is cleanly blocked (`main_consumer` -> `later_helper` when `main_consumer` already calls `later_helper`)
	cycleBody, _ := json.Marshal(lean.MutateRequest{
		Filename:  "BottomUp.lean",
		Source:    afterConn.Forest.Source,
		Operation: "connect_lemma",
		DeclName:  "main_consumer",
		NodeID:    "tree_later_helper_r",
	})
	recCycle := httptest.NewRecorder()
	mux.ServeHTTP(recCycle, httptest.NewRequest(http.MethodPost, "/api/mutate", bytes.NewReader(cycleBody)))
	if recCycle.Code == http.StatusOK {
		t.Fatalf("expected circular connect_lemma to be rejected with HTTP 400")
	}
	if !strings.Contains(recCycle.Body.String(), "circular dependency") {
		t.Fatalf("expected circular dependency message, got %s", recCycle.Body.String())
	}

	// 4. Verify node-level error diagnostic mapping (`HasError` + `Errors` + `CanEdit` recovery)
	diagForest := &lean.ProofForest{
		Filename: "Err.lean",
		Trees: []lean.DerivationTree{{
			ID:        "tree_err_demo",
			Name:      "err_demo",
			DeclKind:  "theorem",
			Status:    "proven",
			StartLine: 1,
			EndLine:   3,
			RootID:    "tree_err_demo_r",
			Nodes: []*lean.DerivationNode{{
				ID:         "tree_err_demo_r",
				TreeID:     "tree_err_demo",
				Goal:       "P",
				RawTactic:  "exact nonexistent_hyp",
				RuleName:   "exact nonexistent_hyp",
				RuleKind:   "axiom",
				Status:     "proven",
				SourceLine: 2,
			}},
		}},
		Diagnostics: []lean.Diagnostic{{
			Line:     2,
			Column:   3,
			Severity: "error",
			Message:  "unknown identifier 'nonexistent_hyp'",
		}},
	}
	lean.EnrichForestForEditing(diagForest)
	if diagForest.Trees[0].Status != "open" {
		t.Fatalf("expected tree with compiler error to be marked non-proven (open), got %q", diagForest.Trees[0].Status)
	}
	errNode := diagForest.Trees[0].Nodes[0]
	if !errNode.HasError || len(errNode.Errors) != 1 || !errNode.CanEdit || !errNode.CanPrune {
		t.Fatalf("expected errored node to expose HasError, Errors, CanEdit, and CanPrune, got %+v", errNode)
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
