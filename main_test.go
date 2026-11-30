package main

import (
	"archive/zip"
	"bytes"
	"encoding/json"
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

func TestPresetsAndElaboratorRoundTrip(t *testing.T) {
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("failed to sub web fs: %v", err)
	}
	srv := server.New(embeddedAssets, "")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	// 1. Verify embedded index.html & JS modules are served
	for _, path := range []string{"/", "/styles.css", "/js/app.js", "/js/workspace.js", "/js/rtree.js", "/js/layout.js", "/js/renderer.js"} {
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

func TestCloudWorkspaceStoreCRUDAndPersistence(t *testing.T) {
	wsDir := t.TempDir()
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("failed to sub web fs: %v", err)
	}
	srv := server.NewWithWorkspaces(embeddedAssets, "", wsDir)
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	// 1. Verify all 5 seeded project directories exist on server disk (1-file and multi-file)
	recList := httptest.NewRecorder()
	mux.ServeHTTP(recList, httptest.NewRequest(http.MethodGet, "/api/workspaces", nil))
	if recList.Code != http.StatusOK {
		t.Fatalf("GET /api/workspaces status=%d body=%s", recList.Code, recList.Body.String())
	}
	var listResp struct {
		Workspaces []server.WorkspaceMeta `json:"workspaces"`
	}
	if err := json.Unmarshal(recList.Body.Bytes(), &listResp); err != nil {
		t.Fatalf("unmarshal workspaces: %v", err)
	}
	if len(listResp.Workspaces) != 5 {
		t.Fatalf("expected 5 seeded server workspaces, got %d", len(listResp.Workspaces))
	}

	// 2. Create a new server workspace, add nested file + layout, rename, and verify disk persistence
	createBody, _ := json.Marshal(map[string]string{"title": "Algebra Study"})
	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, httptest.NewRequest(http.MethodPost, "/api/workspaces", bytes.NewReader(createBody)))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("POST /api/workspaces status=%d body=%s", recCreate.Code, recCreate.Body.String())
	}
	var created server.WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &created)
	if created.ID != "algebra-study" {
		t.Fatalf("expected workspace slug algebra-study, got %q", created.ID)
	}

	filePayload, _ := json.Marshal(map[string]any{
		"path":      "Algebra/Monoid.lean",
		"source":    "theorem id_refl (x : Nat) : x = x := by\n  rfl\n",
		"elaborate": true,
		"setActive": true,
		"layout": &lean.SidecarLayout{
			Version:     1,
			TreeOffsets: map[string]lean.Vec2{"id_refl": {X: 180, Y: -90}},
		},
	})
	recSave := httptest.NewRecorder()
	mux.ServeHTTP(recSave, httptest.NewRequest(http.MethodPut, "/api/workspaces/algebra-study/file", bytes.NewReader(filePayload)))
	if recSave.Code != http.StatusOK {
		t.Fatalf("PUT file failed: %d %s", recSave.Code, recSave.Body.String())
	}
	if _, err := os.Stat(filepath.Join(wsDir, "algebra-study", "Algebra", "Monoid.lean")); err != nil {
		t.Fatalf("expected persisted Monoid.lean on disk: %v", err)
	}
	if _, err := os.Stat(filepath.Join(wsDir, "algebra-study", "Algebra", "Monoid.prfrst.json")); err != nil {
		t.Fatalf("expected persisted Monoid.prfrst.json on disk: %v", err)
	}

	// Rename Algebra/Monoid.lean -> Algebra/Group.lean and verify sidecar moves with it
	renPayload, _ := json.Marshal(map[string]string{
		"oldPath": "Algebra/Monoid.lean",
		"newPath": "Algebra/Group.lean",
	})
	recRen := httptest.NewRecorder()
	mux.ServeHTTP(recRen, httptest.NewRequest(http.MethodPost, "/api/workspaces/algebra-study/rename", bytes.NewReader(renPayload)))
	if recRen.Code != http.StatusOK {
		t.Fatalf("POST rename failed: %d %s", recRen.Code, recRen.Body.String())
	}
	if _, err := os.Stat(filepath.Join(wsDir, "algebra-study", "Algebra", "Group.prfrst.json")); err != nil {
		t.Fatalf("expected sidecar renamed to Group.prfrst.json: %v", err)
	}

	// Reject path traversal (`../escape.lean`)
	badPayload, _ := json.Marshal(map[string]any{
		"path":   "../escape.lean",
		"source": "theorem bad : True := by trivial\n",
	})
	recBad := httptest.NewRecorder()
	mux.ServeHTTP(recBad, httptest.NewRequest(http.MethodPut, "/api/workspaces/algebra-study/file", bytes.NewReader(badPayload)))
	if recBad.Code == http.StatusOK {
		t.Fatalf("expected path traversal '../escape.lean' to be rejected")
	}

	// Delete the created workspace and verify removal from disk
	recDelWs := httptest.NewRecorder()
	mux.ServeHTTP(recDelWs, httptest.NewRequest(http.MethodDelete, "/api/workspaces/algebra-study", nil))
	if recDelWs.Code != http.StatusOK {
		t.Fatalf("DELETE /api/workspaces/algebra-study failed: %d %s", recDelWs.Code, recDelWs.Body.String())
	}
	if _, err := os.Stat(filepath.Join(wsDir, "algebra-study")); !os.IsNotExist(err) {
		t.Fatalf("expected algebra-study directory removed from disk after delete")
	}
}

func TestWorkspaceImportResolutionAndCrossFileMutations(t *testing.T) {
	wsDir := t.TempDir()
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("failed to sub web fs: %v", err)
	}
	srv := server.NewWithWorkspaces(embeddedAssets, "", wsDir)
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	// 1. Open seeded multi-file `04-modular` workspace (`Modular/Basic.lean` + `Modular/Main.lean`)
	recWs := httptest.NewRecorder()
	mux.ServeHTTP(recWs, httptest.NewRequest(http.MethodGet, "/api/workspaces/04-modular", nil))
	if recWs.Code != http.StatusOK {
		t.Fatalf("GET /api/workspaces/04-modular status=%d body=%s", recWs.Code, recWs.Body.String())
	}
	var modSnap server.WorkspaceSnapshot
	if err := json.Unmarshal(recWs.Body.Bytes(), &modSnap); err != nil {
		t.Fatalf("unmarshal 04-modular: %v", err)
	}
	if modSnap.Forest == nil || len(modSnap.Forest.Trees) != 3 {
		t.Fatalf("expected 3 elaborated trees in Modular/Main.lean, got %+v", modSnap.Forest)
	}
	for _, d := range modSnap.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected error in Modular/Main.lean with `import Modular.Basic`: %+v", d)
		}
	}

	// 2. Verify imported `or_elim_step` from `Modular.Basic` is suggested on `tree_modular_open_frontier_r`
	_, openRoot := findTestNode(modSnap.Forest, "tree_modular_open_frontier_r")
	if openRoot == nil {
		t.Fatalf("missing open root tree_modular_open_frontier_r")
	}
	foundImportedAction := false
	for _, act := range openRoot.Actions {
		if act.ID == "lemma_or_elim_step" && strings.Contains(act.Description, "Modular.Basic") {
			foundImportedAction = true
			break
		}
	}
	if !foundImportedAction {
		t.Fatalf("expected imported lemma_or_elim_step from Modular.Basic in actions, got %+v", openRoot.Actions)
	}

	// 3. Connect/apply imported `or_elim_step` via POST /api/mutate and verify cloud persistence
	mutBody, _ := json.Marshal(lean.MutateRequest{
		WorkspaceID: "04-modular",
		Filename:    "Modular/Main.lean",
		Source:      modSnap.Forest.Source,
		Operation:   "connect_lemma",
		DeclName:    "or_elim_step",
		NodeID:      "tree_modular_open_frontier_r",
	})
	recMut := httptest.NewRecorder()
	mux.ServeHTTP(recMut, httptest.NewRequest(http.MethodPost, "/api/mutate", bytes.NewReader(mutBody)))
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
	persistedBytes, err := os.ReadFile(filepath.Join(wsDir, "04-modular", "Modular", "Main.lean"))
	if err != nil || !strings.Contains(string(persistedBytes), "apply or_elim_step") {
		t.Fatalf("expected mutated Main.lean persisted on server disk, got %q (err=%v)", string(persistedBytes), err)
	}

	// Verify cross-file ExternalTheorems and node-level LemmaRefs point back to `Modular/Basic.lean`
	if len(mutRes.Forest.ExternalTheorems) == 0 {
		t.Fatalf("expected ExternalTheorems populated on Modular/Main.lean")
	}
	foundCrossRef := false
	for _, tr := range mutRes.Forest.Trees {
		for _, n := range tr.Nodes {
			for _, ref := range n.LemmaRefs {
				if ref.Name == "or_elim_step" && ref.FilePath == "Modular/Basic.lean" && ref.StartLine > 0 {
					foundCrossRef = true
				}
			}
		}
	}
	if !foundCrossRef {
		t.Fatalf("expected DerivationNode LemmaRefs to link or_elim_step -> Modular/Basic.lean")
	}

	// 4. Verify circular workspace imports (`A -> B -> A`) emit a clean error diagnostic without hanging
	cyclePayload, _ := json.Marshal(map[string]any{
		"filename": "Cycle/A.lean",
		"source":   "import Cycle.B\n\ntheorem ta (P : Prop) (hp : P) : P := by exact hp\n",
		"workspaceFiles": map[string]string{
			"Cycle/A.lean": "import Cycle.B\n\ntheorem ta (P : Prop) (hp : P) : P := by exact hp\n",
			"Cycle/B.lean": "import Cycle.A\n\ntheorem tb (P : Prop) (hp : P) : P := by exact hp\n",
		},
	})
	recCycle := httptest.NewRecorder()
	mux.ServeHTTP(recCycle, httptest.NewRequest(http.MethodPost, "/api/elaborate", bytes.NewReader(cyclePayload)))
	if recCycle.Code != http.StatusOK {
		t.Fatalf("cycle elaborate status=%d", recCycle.Code)
	}
	var cycleForest lean.ProofForest
	_ = json.Unmarshal(recCycle.Body.Bytes(), &cycleForest)
	hasCycleDiag := false
	for _, d := range cycleForest.Diagnostics {
		if d.Severity == "error" && strings.Contains(d.Message, "circular workspace import") {
			hasCycleDiag = true
			break
		}
	}
	if !hasCycleDiag {
		t.Fatalf("expected circular workspace import diagnostic, got %+v", cycleForest.Diagnostics)
	}
}

func TestWorkspaceZipExportAndImportRoundTrip(t *testing.T) {
	wsDir := t.TempDir()
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("failed to sub web fs: %v", err)
	}
	srv := server.NewWithWorkspaces(embeddedAssets, "", wsDir)
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	// Attach custom layout + note to Modular/Main.lean inside `04-modular`
	recGet := httptest.NewRecorder()
	mux.ServeHTTP(recGet, httptest.NewRequest(http.MethodGet, "/api/workspaces/04-modular", nil))
	var origSnap server.WorkspaceSnapshot
	_ = json.Unmarshal(recGet.Body.Bytes(), &origSnap)

	var mainSrc string
	for _, f := range origSnap.Files {
		if f.Path == "Modular/Main.lean" {
			mainSrc = f.Source
		}
	}
	saveBody, _ := json.Marshal(map[string]any{
		"path":   "Modular/Main.lean",
		"source": mainSrc,
		"layout": &lean.SidecarLayout{
			Version:     1,
			TreeOffsets: map[string]lean.Vec2{"composed_pipeline": {X: 410, Y: -220}},
			Notes: []lean.BoardNote{{
				ID:    "note_zip_1",
				Body:  "Preserved across ZIP round-trip",
				Color: "amber",
				X:     120,
				Y:     80,
			}},
		},
	})
	recSave := httptest.NewRecorder()
	mux.ServeHTTP(recSave, httptest.NewRequest(http.MethodPut, "/api/workspaces/04-modular/file", bytes.NewReader(saveBody)))
	if recSave.Code != http.StatusOK {
		t.Fatalf("PUT layout failed: %d", recSave.Code)
	}

	for _, mode := range []string{"sidecar", "embedded"} {
		recZip := httptest.NewRecorder()
		mux.ServeHTTP(recZip, httptest.NewRequest(http.MethodGet, "/api/workspaces/04-modular/export-zip?mode="+mode, nil))
		if recZip.Code != http.StatusOK || recZip.Body.Len() == 0 {
			t.Fatalf("export-zip (%s) failed: code=%d", mode, recZip.Code)
		}

		reqImp := httptest.NewRequest(http.MethodPost, "/api/workspaces/import?title=reimported-"+mode, bytes.NewReader(recZip.Body.Bytes()))
		reqImp.Header.Set("Content-Type", "application/zip")
		recImp := httptest.NewRecorder()
		mux.ServeHTTP(recImp, reqImp)
		if recImp.Code != http.StatusCreated {
			t.Fatalf("import-zip (%s) failed: code=%d body=%s", mode, recImp.Code, recImp.Body.String())
		}
		var imported server.WorkspaceSnapshot
		if err := json.Unmarshal(recImp.Body.Bytes(), &imported); err != nil {
			t.Fatalf("unmarshal imported (%s): %v", mode, err)
		}
		if len(imported.Files) != 2 {
			t.Fatalf("expected 2 files in reimported (%s), got %d", mode, len(imported.Files))
		}
		var gotMain *server.WorkspaceFileEntry
		for i := range imported.Files {
			if imported.Files[i].Path == "Modular/Main.lean" {
				gotMain = &imported.Files[i]
			}
		}
		if gotMain == nil || gotMain.Layout == nil {
			t.Fatalf("missing Modular/Main.lean layout after %s round-trip: %+v", mode, gotMain)
		}
		if gotMain.Layout.TreeOffsets["composed_pipeline"].X != 410 || len(gotMain.Layout.Notes) != 1 {
			t.Fatalf("layout mismatch after %s round-trip: %+v", mode, gotMain.Layout)
		}
		if strings.Contains(gotMain.Source, "@prfrst") {
			t.Fatalf("expected pure .lean source without embedded @prfrst clutter on server disk in %s mode", mode)
		}
	}

	// Verify Zip-Slip archive (`../../evil.lean`) is rejected
	var slipBuf bytes.Buffer
	zw := zip.NewWriter(&slipBuf)
	w, _ := zw.Create("../../evil.lean")
	_, _ = w.Write([]byte("theorem evil : True := by trivial\n"))
	_ = zw.Close()

	reqSlip := httptest.NewRequest(http.MethodPost, "/api/workspaces/import", bytes.NewReader(slipBuf.Bytes()))
	reqSlip.Header.Set("Content-Type", "application/zip")
	recSlip := httptest.NewRecorder()
	mux.ServeHTTP(recSlip, reqSlip)
	if recSlip.Code == http.StatusCreated || recSlip.Code == http.StatusOK {
		t.Fatalf("expected Zip-Slip archive to be rejected, got %d", recSlip.Code)
	}
}
