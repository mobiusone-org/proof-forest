package main

import (
	"archive/zip"
	"bytes"
	"context"
	"encoding/json"
	"io"
	"io/fs"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"proof-forest/internal/lean"
	"proof-forest/internal/server"
)

func newTestServer(t *testing.T, wsDir string) *http.ServeMux {
	t.Helper()
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("failed to sub web fs: %v", err)
	}
	srv, err := server.NewWithWorkspaces(embeddedAssets, wsDir)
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

func mustElaborateLeanForTest(t *testing.T, filename, source string, wsFiles map[string]string) *lean.ProofForest {
	t.Helper()
	f, err := lean.ElaborateLeanSourceWithDispatcher(context.Background(), lean.DispatchContext{}, lean.DefaultWorkerDispatcher(), filename, source, wsFiles)
	if err != nil {
		t.Fatalf("ElaborateLeanSourceWithDispatcher(%s): %v", filename, err)
	}
	return f
}

func mutateLeanForTest(req lean.MutateRequest, wsFiles map[string]string) (*lean.MutateResponse, error) {
	return lean.MutateLeanProofWithDispatcher(
		context.Background(),
		lean.DispatchContext{WorkspaceID: req.WorkspaceID},
		lean.DefaultWorkerDispatcher(),
		req,
		wsFiles,
	)
}

func TestStaticAssetsTemplatesAndKernelHonesty(t *testing.T) {
	mux := newTestServer(t, t.TempDir())

	// 1. Verify embedded index.html & JS modules (including api.js & history.js) are served with revalidation ETag headers
	for _, path := range []string{
		"/", "/styles.css", "/js/app.js", "/js/api.js", "/js/history.js",
		"/js/editor.js", "/js/ide.js", "/js/workspace.js", "/js/rtree.js", "/js/layout.js", "/js/renderer.js",
	} {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newLoopbackReq(http.MethodGet, path, nil, ""))
		if rec.Code != http.StatusOK || rec.Body.Len() == 0 {
			t.Fatalf("GET %s failed: status=%d len=%d", path, rec.Code, rec.Body.Len())
		}
		if cc := rec.Header().Get("Cache-Control"); cc != "no-cache" {
			t.Fatalf("GET %s expected Cache-Control=no-cache, got %q", path, cc)
		}
		etag := rec.Header().Get("ETag")
		if etag == "" {
			t.Fatalf("GET %s expected non-empty ETag", path)
		}
		condReq := newLoopbackReq(http.MethodGet, path, nil, "")
		condReq.Header.Set("If-None-Match", etag)
		condRec := httptest.NewRecorder()
		mux.ServeHTTP(condRec, condReq)
		if condRec.Code != http.StatusNotModified {
			t.Fatalf("GET %s with matching If-None-Match expected 304, got %d", path, condRec.Code)
		}
	}

	// 2. Verify all 5 seeded workspaces elaborate cleanly through the real Lean 4 kernel
	for _, wsID := range []string{"01-logic", "02-hoare", "03-compiler", "04-type-safety", "05-scale"} {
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
		for _, d := range snap.Forest.Diagnostics {
			if d.Severity == "error" {
				t.Fatalf("workspace %s had unexpected kernel error diagnostic: %+v", wsID, d)
			}
		}
		if wsID == "05-scale" {
			if snap.Forest.Stats.TotalNodes < 1400 {
				t.Fatalf("expected ScaleVerification.lean to elaborate >=1400 nodes, got %d", snap.Forest.Stats.TotalNodes)
			}
			hasLargeTree := false
			for _, tr := range snap.Forest.Trees {
				if len(tr.Nodes) >= 100 {
					hasLargeTree = true
					break
				}
			}
			if !hasLargeTree {
				t.Fatalf("expected 05-scale to contain at least one single tree with >=100 derivation nodes")
			}
		}
		if wsID == "02-hoare" || wsID == "03-compiler" {
			if snap.Forest.Stats.OpenGoals != 0 {
				t.Fatalf("expected %s to have 0 open goals, got %d", wsID, snap.Forest.Stats.OpenGoals)
			}
			if len(snap.Forest.LemmaLinks) == 0 {
				t.Fatalf("expected cross-lemma links in %s", wsID)
			}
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
	drv := lean.DriverForFilename("Demo.lean")
	embedded := drv.EmbedLayoutComment(origLean, layout)
	if !strings.Contains(embedded, "/-! @proof-forest") {
		t.Fatalf("expected embedded @proof-forest doc comment")
	}
	if stripped := drv.StripEmbeddedLayout(embedded); stripped != origLean {
		t.Fatalf("round-trip strip mismatch:\ngot:  %q\nwant: %q", stripped, origLean)
	}
	extracted := drv.ExtractEmbeddedLayout(embedded)
	if extracted == nil || extracted.TreeOffsets["demo"].X != 320 {
		t.Fatalf("failed to extract embedded layout: %+v", extracted)
	}

	// 4. Verify `0-1` (`import Std` works repeatedly + `import NoSuchModule` reports 1 clean header error)
	stdForest := mustElaborateLeanForTest(t, "StdCheck.lean", "import Std\n\ntheorem std_ok (n : Nat) : n = n := by\n  rfl\n", nil)
	if len(stdForest.Trees) != 1 || stdForest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected `import Std` theorem to elaborate verified, got trees=%+v diags=%+v", stdForest.Trees, stdForest.Diagnostics)
	}
	badImp := mustElaborateLeanForTest(t, "BadImport.lean", "import NoSuchModuleXYZ\n\ntheorem t : True := by\n  trivial\n", nil)
	if len(badImp.Diagnostics) != 1 || badImp.Diagnostics[0].Line != 1 || badImp.Diagnostics[0].Severity != "error" {
		t.Fatalf("expected single line-1 header error for unknown import, got %+v", badImp.Diagnostics)
	}

	// 5. Verify `1-1` (`exact ⟨by sorry, hq⟩` is marked `incomplete`, never `verified`!)
	hiddenSorry := mustElaborateLeanForTest(t, "HiddenSorry.lean", "theorem sneaky (P Q : Prop) (hq : Q) : P ∧ Q := by\n  exact ⟨by sorry, hq⟩\n", nil)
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
	if _, err := server.NewWithWorkspaces(embeddedAssets, filepath.Join(blockingFile, "sub")); err == nil {
		t.Fatalf("expected NewWithWorkspaces to return error when workspacesDir cannot be created")
	}

	// 5. Local LAN / reverse-proxy Host allowlist, default-port Origin normalization, and Sec-Fetch-Site guard
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatal(err)
	}
	lanSrv, err := server.NewWithWorkspaces(embeddedAssets, t.TempDir())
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

	// Cross-site GET (no Origin header, Sec-Fetch-Site: cross-site) must be blocked even on an allowed LAN Host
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
	f0 := mustElaborateLeanForTest(t, "Pair.lean", unsolvedSrc, nil)
	_, secondGoal := f0.FindNode("tree_pair_unsolved_r_1")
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
	fInline := mustElaborateLeanForTest(t, "Inline.lean", inlineSeq, nil)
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

	openNodeID := "tree_contrapositive_or_r_1"
	siblingNodeID := "tree_contrapositive_or_r_0"

	step1 := postMutate(lean.MutateRequest{
		Filename:   logic.Filename,
		Source:     logic.Source,
		SourceHash: logic.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     openNodeID,
		ActionID:   "lemma_contrapositive",
		Tactic:     "apply contrapositive hqr hnr",
	})
	if step1.SelectedNodeID != "tree_contrapositive_or_r_1_0" {
		t.Fatalf("expected focus to advance to tree_contrapositive_or_r_1_0, got %q", step1.SelectedNodeID)
	}
	if _, sib := step1.Forest.FindNode(siblingNodeID); sib == nil {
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
		DeclName:   "glivenko_neg_lem",
	})
	if step4.CreatedTreeID != "tree_glivenko_neg_lem" {
		t.Fatalf("expected extracted tree_glivenko_neg_lem, got %q", step4.CreatedTreeID)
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

	// Quantified proposition in `have_cut` containing `:` must auto-generate a fresh binder name
	step7 := postMutate(lean.MutateRequest{
		Filename:   step6.Forest.Filename,
		Source:     step6.Forest.Source,
		SourceHash: step6.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_fresh_board_thm_r_1",
		ActionID:   "have_cut",
		Tactic:     "have",
		UserInput:  "∀ n : Nat, n = n",
	})
	for _, d := range step7.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after quantified have_cut: %+v\nsource:\n%s", d, step7.Forest.Source)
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

	_, consumerRoot := afterAdd.Forest.FindNode("tree_main_consumer_r")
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
	errForest := mustElaborateLeanForTest(t, "Err.lean", "theorem err_demo (P : Prop) : P := by\n  exact nonexistent_hyp\n", nil)
	if len(errForest.Trees) != 1 || errForest.Trees[0].Verdict != "error" {
		t.Fatalf("expected tree verdict 'error', got %+v", errForest.Trees)
	}
	errNode := errForest.Trees[0].Nodes[0]
	if !errNode.HasError || errNode.Status != "error" || !errNode.CanEdit || !errNode.CanPrune {
		t.Fatalf("expected errored node with HasError, Status='error', CanEdit, CanPrune; got %+v", errNode)
	}

	// Open Proof Obligation vs Rejected Step criterion:
	// 1. Valid partial derivation with `Tactic.unsolvedGoals` + `sorry` stays `incomplete` (never `error`)
	partialForest := mustElaborateLeanForTest(t, "Partial.lean", "theorem partial_demo (P Q : Prop) : P ∧ Q := by\n  constructor\n  · sorry\n", nil)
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
	doneForest := mustElaborateLeanForTest(t, "DoneFail.lean", "theorem done_demo (P : Prop) : P := by\n  done\n", nil)
	if len(doneForest.Trees) != 1 || doneForest.Trees[0].Verdict != "error" {
		t.Fatalf("expected failed explicit `done` assertion to yield verdict 'error', got %+v", doneForest.Trees)
	}

	// 3. Rejected tactic in one branch marks only the attempted tactic as `error`, leaving sibling `sorry` as `open`
	mixedBranchSrc := "theorem mixed_branch (P Q R : Prop) (h : P ∨ Q) : R := by\n  cases h with\n  | inl hp =>\n    exact hp\n  | inr hq =>\n    sorry\n"
	mixedForest := mustElaborateLeanForTest(t, "Mixed.lean", mixedBranchSrc, nil)
	if len(mixedForest.Trees) != 1 || mixedForest.Trees[0].Verdict != "error" {
		t.Fatalf("expected mixed branch with type mismatch to have tree verdict 'error', got %+v", mixedForest.Trees)
	}
	_, leftErr := mixedForest.FindNode("tree_mixed_branch_r_0")
	_, rightSorry := mixedForest.FindNode("tree_mixed_branch_r_1")
	if leftErr == nil || !leftErr.HasError || leftErr.Status != "error" {
		t.Fatalf("expected rejected `exact hp` branch to have Status='error', got %+v", leftErr)
	}
	if rightSorry == nil || rightSorry.HasError || rightSorry.Status != "open" {
		t.Fatalf("expected unattempted sibling `sorry` branch to stay Status='open' without HasError, got %+v", rightSorry)
	}

	// 4. Trailing incomplete tactic before next theorem or EOF is classified as `error` without tainting the next theorem
	trailingSrc := "theorem broken_tail : True := by\n  trivial\n  exact\n\ntheorem clean_after : True := by\n  trivial\n"
	trailingForest := mustElaborateLeanForTest(t, "Trailing.lean", trailingSrc, nil)
	if len(trailingForest.Trees) != 2 {
		t.Fatalf("expected 2 trees in Trailing.lean, got %+v", trailingForest.Trees)
	}
	if trailingForest.Trees[0].Verdict != "error" {
		t.Fatalf("expected broken_tail verdict 'error', got %q", trailingForest.Trees[0].Verdict)
	}
	if trailingForest.Trees[1].Verdict != "verified" {
		t.Fatalf("expected clean_after verdict 'verified', got %q", trailingForest.Trees[1].Verdict)
	}

	// 5. Hygienic (`_@._hyg`) and shadowed binders are marked inaccessible (`✝`) and never leak raw macro scopes
	shadowSrc := "theorem shadow_hyg (P Q : Prop) (h : P) : Q → (∃ _ : P, Q) → Q := by\n  intro h hex\n  cases hex with\n  | intro _ hq =>\n    sorry\n"
	shadowForest := mustElaborateLeanForTest(t, "Shadow.lean", shadowSrc, nil)
	_, shadowOpen := shadowForest.FindNode("tree_shadow_hyg_r_0_0")
	if shadowOpen == nil {
		t.Fatalf("missing shadow_hyg open leaf")
	}
	for _, hyp := range shadowOpen.Hypotheses {
		if strings.Contains(hyp.Name, "_hyg") || strings.Contains(hyp.Name, "_@") {
			t.Fatalf("leaked hygienic macro scope in hypothesis name: %+v", hyp)
		}
		if hyp.Type == "P" && !strings.Contains(hyp.Name, "✝") {
			t.Fatalf("expected shadowed/anonymous P hypothesis to carry ✝, got %+v", hyp)
		}
	}

	// 6. Unclosed binder in an imported workspace file never panics `parseSignature`
	_ = lean.ResolveWorkspaceImports("Main.lean", "import Broken\ntheorem m : True := by trivial\n", map[string]string{
		"Broken.lean": "theorem unclosed (\n",
		"Main.lean":   "import Broken\ntheorem m : True := by trivial\n",
	})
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
	mux.ServeHTTP(recSave, newJSONReq(t, http.MethodPut, "/api/workspaces/algebra-study/files", map[string]any{
		"files": []map[string]any{{
			"path":   "Algebra/Monoid.lean",
			"source": "theorem id_refl (x : Nat) : x = x := by\n  sorry\n",
			"layout": &lean.SidecarLayout{
				Version:     1,
				TreeOffsets: map[string]lean.Vec2{"id_refl": {X: 180, Y: -90}},
			},
			"updateLayout": true,
		}},
		"activeFile": "Algebra/Monoid.lean",
		"elaborate":  true,
		"setActive":  true,
	}))
	if recSave.Code != http.StatusOK {
		t.Fatalf("PUT files failed: %d %s", recSave.Code, recSave.Body.String())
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
	if _, err := os.Stat(filepath.Join(wsDir, "algebra-study", "Algebra", "Monoid.proof-forest.json")); err != nil {
		t.Fatalf("expected Monoid.proof-forest.json sidecar preserved after server source mutation: %v", err)
	}

	// 2. Verify multi-kernel `.v` file path is preserved as `Logic/RocqDemo.v` (never `RocqDemo.v.lean`!)
	recRocq := httptest.NewRecorder()
	mux.ServeHTTP(recRocq, newJSONReq(t, http.MethodPut, "/api/workspaces/algebra-study/files", map[string]any{
		"files": []map[string]any{{
			"path":   "Logic/RocqDemo.v",
			"source": "Theorem id_prop : forall P : Prop, P -> P.\nProof. intro H. exact H. Qed.\n",
		}},
		"activeFile": "Logic/RocqDemo.v",
		"elaborate":  true,
	}))
	if recRocq.Code != http.StatusOK {
		t.Fatalf("PUT .v file failed: %d %s", recRocq.Code, recRocq.Body.String())
	}
	if _, err := os.Stat(filepath.Join(wsDir, "algebra-study", "Logic", "RocqDemo.v")); err != nil {
		t.Fatalf("expected Logic/RocqDemo.v saved with .v extension: %v", err)
	}

	// 3. Reject path traversal with 400 (not 500) and reject moving a folder inside itself without leaving orphans
	recBad := httptest.NewRecorder()
	mux.ServeHTTP(recBad, newJSONReq(t, http.MethodPut, "/api/workspaces/algebra-study/files", map[string]any{
		"files": []map[string]any{{
			"path":   "../escape.lean",
			"source": "theorem bad : True := by trivial\n",
		}},
	}))
	if recBad.Code != http.StatusBadRequest {
		t.Fatalf("expected 400 Bad Request for path traversal '../escape.lean', got %d", recBad.Code)
	}

	recSelfMove := httptest.NewRecorder()
	mux.ServeHTTP(recSelfMove, newJSONReq(t, http.MethodPost, "/api/workspaces/algebra-study/rename", map[string]string{
		"oldPath": "Algebra",
		"newPath": "Algebra/Nested/Moved",
	}))
	if recSelfMove.Code != http.StatusBadRequest {
		t.Fatalf("expected 400 for moving folder inside itself, got %d", recSelfMove.Code)
	}
	if _, err := os.Stat(filepath.Join(wsDir, "algebra-study", "Algebra", "Nested")); !os.IsNotExist(err) {
		t.Fatalf("expected zero orphan directories created on rejected self-move, stat err=%v", err)
	}
}

func TestWorkspaceImportResolutionAndZipRoundTrip(t *testing.T) {
	wsDir := t.TempDir()
	mux := newTestServer(t, wsDir)

	// 1. Open seeded multi-file `04-type-safety` workspace (`TypeSafety/Syntax.lean`, `Progress.lean`, `Preservation.lean`)
	for _, modFile := range []string{"TypeSafety/Syntax.lean", "TypeSafety/Progress.lean"} {
		recMod := httptest.NewRecorder()
		mux.ServeHTTP(recMod, newLoopbackReq(http.MethodGet, "/api/workspaces/04-type-safety?file="+modFile, nil, ""))
		if recMod.Code != http.StatusOK {
			t.Fatalf("GET /api/workspaces/04-type-safety?file=%s status=%d body=%s", modFile, recMod.Code, recMod.Body.String())
		}
		var subSnap server.WorkspaceSnapshot
		_ = json.Unmarshal(recMod.Body.Bytes(), &subSnap)
		if subSnap.Forest == nil || len(subSnap.Forest.Trees) < 2 {
			t.Fatalf("expected >=2 elaborated trees in %s, got %+v", modFile, subSnap.Forest)
		}
		for _, d := range subSnap.Forest.Diagnostics {
			if d.Severity == "error" {
				t.Fatalf("unexpected compiler error in %s: %+v", modFile, d)
			}
		}
	}

	recWs := httptest.NewRecorder()
	mux.ServeHTTP(recWs, newLoopbackReq(http.MethodGet, "/api/workspaces/04-type-safety?file=TypeSafety/Preservation.lean", nil, ""))
	if recWs.Code != http.StatusOK {
		t.Fatalf("GET /api/workspaces/04-type-safety status=%d body=%s", recWs.Code, recWs.Body.String())
	}
	var modSnap server.WorkspaceSnapshot
	_ = json.Unmarshal(recWs.Body.Bytes(), &modSnap)
	if modSnap.Forest == nil || len(modSnap.Forest.Trees) != 3 {
		t.Fatalf("expected 3 elaborated trees in TypeSafety/Preservation.lean, got %+v", modSnap.Forest)
	}

	// 2. Connect imported `progress` via disk-backed workspace (`3-2`, no workspaceFiles in request!)
	recMut := httptest.NewRecorder()
	mux.ServeHTTP(recMut, newJSONReq(t, http.MethodPost, "/api/mutate", lean.MutateRequest{
		WorkspaceID: "04-type-safety",
		Filename:    "TypeSafety/Preservation.lean",
		Source:      modSnap.Forest.Source,
		SourceHash:  modSnap.Forest.SourceHash,
		Operation:   "connect_lemma",
		DeclName:    "progress",
		NodeID:      "tree_type_safety_step_r_1",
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
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/04-type-safety/files", map[string]any{
		"files": []map[string]any{
			{"path": "Cycle/B.lean", "source": "import Cycle.A\ntheorem tb (P : Prop) (hp : P) : P := by exact hp\n"},
			{"path": "Cycle/A.lean", "source": "import Cycle.B\ntheorem ta (P : Prop) (hp : P) : P := by exact hp\n"},
		},
	}))
	recCycle := httptest.NewRecorder()
	mux.ServeHTTP(recCycle, newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]any{
		"workspaceId": "04-type-safety",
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
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodDelete, "/api/workspaces/04-type-safety/file?path=Cycle", nil))
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/04-type-safety/files", map[string]any{
		"files": []map[string]any{{
			"path":   "TypeSafety/Preservation.lean",
			"source": mutRes.Forest.Source,
			"layout": &lean.SidecarLayout{
				Version:     1,
				TreeOffsets: map[string]lean.Vec2{"preservation": {X: 410, Y: -220}},
				Notes: []lean.BoardNote{{
					ID: "note_zip_1", Body: "Preserved across ZIP round-trip", Color: "amber", X: 120, Y: 80,
				}},
			},
			"updateLayout": true,
		}},
	}))

	for _, mode := range []string{"sidecar", "embedded"} {
		recZip := httptest.NewRecorder()
		mux.ServeHTTP(recZip, newLoopbackReq(http.MethodGet, "/api/workspaces/04-type-safety/export-zip?mode="+mode, nil, ""))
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
			if imported.Files[i].Path == "TypeSafety/Preservation.lean" {
				gotMain = &imported.Files[i]
			}
		}
		if gotMain == nil || gotMain.Layout == nil || gotMain.Layout.TreeOffsets["preservation"].X != 410 {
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

func TestBatchSaveFilesCrossFileRenameAndSidecarPreservation(t *testing.T) {
	wsDir := t.TempDir()
	mux := newTestServer(t, wsDir)

	// Seed an untouched sidecar on Syntax.lean and an offset on Progress.lean
	recSeedSyntax := httptest.NewRecorder()
	mux.ServeHTTP(recSeedSyntax, newLoopbackReq(http.MethodGet, "/api/workspaces/04-type-safety?file=TypeSafety/Syntax.lean", nil, ""))
	var initSnap server.WorkspaceSnapshot
	if err := json.Unmarshal(recSeedSyntax.Body.Bytes(), &initSnap); err != nil {
		t.Fatalf("unmarshal snapshot: %v", err)
	}

	var syntaxSrc, progressSrc, preservationSrc string
	for _, f := range initSnap.Files {
		switch f.Path {
		case "TypeSafety/Syntax.lean":
			syntaxSrc = f.Source
		case "TypeSafety/Progress.lean":
			progressSrc = f.Source
		case "TypeSafety/Preservation.lean":
			preservationSrc = f.Source
		}
	}

	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/04-type-safety/files", map[string]any{
		"files": []map[string]any{{
			"path":   "TypeSafety/Syntax.lean",
			"source": syntaxSrc,
			"layout": &lean.SidecarLayout{
				Version:     1,
				TreeOffsets: map[string]lean.Vec2{"skk_type": {X: 120, Y: -60}},
			},
			"updateLayout": true,
		}},
	}))

	// 1. Reject batch containing an invalid traversal path BEFORE modifying any file on disk
	recInvalid := httptest.NewRecorder()
	mux.ServeHTTP(recInvalid, newJSONReq(t, http.MethodPut, "/api/workspaces/04-type-safety/files", map[string]any{
		"files": []map[string]any{
			{"path": "TypeSafety/Progress.lean", "source": "-- overwritten\n"},
			{"path": "../escape.lean", "source": "theorem bad : True := by trivial\n"},
		},
		"elaborate": false,
	}))
	if recInvalid.Code != http.StatusBadRequest {
		t.Fatalf("expected 400 Bad Request on invalid path in batch, got %d", recInvalid.Code)
	}
	diskProgressAfterReject, err := os.ReadFile(filepath.Join(wsDir, "04-type-safety", "TypeSafety", "Progress.lean"))
	if err != nil || string(diskProgressAfterReject) != progressSrc {
		t.Fatalf("expected Progress.lean on disk untouched after rejected batch")
	}

	// 2. Atomically rename `theorem progress` -> `theorem progress_verified` across Progress.lean & Preservation.lean
	renamedProgress := strings.Replace(progressSrc, "theorem progress ", "theorem progress_verified ", 1)
	updatedPreservation := strings.Replace(
		preservationSrc,
		"  sorry",
		"  exact progress_verified ht",
		1,
	)

	recBatch := httptest.NewRecorder()
	mux.ServeHTTP(recBatch, newJSONReq(t, http.MethodPut, "/api/workspaces/04-type-safety/files", map[string]any{
		"activeFile": "TypeSafety/Preservation.lean",
		"elaborate":  true,
		"files": []map[string]any{
			{
				"path":         "TypeSafety/Progress.lean",
				"source":       renamedProgress,
				"updateLayout": true,
				"layout": &lean.SidecarLayout{
					Version:     1,
					TreeOffsets: map[string]lean.Vec2{"progress_verified": {X: 260, Y: -140}},
				},
			},
			{
				"path":         "TypeSafety/Preservation.lean",
				"source":       updatedPreservation,
				"updateLayout": false,
			},
		},
	}))
	if recBatch.Code != http.StatusOK {
		t.Fatalf("PUT /api/workspaces/04-type-safety/files failed: %d %s", recBatch.Code, recBatch.Body.String())
	}

	var batchRes struct {
		SavedPaths []string                 `json:"savedPaths"`
		Workspace  server.WorkspaceSnapshot `json:"workspace"`
		Forest     *lean.ProofForest        `json:"forest"`
	}
	if err := json.Unmarshal(recBatch.Body.Bytes(), &batchRes); err != nil {
		t.Fatalf("unmarshal batch response: %v", err)
	}
	if batchRes.Forest == nil {
		t.Fatalf("expected elaborated ProofForest in batch response")
	}
	for _, d := range batchRes.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected Lean kernel error after cross-file rename batch: %+v", d)
		}
	}
	if batchRes.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals in Preservation.lean after applying progress_verified, got %d", batchRes.Forest.Stats.OpenGoals)
	}

	// Untouched Syntax.proof-forest.json and updated Progress.proof-forest.json must both exist on disk
	if _, err := os.Stat(filepath.Join(wsDir, "04-type-safety", "TypeSafety", "Syntax.proof-forest.json")); err != nil {
		t.Fatalf("expected Syntax.proof-forest.json preserved untouched: %v", err)
	}
	progScBytes, err := os.ReadFile(filepath.Join(wsDir, "04-type-safety", "TypeSafety", "Progress.proof-forest.json"))
	if err != nil || !strings.Contains(string(progScBytes), "progress_verified") {
		t.Fatalf("expected Progress.proof-forest.json to store migrated offset 'progress_verified', got %s (err=%v)", string(progScBytes), err)
	}
}

func TestScopeAwareHoistingUnicodeTreeIDsAndCanceledMutateSafety(t *testing.T) {
	// 1. Transitive `def` + `inductive` hoisting when connecting a downstream lemma in the same scope
	defDepSrc := `theorem main_goal : 2 = 2 := by
  sorry

inductive Tag where
  | zero

def magicVal (t : Tag) : Nat :=
  match t with
  | Tag.zero => 2

theorem step₁ : magicVal Tag.zero = 2 := by
  rfl
`
	fDef := mustElaborateLeanForTest(t, "DefHoist.lean", defDepSrc, nil)
	if len(fDef.Trees) != 2 || fDef.Trees[1].ID != "tree_step₁" {
		t.Fatalf("expected Unicode tree ID 'tree_step₁', got trees=%+v", fDef.Trees)
	}
	hoistedRes, err := mutateLeanForTest(lean.MutateRequest{
		Filename:   "DefHoist.lean",
		Source:     fDef.Source,
		SourceHash: fDef.SourceHash,
		Operation:  "connect_lemma",
		DeclName:   "step₁",
		NodeID:     "tree_main_goal_r",
	}, nil)
	if err != nil {
		t.Fatalf("expected transitive def+inductive hoisting to succeed, got error: %v", err)
	}
	for _, d := range hoistedRes.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected error after hoisting def+inductive+lemma: %+v\nsource:\n%s", d, hoistedRes.Forest.Source)
		}
	}
	if hoistedRes.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals after connecting step₁, got %d\nsource:\n%s", hoistedRes.Forest.Stats.OpenGoals, hoistedRes.Forest.Source)
	}
	if len(hoistedRes.Forest.LemmaLinks) != 1 || hoistedRes.Forest.LemmaLinks[0].FromTreeID != "tree_step₁" {
		t.Fatalf("expected LemmaLink from tree_step₁ -> tree_main_goal, got %+v", hoistedRes.Forest.LemmaLinks)
	}

	// 2. Cross-namespace hoisting is rejected cleanly rather than ripping lines out of `namespace Inner`
	crossNsSrc := `theorem outer_goal : True := by
  sorry

namespace Inner
theorem inner_lem : True := by
  trivial
end Inner
`
	fNs := mustElaborateLeanForTest(t, "CrossNs.lean", crossNsSrc, nil)
	_, nsErr := mutateLeanForTest(lean.MutateRequest{
		Filename:   "CrossNs.lean",
		Source:     fNs.Source,
		SourceHash: fNs.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_outer_goal_r",
		Tactic:     "exact Inner.inner_lem",
	}, nil)
	if nsErr == nil || !strings.Contains(nsErr.Error(), "namespace/section boundary") {
		t.Fatalf("expected cross-namespace hoist rejection, got err=%v", nsErr)
	}

	// 2b. Same short lemma name in a later namespace (`B.lem`) must never shadow `A.lem` already above `A.goal`
	shadowNsSrc := `namespace A
theorem lem : True := by
  trivial

theorem goal : True := by
  sorry
end A

namespace B
theorem lem : True := by
  trivial
end B
`
	fShadowNs := mustElaborateLeanForTest(t, "ShadowNs.lean", shadowNsSrc, nil)
	shadowRes, sErr := mutateLeanForTest(lean.MutateRequest{
		Filename:   "ShadowNs.lean",
		Source:     fShadowNs.Source,
		SourceHash: fShadowNs.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_goal_r",
		Tactic:     "exact lem",
	}, nil)
	if sErr != nil {
		t.Fatalf("expected `exact lem` inside namespace A to resolve A.lem without cross-namespace collision, got: %v", sErr)
	}
	if shadowRes.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals in ShadowNs.lean, got %d\nsource:\n%s", shadowRes.Forest.Stats.OpenGoals, shadowRes.Forest.Source)
	}

	// 2c. Kernel command-graph hoisting preserves `/-- ... -/` docstrings, `structure` constructor/field deps,
	//     and intermediate user `notation` commands without leaving orphaned docstrings behind!
	docStructNotSrc := `theorem top_target : 7 = 7 := by
  sorry

/-- Boxed natural number wrapper. -/
structure WrapNat where
  val : Nat

notation "⟦" n "⟧" => WrapNat.val (WrapNat.mk n)

/-- Identity via wrapped notation. -/
theorem wrap_seven : ⟦7⟧ = 7 := by
  rfl
`
	fDocStruct := mustElaborateLeanForTest(t, "DocStructNot.lean", docStructNotSrc, nil)
	docStructRes, dsErr := mutateLeanForTest(lean.MutateRequest{
		Filename:   "DocStructNot.lean",
		Source:     fDocStruct.Source,
		SourceHash: fDocStruct.SourceHash,
		Operation:  "connect_lemma",
		DeclName:   "wrap_seven",
		NodeID:     "tree_top_target_r",
	}, nil)
	if dsErr != nil {
		t.Fatalf("expected docstring+structure+notation hoisting to succeed, got: %v", dsErr)
	}
	for _, d := range docStructRes.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after hoisting docstring+structure+notation: %+v\nsource:\n%s", d, docStructRes.Forest.Source)
		}
	}
	if docStructRes.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals in DocStructNot.lean, got %d\nsource:\n%s", docStructRes.Forest.Stats.OpenGoals, docStructRes.Forest.Source)
	}
	if strings.Index(docStructRes.Forest.Source, "/-- Boxed natural number wrapper. -/") > strings.Index(docStructRes.Forest.Source, "structure WrapNat") ||
		strings.Index(docStructRes.Forest.Source, "/-- Identity via wrapped notation. -/") > strings.Index(docStructRes.Forest.Source, "theorem wrap_seven") ||
		strings.Index(docStructRes.Forest.Source, "theorem wrap_seven") > strings.Index(docStructRes.Forest.Source, "theorem top_target") {
		t.Fatalf("expected docstrings, WrapNat, notation, and wrap_seven hoisted intact above top_target, got:\n%s", docStructRes.Forest.Source)
	}

	// 2d. Intervening `variable` command between consumer and helper acts as a scope barrier
	varBarrierSrc := `section S
theorem before_var : True := by
  sorry

variable (Q : Prop)

theorem after_var : Q → True := by
  intro _
  trivial
end S
`
	fVarBarrier := mustElaborateLeanForTest(t, "VarBarrier.lean", varBarrierSrc, nil)
	_, vbErr := mutateLeanForTest(lean.MutateRequest{
		Filename:   "VarBarrier.lean",
		Source:     fVarBarrier.Source,
		SourceHash: fVarBarrier.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_before_var_r",
		Tactic:     "exact after_var True.intro",
	}, nil)
	if vbErr == nil || !strings.Contains(vbErr.Error(), "boundary") {
		t.Fatalf("expected intervening variable scope barrier rejection, got err=%v", vbErr)
	}

	// 2e. Kernel extractor populates `QualifiedName` (`bar` vs `Ns.bar`) for disambiguating namespaced trees
	qualSrc := "theorem bar : True := by\n  trivial\n\nnamespace Ns\ntheorem bar : True := by\n  sorry\nend Ns\n"
	fQual := mustElaborateLeanForTest(t, "QualNames.lean", qualSrc, nil)
	if len(fQual.Trees) != 2 {
		t.Fatalf("expected 2 trees in QualNames.lean, got %d", len(fQual.Trees))
	}
	if fQual.Trees[0].Name != "bar" || fQual.Trees[0].QualifiedName != "bar" {
		t.Fatalf("expected top-level tree Name=bar QualifiedName=bar, got %+v", fQual.Trees[0])
	}
	if fQual.Trees[1].Name != "bar" || fQual.Trees[1].QualifiedName != "Ns.bar" {
		t.Fatalf("expected namespaced tree Name=bar QualifiedName=Ns.bar, got %+v", fQual.Trees[1])
	}

	// 3. Canceled request context on POST /api/mutate must never persist mutated source onto disk
	wsDir := t.TempDir()
	mux := newTestServer(t, wsDir)
	origSrc := "theorem keep_open : True := by\n  sorry\n"
	recSave := httptest.NewRecorder()
	mux.ServeHTTP(recSave, newJSONReq(t, http.MethodPut, "/api/workspaces/01-logic/files", map[string]any{
		"files": []map[string]any{{
			"path":   "CancelCheck.lean",
			"source": origSrc,
		}},
		"activeFile": "CancelCheck.lean",
		"elaborate":  true,
		"setActive":  true,
	}))
	if recSave.Code != http.StatusOK {
		t.Fatalf("save CancelCheck.lean failed: %d %s", recSave.Code, recSave.Body.String())
	}

	ctx, cancel := context.WithCancel(context.Background())
	cancel() // Simulate client timeout / disconnect before server persistence
	mutReq := newJSONReq(t, http.MethodPost, "/api/mutate", lean.MutateRequest{
		WorkspaceID: "01-logic",
		Filename:    "CancelCheck.lean",
		Source:      origSrc,
		SourceHash:  lean.ComputeSourceHash(origSrc),
		Operation:   "apply_tactic",
		NodeID:      "tree_keep_open_r",
		Tactic:      "trivial",
	}).WithContext(ctx)
	recCanceled := httptest.NewRecorder()
	mux.ServeHTTP(recCanceled, mutReq)

	onDisk, rErr := os.ReadFile(filepath.Join(wsDir, "01-logic", "CancelCheck.lean"))
	if rErr != nil {
		t.Fatalf("read CancelCheck.lean: %v", rErr)
	}
	if !strings.Contains(string(onDisk), "sorry") {
		t.Fatalf("expected canceled mutate request not to overwrite CancelCheck.lean on disk, got:\n%s", string(onDisk))
	}
}
