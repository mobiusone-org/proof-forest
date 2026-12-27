// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"archive/zip"
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

func TestWorkspaceStoreMultiKernelPathsTraversalAndBatchAtomicity(t *testing.T) {
	wsDir := t.TempDir()
	_, mux := newTestServer(t, wsDir)

	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newJSONReq(t, http.MethodPost, "/api/workspaces", map[string]string{"title": "Algebra Study"}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("POST /api/workspaces status=%d body=%s", recCreate.Code, recCreate.Body.String())
	}

	// 1. Multi-kernel `.v` file path is preserved as `Logic/RocqDemo.v` (never `RocqDemo.v.lean`)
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

	// 2. Reject path traversal with 400 (not 500) and reject moving a folder inside itself without leaving orphans
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/algebra-study/files", map[string]any{
		"files": []map[string]any{{
			"path":   "Algebra/Monoid.lean",
			"source": "theorem id_refl (x : Nat) : x = x := rfl\n",
		}},
	}))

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

	// 3. Built-in sample `04-type-safety` is read-only even in AUTH_MODE=none until forked;
	//    fork it, then verify batch path-traversal rejection and untouched sibling sidecar preservation.
	recDirectSysPut := httptest.NewRecorder()
	mux.ServeHTTP(recDirectSysPut, newJSONReq(t, http.MethodPut, "/api/workspaces/04-type-safety/files", map[string]any{
		"files": []map[string]any{{
			"path":   "TypeSafety/Syntax.lean",
			"source": "theorem blocked : True := trivial\n",
		}},
	}))
	if recDirectSysPut.Code != http.StatusForbidden {
		t.Fatalf("expected 403 Forbidden writing directly to built-in sample 04-type-safety in AUTH_MODE=none, got %d", recDirectSysPut.Code)
	}

	recForkTS := httptest.NewRecorder()
	mux.ServeHTTP(recForkTS, newJSONReq(t, http.MethodPost, "/api/workspaces/04-type-safety/fork", map[string]any{}))
	if recForkTS.Code != http.StatusCreated {
		t.Fatalf("POST /api/workspaces/04-type-safety/fork failed: %d %s", recForkTS.Code, recForkTS.Body.String())
	}
	var forkedTS WorkspaceSnapshot
	if err := json.Unmarshal(recForkTS.Body.Bytes(), &forkedTS); err != nil || !forkedTS.CanWrite {
		t.Fatalf("expected writable forked workspace, got canWrite=%v err=%v", forkedTS.CanWrite, err)
	}
	tsID := forkedTS.ID

	origProgress, err := os.ReadFile(filepath.Join(wsDir, tsID, "TypeSafety", "Progress.lean"))
	if err != nil {
		t.Fatalf("read Progress.lean: %v", err)
	}
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/"+tsID+"/files", map[string]any{
		"files": []map[string]any{{
			"path":   "TypeSafety/Syntax.lean",
			"source": "theorem skk_type : True := trivial\n",
			"layout": &prover.SidecarLayout{
				Version:     1,
				TreeOffsets: map[string]prover.Vec2{"skk_type": {X: 120, Y: -60}},
			},
			"updateLayout": true,
		}},
	}))

	recInvalid := httptest.NewRecorder()
	mux.ServeHTTP(recInvalid, newJSONReq(t, http.MethodPut, "/api/workspaces/"+tsID+"/files", map[string]any{
		"files": []map[string]any{
			{"path": "TypeSafety/Progress.lean", "source": "-- overwritten\n"},
			{"path": "../escape.lean", "source": "theorem bad : True := by trivial\n"},
		},
		"elaborate": false,
	}))
	if recInvalid.Code != http.StatusBadRequest {
		t.Fatalf("expected 400 Bad Request on invalid path in batch, got %d", recInvalid.Code)
	}
	diskProgressAfterReject, err := os.ReadFile(filepath.Join(wsDir, tsID, "TypeSafety", "Progress.lean"))
	if err != nil || !bytes.Equal(diskProgressAfterReject, origProgress) {
		t.Fatalf("expected Progress.lean on disk untouched after rejected batch")
	}

	recBatch := httptest.NewRecorder()
	mux.ServeHTTP(recBatch, newJSONReq(t, http.MethodPut, "/api/workspaces/"+tsID+"/files", map[string]any{
		"activeFile": "TypeSafety/Preservation.lean",
		"elaborate":  true,
		"files": []map[string]any{
			{
				"path":         "TypeSafety/Progress.lean",
				"source":       "import TypeSafety.Syntax\ntheorem progress_verified : True := trivial\n",
				"updateLayout": true,
				"layout": &prover.SidecarLayout{
					Version:     1,
					TreeOffsets: map[string]prover.Vec2{"progress_verified": {X: 260, Y: -140}},
				},
			},
			{
				"path":         "TypeSafety/Preservation.lean",
				"source":       "import TypeSafety.Progress\ntheorem pres_ok : True := progress_verified\n",
				"updateLayout": false,
			},
		},
	}))
	if recBatch.Code != http.StatusOK {
		t.Fatalf("PUT /api/workspaces/%s/files failed: %d %s", tsID, recBatch.Code, recBatch.Body.String())
	}
	if _, err := os.Stat(filepath.Join(wsDir, tsID, "TypeSafety", "Syntax.proof-forest.json")); err != nil {
		t.Fatalf("expected Syntax.proof-forest.json preserved untouched: %v", err)
	}
	progScBytes, err := os.ReadFile(filepath.Join(wsDir, tsID, "TypeSafety", "Progress.proof-forest.json"))
	if err != nil || !strings.Contains(string(progScBytes), "progress_verified") {
		t.Fatalf("expected Progress.proof-forest.json to store migrated offset 'progress_verified', got %s (err=%v)", string(progScBytes), err)
	}
}

func TestWorkspaceCycleDiagnosticsAndZipRoundTrip(t *testing.T) {
	wsDir := t.TempDir()
	_, mux := newTestServer(t, wsDir)

	recFork := httptest.NewRecorder()
	mux.ServeHTTP(recFork, newJSONReq(t, http.MethodPost, "/api/workspaces/04-type-safety/fork", map[string]any{}))
	if recFork.Code != http.StatusCreated {
		t.Fatalf("fork 04-type-safety failed: %d %s", recFork.Code, recFork.Body.String())
	}
	var forked WorkspaceSnapshot
	_ = json.Unmarshal(recFork.Body.Bytes(), &forked)
	tsID := forked.ID

	// 1. Saved multi-file workspace sources on disk are forwarded intact in `ElaborateInput.Files` to the adapter
	var capturedFiles map[string]string
	fileCheckSrv, fileCheckMux := newTestServer(t, wsDir, WithProverAdapter(funcAdapter(func(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
		capturedFiles = in.Files
		return syntheticForest(in.Filename, in.Source), nil
	})))
	_ = fileCheckSrv
	fileCheckMux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/"+tsID+"/files", map[string]any{
		"files": []map[string]any{
			{"path": "Cycle/B.lean", "source": "import Cycle.A\ntheorem tb (P : Prop) (hp : P) : P := by exact hp\n"},
			{"path": "Cycle/A.lean", "source": "import Cycle.B\ntheorem ta (P : Prop) (hp : P) : P := by exact hp\n"},
		},
	}))
	recCycle := httptest.NewRecorder()
	fileCheckMux.ServeHTTP(recCycle, newJSONReq(t, http.MethodPost, "/api/elaborate", map[string]any{
		"workspaceId": tsID,
		"filename":    "Cycle/A.lean",
		"source":      "import Cycle.B\ntheorem ta (P : Prop) (hp : P) : P := by exact hp\n",
	}))
	var cycleForest prover.ProofForest
	_ = json.Unmarshal(recCycle.Body.Bytes(), &cycleForest)
	if !strings.Contains(capturedFiles["Cycle/B.lean"], "import Cycle.A") || !strings.Contains(capturedFiles["Cycle/A.lean"], "import Cycle.B") {
		t.Fatalf("expected on-disk workspace files forwarded to prover adapter, got %+v", capturedFiles)
	}

	// 2. ZIP Export & Import round-trip (`sidecar` and `embedded`) + Zip-Slip rejection
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodDelete, "/api/workspaces/"+tsID+"/file?path=Cycle", nil))
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/"+tsID+"/files", map[string]any{
		"files": []map[string]any{{
			"path":   "TypeSafety/Preservation.lean",
			"source": "theorem preservation : True := trivial\n",
			"layout": &prover.SidecarLayout{
				Version:     1,
				TreeOffsets: map[string]prover.Vec2{"preservation": {X: 410, Y: -220}},
				Notes: []prover.BoardNote{{
					ID:           "note_zip_1",
					Body:         "Preserved across ZIP round-trip",
					Color:        "amber",
					AnchorNodeID: "tree_preservation_r",
					OffsetX:      180,
					OffsetY:      -32,
					X:            590,
					Y:            -252,
				}},
			},
			"updateLayout": true,
		}},
	}))

	for _, mode := range []string{"sidecar", "embedded"} {
		recZip := httptest.NewRecorder()
		mux.ServeHTTP(recZip, newLoopbackReq(http.MethodGet, "/api/workspaces/"+tsID+"/export-zip?mode="+mode, nil, ""))
		if recZip.Code != http.StatusOK || recZip.Body.Len() == 0 {
			t.Fatalf("export-zip (%s) failed: code=%d", mode, recZip.Code)
		}

		reqImp := newLoopbackReq(http.MethodPost, "/api/workspaces/import?title=reimported-"+mode, bytes.NewReader(recZip.Body.Bytes()), "application/zip")
		recImp := httptest.NewRecorder()
		mux.ServeHTTP(recImp, reqImp)
		if recImp.Code != http.StatusCreated {
			t.Fatalf("import-zip (%s) failed: code=%d body=%s", mode, recImp.Code, recImp.Body.String())
		}
		var imported WorkspaceSnapshot
		_ = json.Unmarshal(recImp.Body.Bytes(), &imported)
		var gotMain *WorkspaceFileEntry
		for i := range imported.Files {
			if imported.Files[i].Path == "TypeSafety/Preservation.lean" {
				gotMain = &imported.Files[i]
			}
		}
		if gotMain == nil || gotMain.Layout == nil || gotMain.Layout.TreeOffsets["preservation"].X != 410 {
			t.Fatalf("layout mismatch after %s round-trip: %+v", mode, gotMain)
		}
		if len(gotMain.Layout.Notes) != 1 ||
			gotMain.Layout.Notes[0].AnchorNodeID != "tree_preservation_r" ||
			gotMain.Layout.Notes[0].OffsetX != 180 ||
			gotMain.Layout.Notes[0].OffsetY != -32 {
			t.Fatalf("note anchor mismatch after %s round-trip: %+v", mode, gotMain.Layout.Notes)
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

func TestPerWorkspaceLockingAndMetadataIndexConcurrency(t *testing.T) {
	rootFS, _ := fixtureAssetsFS(t)
	store, err := NewWorkspaceStore(rootFS, t.TempDir(), StoreConfig{})
	if err != nil {
		t.Fatalf("NewWorkspaceStore: %v", err)
	}

	ctx := context.Background()

	// Probing nonexistent IDs returns ErrWorkspaceNotFound cleanly
	for i := 0; i < 100; i++ {
		_, lErr := store.LoadWorkspace(ctx, fmt.Sprintf("nonexistent-probe-%d", i))
		if !errors.Is(lErr, ErrWorkspaceNotFound) {
			t.Fatalf("expected ErrWorkspaceNotFound for probe %d, got %v", i, lErr)
		}
	}

	const workers = 6
	var wg sync.WaitGroup
	errCh := make(chan error, workers*10)

	localPrincipal := Principal{
		UserID:        OwnerLocal,
		Authenticated: true,
		CanPersist:    true,
		CanExecute:    true,
	}

	// Concurrently create, save, list, read source map, update meta, and delete independent workspaces
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			title := fmt.Sprintf("Concurrent Lab %d", id)
			snap, cErr := store.CreateWorkspace(ctx, OwnerLocal, title)
			if cErr != nil {
				errCh <- fmt.Errorf("worker %d CreateWorkspace: %w", id, cErr)
				return
			}
			wsID := snap.ID

			for step := 0; step < 5; step++ {
				pathA := fmt.Sprintf("Mod%d/PartA.lean", step)
				pathB := fmt.Sprintf("Mod%d/PartB.lean", step)
				_, _, sErr := store.SaveFiles(ctx, wsID, []BatchFileUpdate{
					{Path: pathA, Source: fmt.Sprintf("theorem a_%d : True := by trivial\n", step), UpdateLayout: true},
					{Path: pathB, Source: fmt.Sprintf("theorem b_%d : True := by trivial\n", step), UpdateLayout: true},
				}, pathB, true)
				if sErr != nil {
					errCh <- fmt.Errorf("worker %d step %d SaveFiles: %w", id, step, sErr)
					return
				}

				if _, rErr := store.ReadSourceMap(ctx, wsID); rErr != nil {
					errCh <- fmt.Errorf("worker %d step %d ReadSourceMap: %w", id, step, rErr)
					return
				}

				if list, lErr := store.ListWorkspaces(ctx, localPrincipal); lErr != nil || len(list) == 0 {
					errCh <- fmt.Errorf("worker %d step %d ListWorkspaces: err=%v len=%d", id, step, lErr, len(list))
					return
				}
			}

			updSnap, uErr := store.UpdateWorkspaceMeta(ctx, wsID, fmt.Sprintf("Renamed Lab %d", id), "Mod4/PartA.lean", "")
			if uErr != nil {
				errCh <- fmt.Errorf("worker %d UpdateWorkspaceMeta: %w", id, uErr)
				return
			}
			if updSnap.Title != fmt.Sprintf("Renamed Lab %d", id) || updSnap.ActiveFile != "Mod4/PartA.lean" {
				errCh <- fmt.Errorf("worker %d unexpected updated meta: %+v", id, updSnap.WorkspaceMeta)
				return
			}

			if id%2 == 0 {
				if dErr := store.DeleteWorkspace(ctx, wsID); dErr != nil {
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

	finalList, err := store.ListWorkspaces(ctx, localPrincipal)
	if err != nil {
		t.Fatalf("final ListWorkspaces: %v", err)
	}
	if len(finalList) != 8 {
		t.Fatalf("expected 8 workspaces in in-memory index (5 templates + 3 surviving labs), got %d: %+v", len(finalList), finalList)
	}
}

func TestPerWorkspaceFileAndByteLimits(t *testing.T) {
	wsRoot := t.TempDir()
	_, mux := buildAuthTestStack(t, wsRoot, AuthConfig{
		Mode: AuthModeProxy,
	}, StoreConfig{SharedMode: true}, nil)

	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice@example.edu", map[string]string{
		"title": "Bounded Workspace",
	}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("create failed: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var created WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &created)

	mkBatch := func(prefix string, n int) []map[string]any {
		out := make([]map[string]any, 0, n)
		for i := 0; i < n; i++ {
			out = append(out, map[string]any{
				"path":   fmt.Sprintf("%s/F%03d.lean", prefix, i),
				"source": "theorem ok : True := trivial\n",
			})
		}
		return out
	}

	// 1. Save 200 files (plus initial Main.lean = 201 <= 250) -> 200 OK.
	recBatch1 := httptest.NewRecorder()
	mux.ServeHTTP(recBatch1, newProxyReq(t, http.MethodPut, "/api/workspaces/"+created.ID+"/files", "alice@example.edu", map[string]any{
		"files":     mkBatch("Part1", 200),
		"elaborate": false,
	}))
	if recBatch1.Code != http.StatusOK {
		t.Fatalf("expected 200 files batch to pass, got %d %s", recBatch1.Code, recBatch1.Body.String())
	}

	// 2. Save another 60 files (261 > 250) -> rejected with 413, leaving 201 files untouched on disk.
	recBatch2 := httptest.NewRecorder()
	mux.ServeHTTP(recBatch2, newProxyReq(t, http.MethodPut, "/api/workspaces/"+created.ID+"/files", "alice@example.edu", map[string]any{
		"files":     mkBatch("Part2", 60),
		"elaborate": false,
	}))
	if recBatch2.Code != http.StatusRequestEntityTooLarge {
		t.Fatalf("expected 413 Request Entity Too Large when exceeding 250 files, got %d (%s)", recBatch2.Code, recBatch2.Body.String())
	}
	if _, err := os.Stat(filepath.Join(wsRoot, created.ID, "Part2")); !os.IsNotExist(err) {
		t.Fatalf("expected rejected batch save not to write Part2 directory onto disk (err=%v)", err)
	}

	// 3. Merge import (`targetWorkspaceId`) exceeding 250 files -> rejected with 413 as well.
	impFiles := make([]map[string]string, 0, 60)
	for i := 0; i < 60; i++ {
		impFiles = append(impFiles, map[string]string{
			"path":    fmt.Sprintf("Imported/I%03d.lean", i),
			"content": "theorem ok : True := trivial\n",
		})
	}
	recMergeImp := httptest.NewRecorder()
	mux.ServeHTTP(recMergeImp, newProxyReq(t, http.MethodPost, "/api/workspaces/import", "alice@example.edu", map[string]any{
		"targetWorkspaceId": created.ID,
		"files":             impFiles,
	}))
	if recMergeImp.Code != http.StatusRequestEntityTooLarge {
		t.Fatalf("expected merge import >250 files to return 413, got %d (%s)", recMergeImp.Code, recMergeImp.Body.String())
	}

	// 4. Total workspace byte cap (32 MiB) across repeated saves is enforced pre-write.
	rootFS, _ := fixtureAssetsFS(t)
	store, err := NewWorkspaceStore(rootFS, t.TempDir(), StoreConfig{SharedMode: true})
	if err != nil {
		t.Fatalf("NewWorkspaceStore: %v", err)
	}
	byteWs, err := store.CreateWorkspace(context.Background(), "alice@example.edu", "Byte Cap Test")
	if err != nil {
		t.Fatalf("CreateWorkspace: %v", err)
	}
	sevenMiBComment := "-- " + strings.Repeat("x", 7<<20) + "\ntheorem big : True := trivial\n"
	for i := 0; i < 4; i++ {
		if _, _, sErr := store.SaveFiles(context.Background(), byteWs.ID, []BatchFileUpdate{{
			Path:   fmt.Sprintf("Chunk%d.lean", i),
			Source: sevenMiBComment,
		}}, "", false); sErr != nil {
			t.Fatalf("chunk %d (<= 28 MiB) unexpectedly failed: %v", i, sErr)
		}
	}
	if _, _, fifthErr := store.SaveFiles(context.Background(), byteWs.ID, []BatchFileUpdate{{
		Path:   "Chunk4.lean",
		Source: sevenMiBComment,
	}}, "", false); !errors.Is(fifthErr, ErrWorkspaceSizeLimit) {
		t.Fatalf("expected 5th 7 MiB chunk (~35 MiB > 32 MiB) to fail with ErrWorkspaceSizeLimit, got %v", fifthErr)
	}
}

func TestStoreSymlinkDefenseCollisionAtomicityZip413AndMultiLanguageSidecars(t *testing.T) {
	wsRoot := t.TempDir()
	outsideDir := t.TempDir()
	outsideSecret := filepath.Join(outsideDir, "Outside.lean")
	if err := os.WriteFile(outsideSecret, []byte("theorem secret : True := trivial\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	_, mux := newTestServer(t, wsRoot)

	recForkLogic := httptest.NewRecorder()
	mux.ServeHTTP(recForkLogic, newJSONReq(t, http.MethodPost, "/api/workspaces/01-logic/fork", map[string]any{}))
	if recForkLogic.Code != http.StatusCreated {
		t.Fatalf("fork 01-logic failed: %d %s", recForkLogic.Code, recForkLogic.Body.String())
	}
	var forkedLogic WorkspaceSnapshot
	_ = json.Unmarshal(recForkLogic.Body.Bytes(), &forkedLogic)
	logicID := forkedLogic.ID

	// 1. Intermediate directory symlink inside workspace is rejected before reading or writing
	if err := os.Symlink(outsideDir, filepath.Join(wsRoot, logicID, "LinkedSub")); err != nil {
		t.Fatalf("os.Symlink: %v", err)
	}
	recSym := httptest.NewRecorder()
	mux.ServeHTTP(recSym, newJSONReq(t, http.MethodPut, "/api/workspaces/"+logicID+"/files", map[string]any{
		"files": []map[string]any{{
			"path":   "LinkedSub/Outside.lean",
			"source": "-- attempted overwrite via intermediate dir symlink\n",
		}},
		"elaborate": false,
	}))
	if recSym.Code != http.StatusBadRequest {
		t.Fatalf("expected 400 rejecting intermediate directory symlink, got %d (%s)", recSym.Code, recSym.Body.String())
	}
	if strings.Contains(recSym.Body.String(), wsRoot) || strings.Contains(recSym.Body.String(), outsideDir) {
		t.Fatalf("error response leaked raw host filesystem path: %s", recSym.Body.String())
	}
	secretAfter, _ := os.ReadFile(outsideSecret)
	if string(secretAfter) != "theorem secret : True := trivial\n" {
		t.Fatalf("intermediate symlink target was modified: %q", string(secretAfter))
	}
	_ = os.Remove(filepath.Join(wsRoot, logicID, "LinkedSub"))

	// 2. Pre-validate file/directory collisions in SaveFiles BEFORE mutating disk
	origLogicPath := filepath.Join(wsRoot, logicID, "IntuitionisticLogic.lean")
	origLogicBytes, err := os.ReadFile(origLogicPath)
	if err != nil {
		t.Fatalf("read IntuitionisticLogic.lean: %v", err)
	}
	recCollide := httptest.NewRecorder()
	mux.ServeHTTP(recCollide, newJSONReq(t, http.MethodPut, "/api/workspaces/"+logicID+"/files", map[string]any{
		"files": []map[string]any{
			{"path": "IntuitionisticLogic.lean", "source": "-- should NOT be written when batch has collision\n"},
			{"path": "IntuitionisticLogic.lean/Child.lean", "source": "theorem bad : True := trivial\n"},
		},
		"elaborate": false,
	}))
	if recCollide.Code != http.StatusBadRequest {
		t.Fatalf("expected 400 on file/folder collision in batch, got %d (%s)", recCollide.Code, recCollide.Body.String())
	}
	if strings.Contains(recCollide.Body.String(), wsRoot) {
		t.Fatalf("collision error leaked host wsRoot path: %s", recCollide.Body.String())
	}
	afterCollideBytes, _ := os.ReadFile(origLogicPath)
	if !bytes.Equal(origLogicBytes, afterCollideBytes) {
		t.Fatalf("expected IntuitionisticLogic.lean untouched on disk when later batch item collides")
	}

	// 3. Oversized ZIP uploads (both raw > 32 MiB stream and < 32 MiB zip bomb expanding > 32 MiB) return HTTP 413
	rawOver32MiB := bytes.Repeat([]byte("Z"), maxZipTotalBytes+2048)
	recRawOver := httptest.NewRecorder()
	mux.ServeHTTP(recRawOver, newLoopbackReq(http.MethodPost, "/api/workspaces/import", bytes.NewReader(rawOver32MiB), "application/zip"))
	if recRawOver.Code != http.StatusRequestEntityTooLarge {
		t.Fatalf("expected 413 for >32 MiB raw ZIP stream, got %d (%s)", recRawOver.Code, recRawOver.Body.String())
	}

	var bombBuf bytes.Buffer
	zw := zip.NewWriter(&bombBuf)
	// Highly compressible 33 MiB payload (~35 KiB compressed)
	w, err := zw.Create("Bomb.lean")
	if err != nil {
		t.Fatal(err)
	}
	chunk := bytes.Repeat([]byte("-- aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n"), 1024)
	for written := 0; written <= maxZipTotalBytes+4096; written += len(chunk) {
		if _, wErr := w.Write(chunk); wErr != nil {
			t.Fatal(wErr)
		}
	}
	if err := zw.Close(); err != nil {
		t.Fatal(err)
	}
	if bombBuf.Len() >= maxZipTotalBytes {
		t.Fatalf("expected compressed zip bomb < 32 MiB, got %d", bombBuf.Len())
	}
	recBomb := httptest.NewRecorder()
	mux.ServeHTTP(recBomb, newLoopbackReq(http.MethodPost, "/api/workspaces/import", bytes.NewReader(bombBuf.Bytes()), "application/zip"))
	if recBomb.Code != http.StatusRequestEntityTooLarge {
		t.Fatalf("expected 413 for uncompressed >32 MiB zip bomb, got %d (%s)", recBomb.Code, recBomb.Body.String())
	}

	// 4. `.lean` and `.v` sharing the same stem (`Dual/Shared.lean` + `Dual/Shared.v`) keep independent sidecar layouts
	leanLayout := &prover.SidecarLayout{
		Version: 1,
		Title:   "Lean Layout",
		Notes:   []prover.BoardNote{{ID: "nl", Body: "Lean note", Color: "mint"}},
	}
	rocqLayout := &prover.SidecarLayout{
		Version: 1,
		Title:   "Rocq Layout",
		Notes:   []prover.BoardNote{{ID: "nr", Body: "Rocq note", Color: "sky"}},
	}

	// Save `Dual/Shared.lean` first (creates canonical `Shared.proof-forest.json`), then add `Dual/Shared.v`
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/"+logicID+"/files", map[string]any{
		"files": []map[string]any{{
			"path":         "Dual/Shared.lean",
			"source":       "theorem dual_lean : True := trivial\n",
			"layout":       leanLayout,
			"updateLayout": true,
		}},
		"elaborate": false,
	}))
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/"+logicID+"/files", map[string]any{
		"files": []map[string]any{{
			"path":         "Dual/Shared.v",
			"source":       "Theorem dual_rocq : True. Proof. exact I. Qed.\n",
			"layout":       rocqLayout,
			"updateLayout": true,
		}},
		"elaborate": false,
	}))

	recLoad := httptest.NewRecorder()
	mux.ServeHTTP(recLoad, newLoopbackReq(http.MethodGet, "/api/workspaces/"+logicID, nil, ""))
	if recLoad.Code != http.StatusOK {
		t.Fatalf("load %s failed: %d", logicID, recLoad.Code)
	}
	var snap WorkspaceSnapshot
	if err := json.Unmarshal(recLoad.Body.Bytes(), &snap); err != nil {
		t.Fatal(err)
	}
	var gotLeanTitle, gotRocqTitle string
	for _, f := range snap.Files {
		if f.Path == "Dual/Shared.lean" && f.Layout != nil {
			gotLeanTitle = f.Layout.Title
		}
		if f.Path == "Dual/Shared.v" && f.Layout != nil {
			gotRocqTitle = f.Layout.Title
		}
	}
	if gotLeanTitle != "Lean Layout" || gotRocqTitle != "Rocq Layout" {
		t.Fatalf("expected distinct layouts for Dual/Shared.lean (%q) and Dual/Shared.v (%q)", gotLeanTitle, gotRocqTitle)
	}
}
