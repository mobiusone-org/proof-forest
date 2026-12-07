package server

import (
	"archive/zip"
	"bytes"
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

	"proof-forest/internal/lean"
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

	// 3. Reject batch containing an invalid traversal path before modifying any file on disk,
	//    and preserve untouched sibling sidecars during valid multi-file batch updates.
	origProgress, err := os.ReadFile(filepath.Join(wsDir, "04-type-safety", "TypeSafety", "Progress.lean"))
	if err != nil {
		t.Fatalf("read Progress.lean: %v", err)
	}
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/04-type-safety/files", map[string]any{
		"files": []map[string]any{{
			"path":   "TypeSafety/Syntax.lean",
			"source": "theorem skk_type : True := trivial\n",
			"layout": &lean.SidecarLayout{
				Version:     1,
				TreeOffsets: map[string]lean.Vec2{"skk_type": {X: 120, Y: -60}},
			},
			"updateLayout": true,
		}},
	}))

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
	if err != nil || !bytes.Equal(diskProgressAfterReject, origProgress) {
		t.Fatalf("expected Progress.lean on disk untouched after rejected batch")
	}

	recBatch := httptest.NewRecorder()
	mux.ServeHTTP(recBatch, newJSONReq(t, http.MethodPut, "/api/workspaces/04-type-safety/files", map[string]any{
		"activeFile": "TypeSafety/Preservation.lean",
		"elaborate":  true,
		"files": []map[string]any{
			{
				"path":         "TypeSafety/Progress.lean",
				"source":       "import TypeSafety.Syntax\ntheorem progress_verified : True := trivial\n",
				"updateLayout": true,
				"layout": &lean.SidecarLayout{
					Version:     1,
					TreeOffsets: map[string]lean.Vec2{"progress_verified": {X: 260, Y: -140}},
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
		t.Fatalf("PUT /api/workspaces/04-type-safety/files failed: %d %s", recBatch.Code, recBatch.Body.String())
	}
	if _, err := os.Stat(filepath.Join(wsDir, "04-type-safety", "TypeSafety", "Syntax.proof-forest.json")); err != nil {
		t.Fatalf("expected Syntax.proof-forest.json preserved untouched: %v", err)
	}
	progScBytes, err := os.ReadFile(filepath.Join(wsDir, "04-type-safety", "TypeSafety", "Progress.proof-forest.json"))
	if err != nil || !strings.Contains(string(progScBytes), "progress_verified") {
		t.Fatalf("expected Progress.proof-forest.json to store migrated offset 'progress_verified', got %s (err=%v)", string(progScBytes), err)
	}
}

func TestWorkspaceCycleDiagnosticsAndZipRoundTrip(t *testing.T) {
	wsDir := t.TempDir()
	_, mux := newTestServer(t, wsDir)

	// 1. Circular workspace imports on disk emit a clean cycle diagnostic without calling the kernel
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

	// 2. ZIP Export & Import round-trip (`sidecar` and `embedded`) + Zip-Slip rejection
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodDelete, "/api/workspaces/04-type-safety/file?path=Cycle", nil))
	mux.ServeHTTP(httptest.NewRecorder(), newJSONReq(t, http.MethodPut, "/api/workspaces/04-type-safety/files", map[string]any{
		"files": []map[string]any{{
			"path":   "TypeSafety/Preservation.lean",
			"source": "theorem preservation : True := trivial\n",
			"layout": &lean.SidecarLayout{
				Version:     1,
				TreeOffsets: map[string]lean.Vec2{"preservation": {X: 410, Y: -220}},
				Notes: []lean.BoardNote{{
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

	// Probing nonexistent IDs returns ErrWorkspaceNotFound cleanly
	for i := 0; i < 100; i++ {
		_, lErr := store.LoadWorkspace(fmt.Sprintf("nonexistent-probe-%d", i))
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
			snap, cErr := store.CreateWorkspace(OwnerLocal, title, "")
			if cErr != nil {
				errCh <- fmt.Errorf("worker %d CreateWorkspace: %w", id, cErr)
				return
			}
			wsID := snap.ID

			for step := 0; step < 5; step++ {
				pathA := fmt.Sprintf("Mod%d/PartA.lean", step)
				pathB := fmt.Sprintf("Mod%d/PartB.lean", step)
				_, _, sErr := store.SaveFiles(wsID, []BatchFileUpdate{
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

				if list, lErr := store.ListWorkspaces(localPrincipal); lErr != nil || len(list) == 0 {
					errCh <- fmt.Errorf("worker %d step %d ListWorkspaces: err=%v len=%d", id, step, lErr, len(list))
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

	finalList, err := store.ListWorkspaces(localPrincipal)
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
	byteWs, err := store.CreateWorkspace("alice@example.edu", "Byte Cap Test", "")
	if err != nil {
		t.Fatalf("CreateWorkspace: %v", err)
	}
	sevenMiBComment := "-- " + strings.Repeat("x", 7<<20) + "\ntheorem big : True := trivial\n"
	for i := 0; i < 4; i++ {
		if _, _, sErr := store.SaveFiles(byteWs.ID, []BatchFileUpdate{{
			Path:   fmt.Sprintf("Chunk%d.lean", i),
			Source: sevenMiBComment,
		}}, "", false); sErr != nil {
			t.Fatalf("chunk %d (<= 28 MiB) unexpectedly failed: %v", i, sErr)
		}
	}
	if _, _, fifthErr := store.SaveFiles(byteWs.ID, []BatchFileUpdate{{
		Path:   "Chunk4.lean",
		Source: sevenMiBComment,
	}}, "", false); !errors.Is(fifthErr, ErrWorkspaceSizeLimit) {
		t.Fatalf("expected 5th 7 MiB chunk (~35 MiB > 32 MiB) to fail with ErrWorkspaceSizeLimit, got %v", fifthErr)
	}
}
