// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package main

import (
	"bytes"
	"context"
	"encoding/json"
	"io/fs"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/mobiusone-org/proof-forest/examples"
	"github.com/mobiusone-org/proof-forest/internal/lean"
	"github.com/mobiusone-org/proof-forest/internal/prover"
	"github.com/mobiusone-org/proof-forest/internal/server"
	"github.com/mobiusone-org/proof-forest/web"
)

type combinedRootFS struct{}

func (combinedRootFS) Open(name string) (fs.File, error) {
	if !fs.ValidPath(name) {
		return nil, &fs.PathError{Op: "open", Path: name, Err: fs.ErrInvalid}
	}
	switch {
	case strings.HasPrefix(name, "web/"):
		return web.FS().Open(strings.TrimPrefix(name, "web/"))
	case strings.HasPrefix(name, "examples/"):
		return examples.FS().Open(strings.TrimPrefix(name, "examples/"))
	default:
		return nil, &fs.PathError{Op: "open", Path: name, Err: fs.ErrNotExist}
	}
}

var embeddedAssets fs.FS = combinedRootFS{}

type stubAdapter struct{}

func (stubAdapter) Info(_ context.Context) prover.WorkerInfoResponse {
	return prover.WorkerInfoResponse{
		OK:              true,
		ProtocolVersion: prover.ProtocolVersion,
		WorkerActive:    true,
		WorkerSlots:     1,
		EngineMode:      "lean4-proof-only",
		LeanMode:        "proof-only",
		Environment: prover.EnvironmentInfo{
			ID:              "lean4-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyProofOnly,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
	}
}

func (stubAdapter) Elaborate(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
	return &prover.ProofForest{
		EngineMode: "lean4-proof-only",
		Filename:   in.Filename,
		Source:     in.Source,
		SourceHash: prover.ComputeSourceHash(in.Source),
	}, nil
}

func (stubAdapter) Mutate(_ context.Context, _ prover.DispatchContext, _ prover.MutateInput) (*prover.MutateResponse, error) {
	return nil, prover.ErrMutateUnsupported
}

func mountEmbeddedServer(t *testing.T, wsDir string, opts ...server.ServerOption) (*server.Server, *http.ServeMux) {
	t.Helper()
	reg := prover.NewRegistry()
	reg.RegisterLocalAdapter(lean.NewLocalAdapter())
	allOpts := append([]server.ServerOption{server.WithProverRegistry(reg)}, opts...)
	srv, err := server.NewWithWorkspaces(examples.FS(), wsDir, allOpts...)
	if err != nil {
		t.Fatalf("NewWithWorkspaces failed: %v", err)
	}
	t.Cleanup(func() {
		_ = srv.Shutdown(context.Background())
	})
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, web.FS())
	return srv, mux
}

func requireLocalLeanKernel(t *testing.T) {
	t.Helper()
	if !lean.DetectLocalLeanToolchain().LeanDetected {
		t.Skip("skipping real Lean 4 kernel integration test: local lean toolchain not available in PATH")
	}
}

func newAppJSONReq(t *testing.T, method, target, host, proxyUser string, payload any) *http.Request {
	t.Helper()
	var body *bytes.Reader
	if payload != nil {
		b, err := json.Marshal(payload)
		if err != nil {
			t.Fatalf("json.Marshal: %v", err)
		}
		body = bytes.NewReader(b)
	} else {
		body = bytes.NewReader(nil)
	}
	req := httptest.NewRequest(method, target, body)
	req.Host = host
	if payload != nil {
		req.Header.Set("Content-Type", "application/json")
	}
	if proxyUser != "" || host != "127.0.0.1:8420" {
		req.RemoteAddr = "127.0.0.1:44100"
		req.Header.Set("X-Forwarded-Proto", "https")
	}
	if proxyUser != "" {
		req.Header.Set("X-Forwarded-User", proxyUser)
	}
	return req
}

func mustDecodeJSON(t *testing.T, rec *httptest.ResponseRecorder, wantCode int, dst any) {
	t.Helper()
	if rec.Code != wantCode {
		t.Fatalf("expected HTTP %d, got %d: %s", wantCode, rec.Code, rec.Body.String())
	}
	if err := json.Unmarshal(rec.Body.Bytes(), dst); err != nil {
		t.Fatalf("json.Unmarshal failed: %v (body=%s)", err, rec.Body.String())
	}
}

func TestEmbeddedAssetsAndSeededWorkspaces(t *testing.T) {
	_, mux := mountEmbeddedServer(t, t.TempDir())

	// 1. Verify embedded web assets exist, serve ETag/CSP cleanly, and `web/index.html` contains zero inline `<script>` tags
	scriptTagRe := regexp.MustCompile(`(?i)<script\b[^>]*>`)
	for _, path := range []string{
		"/", "/styles.css", "/js/theme-init.js", "/js/app.js", "/js/api.js", "/js/extension.js", "/js/history.js",
		"/js/editor.js", "/js/code-minimap.js", "/js/ide.js", "/js/workspace.js", "/js/git.js", "/js/tutorial.js", "/js/math.js",
		"/js/rtree.js", "/js/layout.js", "/js/renderer.js",
	} {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newAppJSONReq(t, http.MethodGet, path, "127.0.0.1:8420", "", nil))
		if rec.Code != http.StatusOK || rec.Body.Len() == 0 {
			t.Fatalf("GET %s failed: status=%d len=%d", path, rec.Code, rec.Body.Len())
		}
		if rec.Header().Get("ETag") == "" {
			t.Fatalf("GET %s expected non-empty ETag", path)
		}
		if path == "/" {
			for _, tag := range scriptTagRe.FindAllString(rec.Body.String(), -1) {
				if !strings.Contains(strings.ToLower(tag), "src=") {
					t.Fatalf("found inline <script> tag without src= in web/index.html violating strict CSP: %s", tag)
				}
			}
		}
	}

	recEmbedGo := httptest.NewRecorder()
	mux.ServeHTTP(recEmbedGo, newAppJSONReq(t, http.MethodGet, "/embed.go", "127.0.0.1:8420", "", nil))
	if recEmbedGo.Code != http.StatusNotFound {
		t.Fatalf("expected GET /embed.go to return 404 Not Found, got %d", recEmbedGo.Code)
	}

	requireLocalLeanKernel(t)

	recStatus := httptest.NewRecorder()
	mux.ServeHTTP(recStatus, newAppJSONReq(t, http.MethodGet, "/api/status", "127.0.0.1:8420", "", nil))
	var st server.StatusResponse
	if err := json.Unmarshal(recStatus.Body.Bytes(), &st); err != nil {
		t.Fatalf("unmarshal /api/status: %v", err)
	}
	if st.EngineMode != "lean4-proof-only" || st.LeanMode != "proof-only" {
		t.Fatalf("expected default /api/status lean4-proof-only / proof-only, got %+v", st)
	}

	// 2. Verify all 5 seeded workspaces elaborate cleanly through the real Lean 4 kernel
	for _, wsID := range []string{"01-logic", "02-hoare", "03-compiler", "04-type-safety", "05-scale"} {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newAppJSONReq(t, http.MethodGet, "/api/workspaces/"+wsID, "127.0.0.1:8420", "", nil))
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
			_, php32Root := snap.Forest.FindNode("tree_php_3_2_cut_free_r")
			if php32Root == nil || php32Root.RawTactic != "cases p₀" || len(php32Root.PremiseIDs) != 2 {
				t.Fatalf("expected php_3_2_cut_free root RawTactic=\"cases p₀\" with 2 premises, got %+v", php32Root)
			}
			_, b0 := snap.Forest.FindNode(php32Root.PremiseIDs[0])
			_, b1 := snap.Forest.FindNode(php32Root.PremiseIDs[1])
			if b0 == nil || b1 == nil || b0.BranchLabel != "| hole0 h_0_0" || b1.BranchLabel != "| hole1 h_0_1" {
				t.Fatalf("expected php_3_2_cut_free branch labels '| hole0 h_0_0' / '| hole1 h_0_1', got %+v / %+v", b0, b1)
			}
			_, cutRoot := snap.Forest.FindNode("tree_php_4_3_via_cut_r")
			if cutRoot == nil || cutRoot.RawTactic != "cases p₃" || len(cutRoot.LemmaRefs) != 0 {
				t.Fatalf("expected php_4_3_via_cut root RawTactic=\"cases p₃\" with 0 leaked LemmaRefs, got %+v", cutRoot)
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
}

func TestMultiFileWorkspaceImportsRenamePlaygroundAndFork(t *testing.T) {
	requireLocalLeanKernel(t)
	// Part A: Local AUTH_MODE=none — built-in sample `04-type-safety` is virtual until forked onto disk;
	//         verify cross-file `import` resolution, `connect_lemma`, and cross-file rename on the forked workspace.
	wsDir := t.TempDir()
	_, localMux := mountEmbeddedServer(t, wsDir)

	if _, sysDirErr := os.Stat(filepath.Join(wsDir, "04-type-safety")); !os.IsNotExist(sysDirErr) {
		t.Fatalf("expected virtual system sample 04-type-safety not pre-materialized onto disk in AUTH_MODE=none (err=%v)", sysDirErr)
	}

	for _, modFile := range []string{"TypeSafety/Syntax.lean", "TypeSafety/Progress.lean"} {
		recMod := httptest.NewRecorder()
		localMux.ServeHTTP(recMod, newAppJSONReq(t, http.MethodGet, "/api/workspaces/04-type-safety?file="+modFile, "127.0.0.1:8420", "", nil))
		var subSnap server.WorkspaceSnapshot
		mustDecodeJSON(t, recMod, http.StatusOK, &subSnap)
		if subSnap.CanWrite {
			t.Fatalf("expected built-in sample 04-type-safety to report canWrite=false before fork")
		}
		if subSnap.Forest == nil || len(subSnap.Forest.Trees) < 2 {
			t.Fatalf("expected >=2 elaborated trees in %s, got %+v", modFile, subSnap.Forest)
		}
		for _, d := range subSnap.Forest.Diagnostics {
			if d.Severity == "error" {
				t.Fatalf("unexpected compiler error in %s: %+v", modFile, d)
			}
		}
	}

	recLocalFork := httptest.NewRecorder()
	localMux.ServeHTTP(recLocalFork, newAppJSONReq(t, http.MethodPost, "/api/workspaces/04-type-safety/fork", "127.0.0.1:8420", "", map[string]any{}))
	var localForkSnap server.WorkspaceSnapshot
	mustDecodeJSON(t, recLocalFork, http.StatusCreated, &localForkSnap)
	if !localForkSnap.CanWrite {
		t.Fatalf("expected forked workspace in AUTH_MODE=none to be writable")
	}
	localForkID := localForkSnap.ID

	recPres := httptest.NewRecorder()
	localMux.ServeHTTP(recPres, newAppJSONReq(t, http.MethodGet, "/api/workspaces/"+localForkID+"?file=TypeSafety/Preservation.lean", "127.0.0.1:8420", "", nil))
	var presSnap server.WorkspaceSnapshot
	mustDecodeJSON(t, recPres, http.StatusOK, &presSnap)
	if presSnap.Forest == nil || len(presSnap.Forest.Trees) != 3 {
		t.Fatalf("expected 3 elaborated trees in TypeSafety/Preservation.lean, got %+v", presSnap.Forest)
	}

	recConn := httptest.NewRecorder()
	localMux.ServeHTTP(recConn, newAppJSONReq(t, http.MethodPost, "/api/mutate", "127.0.0.1:8420", "", lean.MutateRequest{
		WorkspaceID: localForkID,
		Filename:    "TypeSafety/Preservation.lean",
		Source:      presSnap.Forest.Source,
		SourceHash:  presSnap.Forest.SourceHash,
		Operation:   "connect_lemma",
		DeclName:    "progress",
		NodeID:      "tree_type_safety_step_r_1",
	}))
	var connRes lean.MutateResponse
	mustDecodeJSON(t, recConn, http.StatusOK, &connRes)
	for _, d := range connRes.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after applying imported lemma: %+v", d)
		}
	}

	var progressSrc string
	for _, f := range presSnap.Files {
		if f.Path == "TypeSafety/Progress.lean" {
			progressSrc = f.Source
		}
	}
	renamedProgress := strings.Replace(progressSrc, "theorem progress ", "theorem progress_verified ", 1)
	updatedPreservation := strings.Replace(presSnap.Forest.Source, "  sorry", "  exact progress_verified ht", 1)

	recBatch := httptest.NewRecorder()
	localMux.ServeHTTP(recBatch, newAppJSONReq(t, http.MethodPut, "/api/workspaces/"+localForkID+"/files", "127.0.0.1:8420", "", map[string]any{
		"activeFile": "TypeSafety/Preservation.lean",
		"elaborate":  true,
		"files": []map[string]any{
			{"path": "TypeSafety/Progress.lean", "source": renamedProgress},
			{"path": "TypeSafety/Preservation.lean", "source": updatedPreservation},
		},
	}))
	var batchRes struct {
		Forest *lean.ProofForest `json:"forest"`
	}
	mustDecodeJSON(t, recBatch, http.StatusOK, &batchRes)
	if batchRes.Forest == nil || batchRes.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals after cross-file progress_verified rename, got %+v", batchRes.Forest)
	}

	// Part B: Shared proxy mode — stateless multi-file playground `workspaceFiles` overlay & authenticated fork
	sharedRoot := t.TempDir()
	auth, err := server.NewAuthenticator(server.AuthConfig{
		Mode:                  server.AuthModeProxy,
		AllowPublicPlayground: true,
	})
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}
	sharedSrv, sharedMux := mountEmbeddedServer(
		t,
		sharedRoot,
		server.WithAuthenticator(auth),
		server.WithStoreConfig(server.StoreConfig{SharedMode: true}),
	)
	sharedSrv.AddAllowedHosts("proof.example.edu")

	recGuestOpen := httptest.NewRecorder()
	sharedMux.ServeHTTP(recGuestOpen, newAppJSONReq(t, http.MethodGet, "/api/workspaces/04-type-safety?file=TypeSafety/Syntax.lean", "proof.example.edu", "", nil))
	var sysSnap server.WorkspaceSnapshot
	mustDecodeJSON(t, recGuestOpen, http.StatusOK, &sysSnap)
	var origSyntaxSrc string
	for _, f := range sysSnap.Files {
		if f.Path == "TypeSafety/Syntax.lean" {
			origSyntaxSrc = f.Source
		}
	}
	editedSyntax := origSyntaxSrc + "\ntheorem playground_bridge_lemma (P : Prop) (hp : P) : P := hp\n"
	presPlaySrc := "import TypeSafety.Syntax\n\ntheorem use_bridge (P : Prop) (hp : P) : P := by\n  sorry\n"

	recElab := httptest.NewRecorder()
	sharedMux.ServeHTTP(recElab, newAppJSONReq(t, http.MethodPost, "/api/elaborate", "proof.example.edu", "", map[string]any{
		"workspaceId":    "04-type-safety",
		"workspaceFiles": map[string]string{"TypeSafety/Syntax.lean": editedSyntax},
		"filename":       "TypeSafety/Preservation.lean",
		"source":         presPlaySrc,
	}))
	var openForest lean.ProofForest
	mustDecodeJSON(t, recElab, http.StatusOK, &openForest)
	if len(openForest.Trees) != 1 {
		t.Fatalf("expected 1 open tree in playground overlay, got %+v", openForest.Trees)
	}

	recPlayMut := httptest.NewRecorder()
	sharedMux.ServeHTTP(recPlayMut, newAppJSONReq(t, http.MethodPost, "/api/mutate", "proof.example.edu", "", lean.MutateRequest{
		WorkspaceID:    "04-type-safety",
		WorkspaceFiles: map[string]string{"TypeSafety/Syntax.lean": editedSyntax},
		Filename:       "TypeSafety/Preservation.lean",
		Source:         openForest.Source,
		SourceHash:     openForest.SourceHash,
		Operation:      "apply_tactic",
		NodeID:         openForest.Trees[0].RootID,
		ActionID:       "custom_tactic",
		Tactic:         "exact playground_bridge_lemma P hp",
	}))
	var playMutRes lean.MutateResponse
	mustDecodeJSON(t, recPlayMut, http.StatusOK, &playMutRes)
	if playMutRes.Persisted || len(playMutRes.Forest.Trees) != 1 || playMutRes.Forest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected ephemeral verified playground result, got %+v", playMutRes)
	}

	recFork := httptest.NewRecorder()
	sharedMux.ServeHTTP(recFork, newAppJSONReq(t, http.MethodPost, "/api/workspaces/04-type-safety/fork", "proof.example.edu", "bob@example.edu", map[string]any{
		"title":      "Bob Soundness Fork",
		"activeFile": "TypeSafety/Preservation.lean",
		"files": []map[string]any{
			{"path": "TypeSafety/Syntax.lean", "source": editedSyntax},
			{
				"path":   "TypeSafety/Preservation.lean",
				"source": playMutRes.Forest.Source,
				"layout": map[string]any{
					"version":     1,
					"orientation": "topdown",
					"treeOffsets": map[string]any{"tree_use_bridge": map[string]float64{"x": 120, "y": -40}},
				},
			},
		},
	}))
	var forkSnap server.WorkspaceSnapshot
	mustDecodeJSON(t, recFork, http.StatusCreated, &forkSnap)
	if forkSnap.Forest == nil || len(forkSnap.Forest.Trees) != 1 || forkSnap.Forest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected forked 04-type-safety active file to verify cleanly on disk, got: %+v", forkSnap.Forest)
	}
	if _, stErr := os.Stat(filepath.Join(sharedRoot, forkSnap.ID, "TypeSafety", "Preservation.proof-forest.json")); stErr != nil {
		t.Fatalf("expected forked sidecar layout file persisted on disk: %v", stErr)
	}
	if _, sysDirErr := os.Stat(filepath.Join(sharedRoot, "04-type-safety")); !os.IsNotExist(sysDirErr) {
		t.Fatalf("expected virtual system sample 04-type-safety never written to disk (err=%v)", sysDirErr)
	}
}

func TestRemovedAuthEnvVarsFailFast(t *testing.T) {
	if err := checkRemovedEnvVars(); err != nil {
		t.Fatalf("expected clean environment to pass checkRemovedEnvVars, got %v", err)
	}
	for _, tc := range []struct {
		oldName string
		newName string
	}{
		{"PROOF_FOREST_AUTH_MODE", "AUTH_MODE"},
		{"PROOF_FOREST_TRUSTED_PROXY_CIDRS", "TRUSTED_PROXY_CIDRS"},
	} {
		t.Run(tc.oldName, func(t *testing.T) {
			t.Setenv(tc.oldName, "proxy")
			err := checkRemovedEnvVars()
			if err == nil {
				t.Fatalf("expected error when %s is set", tc.oldName)
			}
			if !strings.Contains(err.Error(), tc.oldName) || !strings.Contains(err.Error(), tc.newName) {
				t.Fatalf("expected error mentioning %s and %s, got %v", tc.oldName, tc.newName, err)
			}
		})
	}
}

func TestEmbeddedWebAssetsCSPAndProxyAuthURLs(t *testing.T) {
	auth, err := server.NewAuthenticator(server.AuthConfig{
		Mode:                  server.AuthModeProxy,
		AllowPublicPlayground: true,
		LoginURL:              "/oauth2/sign_in",
		LogoutURL:             "/oauth2/sign_out",
	})
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}
	srv, mux := mountEmbeddedServer(
		t,
		t.TempDir(),
		server.WithAuthenticator(auth),
		server.WithStoreConfig(server.StoreConfig{SharedMode: true}),
		server.WithProverAdapter(stubAdapter{}),
	)
	srv.AddAllowedHosts("proof.example.edu")

	scriptTagRe := regexp.MustCompile(`(?i)<script\b[^>]*>`)
	onHandlerRe := regexp.MustCompile(`(?i)\son[a-z]+\s*=`)
	for _, assetPath := range []string{"/", "/styles.css", "/js/app.js", "/js/dashboard.js", "/js/editor.js", "/js/code-minimap.js", "/js/workspace.js", "/js/api.js", "/js/git.js", "/js/tutorial.js"} {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newAppJSONReq(t, http.MethodGet, assetPath, "proof.example.edu", "", nil))
		if rec.Code != http.StatusOK || rec.Body.Len() == 0 {
			t.Fatalf("GET %s failed: code=%d len=%d", assetPath, rec.Code, rec.Body.Len())
		}
		if assetPath == "/" {
			html := rec.Body.String()
			for _, tag := range scriptTagRe.FindAllString(html, -1) {
				if !strings.Contains(strings.ToLower(tag), "src=") {
					t.Fatalf("inline <script> tag violates CSP: %s", tag)
				}
			}
			if loc := onHandlerRe.FindString(html); loc != "" {
				t.Fatalf("inline event handler attribute violates CSP: %s", loc)
			}
			for _, requiredSnippet := range []string{
				`id="btn-session"`,
				`popovertarget="session-popover"`,
				`id="session-popover"`,
				`id="session-action-link"`,
				`id="btn-session-git-creds"`,
				`id="ws-vis-members"`,
				`id="ws-browser-dialog"`,
				`id="ws-pinned-section"`,
			} {
				if !strings.Contains(html, requiredSnippet) {
					t.Fatalf("expected embedded index.html to contain %s", requiredSnippet)
				}
			}
			for _, removedSnippet := range []string{
				`id="auth-user-badge"`,
				`id="auth-action-link"`,
			} {
				if strings.Contains(html, removedSnippet) {
					t.Fatalf("expected variable-width topbar element %s to be removed from index.html", removedSnippet)
				}
			}
		}
	}

	recSt := httptest.NewRecorder()
	mux.ServeHTTP(recSt, newAppJSONReq(t, http.MethodGet, "/api/status", "proof.example.edu", "", nil))
	var st server.StatusResponse
	mustDecodeJSON(t, recSt, http.StatusOK, &st)
	if st.AuthLoginURL != "/oauth2/sign_in" || st.AuthLogoutURL != "/oauth2/sign_out" || !st.AllowPublicListing {
		t.Fatalf("expected proxy auth login/logout URLs and allowPublicListing=true in /api/status, got %+v", st)
	}
}

func TestParseOptionalBoolAndPlaygroundFrontendContracts(t *testing.T) {
	if v, err := parseOptionalBool(""); err != nil || v != nil {
		t.Fatalf("expected empty string -> (nil, nil), got (%v, %v)", v, err)
	}
	for _, tr := range []string{"true", "TRUE", "1", "yes", "on"} {
		v, err := parseOptionalBool(tr)
		if err != nil || v == nil || !*v {
			t.Fatalf("expected %q -> true, got (%v, %v)", tr, v, err)
		}
	}
	for _, fl := range []string{"false", "FALSE", "0", "no", "off"} {
		v, err := parseOptionalBool(fl)
		if err != nil || v == nil || *v {
			t.Fatalf("expected %q -> false, got (%v, %v)", fl, v, err)
		}
	}
	if _, err := parseOptionalBool("invalid-bool"); err == nil {
		t.Fatalf("expected invalid boolean value to fail-closed")
	}

	appJS, err := fs.ReadFile(embeddedAssets, "web/js/app.js")
	if err != nil {
		t.Fatalf("read embedded app.js: %v", err)
	}
	for _, token := range []string{"'PLAYGROUND'", "'Playground'", "'Sign in to Save'", "'New Scratch'", "openLocalScratchWorkspace", "prepareForSignOut"} {
		if !strings.Contains(string(appJS), token) {
			t.Fatalf("expected web/js/app.js to contain %s", token)
		}
	}

	wsJS, err := fs.ReadFile(embeddedAssets, "web/js/workspace.js")
	if err != nil {
		t.Fatalf("read embedded workspace.js: %v", err)
	}
	for _, token := range []string{"'owned-dirty'", "openLocalScratchWorkspace", "hasUnsavedOwnedEdits", "prepareForSignOut"} {
		if !strings.Contains(string(wsJS), token) {
			t.Fatalf("expected web/js/workspace.js to contain %s", token)
		}
	}
}

func TestOnboardingTutorialFrontendContracts(t *testing.T) {
	indexHTML, err := fs.ReadFile(embeddedAssets, "web/index.html")
	if err != nil {
		t.Fatalf("read embedded index.html: %v", err)
	}
	htmlStr := string(indexHTML)
	for _, snippet := range []string{
		`id="tutorial-popover"`,
		`popover="manual"`,
		`role="dialog"`,
		`aria-labelledby="tutorial-title"`,
		`id="btn-tutorial-skip"`,
		`popovertargetaction="hide"`,
		`id="btn-start-tour-from-help"`,
	} {
		if !strings.Contains(htmlStr, snippet) {
			t.Fatalf("expected web/index.html to contain %s", snippet)
		}
	}

	tutorialJS, err := fs.ReadFile(embeddedAssets, "web/js/tutorial.js")
	if err != nil {
		t.Fatalf("read embedded tutorial.js: %v", err)
	}
	for _, token := range []string{
		"proof-forest.tutorial.v1",
		"TutorialController",
		"maybeAutoStart",
		"focusOnOpen: false",
		"syncModalDialogState",
	} {
		if !strings.Contains(string(tutorialJS), token) {
			t.Fatalf("expected web/js/tutorial.js to contain %s", token)
		}
	}

	appJS, err := fs.ReadFile(embeddedAssets, "web/js/app.js")
	if err != nil {
		t.Fatalf("read embedded app.js: %v", err)
	}
	for _, token := range []string{
		"TutorialController",
		"[popover]:not(#tutorial-popover)",
		"maybeAutoStart",
	} {
		if !strings.Contains(string(appJS), token) {
			t.Fatalf("expected web/js/app.js to contain %s", token)
		}
	}
}

func TestTwoStageHydrationAndStageLoadingFrontendContracts(t *testing.T) {
	indexHTML, err := fs.ReadFile(embeddedAssets, "web/index.html")
	if err != nil {
		t.Fatalf("read embedded index.html: %v", err)
	}
	htmlStr := string(indexHTML)
	for _, snippet := range []string{
		`<span id="topbar-ws-title" class="ws-picker-label">Loading…</span>`,
		`id="stage-empty-status"`,
		`<progress id="stage-status-spinner" class="loading-spinner"`,
		`id="btn-stage-retry-elaborate"`,
	} {
		if !strings.Contains(htmlStr, snippet) {
			t.Fatalf("expected web/index.html to contain %s", snippet)
		}
	}
	if strings.Contains(htmlStr, `<span id="topbar-ws-title" class="ws-picker-label">01 ·`) {
		t.Fatalf("expected #topbar-ws-title not to hardcode sample 01 title in initial HTML")
	}

	apiJS, err := fs.ReadFile(embeddedAssets, "web/js/api.js")
	if err != nil {
		t.Fatalf("read embedded api.js: %v", err)
	}
	if !strings.Contains(string(apiJS), "params.set('elaborate', 'false')") {
		t.Fatalf("expected web/js/api.js openWorkspace to support elaborate=false")
	}

	wsJS, err := fs.ReadFile(embeddedAssets, "web/js/workspace.js")
	if err != nil {
		t.Fatalf("read embedded workspace.js: %v", err)
	}
	for _, token := range []string{
		"elaborate: false",
		"verifying: true",
		"stage2: true",
		"cancelPendingElaboration",
	} {
		if !strings.Contains(string(wsJS), token) {
			t.Fatalf("expected web/js/workspace.js to contain %s", token)
		}
	}
}

func TestHybridZoomSettleAndMipRendererContracts(t *testing.T) {
	rendererJS, err := fs.ReadFile(embeddedAssets, "web/js/renderer.js")
	if err != nil {
		t.Fatalf("read embedded renderer.js: %v", err)
	}
	rStr := string(rendererJS)
	for _, token := range []string{
		"export const DIRECT_VECTOR_NODE_CAP = 160;",
		"export const PURE_VECTOR_LOD_MAX_Z = 0.24;",
		"const MIP_STEPS_PER_OCTAVE = 4;",
		"const isLargeScene = hasSceneTrees && totalSceneNodes > DIRECT_VECTOR_NODE_CAP;",
		"const useTileCache = isLargeScene && z >= PURE_VECTOR_LOD_MAX_Z;",
		"hasExactMipCoverage(",
		"_settlingFromZoom",
		"holdUniformFallback",
		"ctx.imageSmoothingQuality = 'medium';",
		"ctx.textRendering = 'geometricPrecision';",
	} {
		if !strings.Contains(rStr, token) {
			t.Fatalf("expected web/js/renderer.js to contain %s", token)
		}
	}
	if strings.Contains(rStr, "_drawSequentNodesStaticBatch(ctx, nodes, 0.20, pal)") {
		t.Fatalf("expected _drawInstantChunkVectorFallback not to draw hardcoded z=0.20 LOD-0 silhouette blocks")
	}

	layoutJS, err := fs.ReadFile(embeddedAssets, "web/js/layout.js")
	if err != nil {
		t.Fatalf("read embedded layout.js: %v", err)
	}
	if !strings.Contains(string(layoutJS), "export const WHEEL_ZOOM_LOG_EPS = 0.00045;") {
		t.Fatalf("expected web/js/layout.js to export smooth WHEEL_ZOOM_LOG_EPS")
	}

	appJS, err := fs.ReadFile(embeddedAssets, "web/js/app.js")
	if err != nil {
		t.Fatalf("read embedded app.js: %v", err)
	}
	aStr := string(appJS)
	for _, token := range []string{
		"DIRECT_VECTOR_NODE_CAP",
		"WHEEL_ZOOM_LOG_EPS",
		"ZOOM_INTERACT_HOLD_MS",
		"hasExactMipCoverage",
		"usesTiledMip",
	} {
		if !strings.Contains(aStr, token) {
			t.Fatalf("expected web/js/app.js to contain %s", token)
		}
	}
	if strings.Contains(aStr, "ZOOM_SETTLE_HOLD_MS = 200") {
		t.Fatalf("expected fixed 200ms ZOOM_SETTLE_HOLD_MS to be replaced by input-adaptive zoom holds")
	}
}

func TestCodeMinimapFrontendContracts(t *testing.T) {
	indexHTML, err := fs.ReadFile(embeddedAssets, "web/index.html")
	if err != nil {
		t.Fatalf("read embedded index.html: %v", err)
	}
	htmlStr := string(indexHTML)
	for _, snippet := range []string{
		`id="editor-wrap"`,
		`id="code-minimap"`,
		`id="code-minimap-canvas"`,
		`id="code-minimap-tip"`,
	} {
		if !strings.Contains(htmlStr, snippet) {
			t.Fatalf("expected web/index.html to contain %s", snippet)
		}
	}
	if strings.Contains(htmlStr, `id="btn-source-minimap"`) {
		t.Fatalf("expected manual minimap toggle button to be removed from web/index.html")
	}

	stylesCSS, err := fs.ReadFile(embeddedAssets, "web/styles.css")
	if err != nil {
		t.Fatalf("read embedded styles.css: %v", err)
	}
	cssStr := string(stylesCSS)
	for _, snippet := range []string{
		`container-name: editor-wrap;`,
		`scrollbar-width: none;`,
		`.code-minimap {`,
		`@container editor-wrap (max-width: 23.5rem)`,
		`var(--editor-minimap-w, 0px)`,
	} {
		if !strings.Contains(cssStr, snippet) {
			t.Fatalf("expected web/styles.css to contain %s", snippet)
		}
	}
	if strings.Contains(cssStr, `data-minimap=`) || strings.Contains(cssStr, `data-minimap-narrow`) || strings.Contains(cssStr, `.source-minimap-btn`) {
		t.Fatalf("expected manual minimap toggle selectors to be removed from web/styles.css")
	}

	minimapJS, err := fs.ReadFile(embeddedAssets, "web/js/code-minimap.js")
	if err != nil {
		t.Fatalf("read embedded code-minimap.js: %v", err)
	}
	mStr := string(minimapJS)
	for _, token := range []string{
		"export function buildMinimapLineRuns(",
		"export function computeMinimapViewportMetrics(",
		"export class CodeMinimap",
		"renderImmediate()",
		"{ alpha: false }",
		"setPointerCapture",
	} {
		if !strings.Contains(mStr, token) {
			t.Fatalf("expected web/js/code-minimap.js to contain %s", token)
		}
	}

	editorJS, err := fs.ReadFile(embeddedAssets, "web/js/editor.js")
	if err != nil {
		t.Fatalf("read embedded editor.js: %v", err)
	}
	eStr := string(editorJS)
	for _, token := range []string{
		"import { CodeMinimap } from './code-minimap.js';",
		"new CodeMinimap(",
		"VIRTUAL_OVERSCAN_LINES",
		"_ensureVirtualWindow(",
		"_paintGutterWindow(",
		"getMinimapRenderedWidth(",
		"handleViewportResize(",
	} {
		if !strings.Contains(eStr, token) {
			t.Fatalf("expected web/js/editor.js to contain %s", token)
		}
	}
	if strings.Contains(eStr, "setMinimapOpen(") {
		t.Fatalf("expected setMinimapOpen to be removed from web/js/editor.js")
	}

	appJS, err := fs.ReadFile(embeddedAssets, "web/js/app.js")
	if err != nil {
		t.Fatalf("read embedded app.js: %v", err)
	}
	aStr := string(appJS)
	for _, token := range []string{
		"--editor-minimap-w",
		"sourceStudio.setTheme(scheme);",
		"sourceStudio.setUiScale(uiMultiplier);",
		"sourceStudio.handleViewportResize();",
	} {
		if !strings.Contains(aStr, token) {
			t.Fatalf("expected web/js/app.js to contain %s", token)
		}
	}
	if strings.Contains(aStr, "codeMinimapOpen") {
		t.Fatalf("expected codeMinimapOpen state/storage to be removed from web/js/app.js")
	}
}

func TestMultiEnvironmentPickerAndCapabilityFrontendContracts(t *testing.T) {
	if got := resolveConfiguredWorkerURLs("http://rocq-worker:8421/", "http://lean-worker:8421/"); got != "http://rocq-worker:8421" {
		t.Fatalf("expected PROOF_FOREST_WORKERS to take precedence over LEAN_WORKER_URL, got %q", got)
	}
	if got := resolveConfiguredWorkerURLs("", "http://lean-worker:8421/"); got != "http://lean-worker:8421" {
		t.Fatalf("expected fallback to LEAN_WORKER_URL when PROOF_FOREST_WORKERS is empty, got %q", got)
	}

	indexHTML, err := fs.ReadFile(embeddedAssets, "web/index.html")
	if err != nil {
		t.Fatalf("read embedded index.html: %v", err)
	}
	htmlStr := string(indexHTML)
	for _, snippet := range []string{
		`id="prover-status-static"`,
		`id="btn-prover-menu"`,
		`class="flat-btn compact prover-status-btn"`,
		`popovertarget="prover-popover"`,
		`id="prover-popover"`,
		`id="prover-env-list"`,
		`id="prover-picker-caret"`,
	} {
		if !strings.Contains(htmlStr, snippet) {
			t.Fatalf("expected web/index.html to contain %s", snippet)
		}
	}
	if strings.Contains(htmlStr, `id="ws-env-box"`) || strings.Contains(htmlStr, `id="prover-pop-caps"`) {
		t.Fatalf("expected legacy workspace env box and redundant capabilities note to be absent from web/index.html")
	}

	wsJS, err := fs.ReadFile(embeddedAssets, "web/js/workspace.js")
	if err != nil {
		t.Fatalf("read embedded workspace.js: %v", err)
	}
	for _, token := range []string{
		"setEnvironment(",
		"resolveAutoEnvironment(",
		"resolveEffectiveEnvironment(",
		"getEnvironmentById(",
		"environmentId",
	} {
		if !strings.Contains(string(wsJS), token) {
			t.Fatalf("expected web/js/workspace.js to contain %s", token)
		}
	}

	appJS, err := fs.ReadFile(embeddedAssets, "web/js/app.js")
	if err != nil {
		t.Fatalf("read embedded app.js: %v", err)
	}
	for _, token := range []string{
		"canMutateCurrentEnvironment",
		"syncBoardMutationControls",
		"describeEnvironmentPolicyBadge",
		"syncProverPopoverUI",
		"proverEnvList",
	} {
		if !strings.Contains(string(appJS), token) {
			t.Fatalf("expected web/js/app.js to contain %s", token)
		}
	}
}

func TestMultiArchMathlibDockerfileAndElapsedProgressContracts(t *testing.T) {
	dockerfileBytes, err := os.ReadFile("Dockerfile.lean")
	if err != nil {
		t.Fatalf("read Dockerfile.lean: %v", err)
	}
	dockerfileStr := string(dockerfileBytes)
	for _, snippet := range []string{
		"FROM --platform=$BUILDPLATFORM debian:bookworm-slim AS mathlib-builder",
		"ARG BUILDARCH",
		"LEAN_NUM_THREADS=1 /opt/lean/bin/proof-forest-extractor --mode=full",
	} {
		if !strings.Contains(dockerfileStr, snippet) {
			t.Fatalf("expected Dockerfile.lean to contain %q", snippet)
		}
	}
	if strings.Contains(dockerfileStr, "FROM lean-toolchain AS mathlib-builder") {
		t.Fatalf("expected mathlib-builder not to run on target-arch lean-toolchain under QEMU")
	}

	indexHTML, err := fs.ReadFile(embeddedAssets, "web/index.html")
	if err != nil {
		t.Fatalf("read embedded index.html: %v", err)
	}
	if !strings.Contains(string(indexHTML), `id="btn-elaborate-label"`) {
		t.Fatalf("expected web/index.html to contain #btn-elaborate-label")
	}

	appJS, err := fs.ReadFile(embeddedAssets, "web/js/app.js")
	if err != nil {
		t.Fatalf("read embedded app.js: %v", err)
	}
	for _, token := range []string{
		"STAGE_REVERIFY_REVEAL_DELAY_MS",
		"STAGE_LOADING_ELAPSED_START_MS",
		"formatStageLoadingLabel",
		"syncElaborateButtonProgressLabel",
		"dataset.placement = 'floating'",
		"`${baseLabel} · Mathlib`",
	} {
		if !strings.Contains(string(appJS), token) {
			t.Fatalf("expected web/js/app.js to contain %s", token)
		}
	}
	if strings.Contains(string(appJS), `data-prover-env=""`) {
		t.Fatalf("expected redundant Auto prover row not to be rendered in web/js/app.js")
	}

	wsJS, err := fs.ReadFile(embeddedAssets, "web/js/workspace.js")
	if err != nil {
		t.Fatalf("read embedded workspace.js: %v", err)
	}
	for _, token := range []string{
		"PREFERRED_ENV_STORAGE_KEY",
		"resolvePreferredNewWorkspaceEnvironment",
		"environmentSupportsFilename",
	} {
		if !strings.Contains(string(wsJS), token) {
			t.Fatalf("expected web/js/workspace.js to contain %s", token)
		}
	}
}

func TestSourceStudioContextMenuFrontendContracts(t *testing.T) {
	indexHTML, err := fs.ReadFile(embeddedAssets, "web/index.html")
	if err != nil {
		t.Fatalf("read embedded index.html: %v", err)
	}
	htmlStr := string(indexHTML)
	for _, snippet := range []string{
		`id="code-menu-cursor-anchor"`,
		`id="code-context-menu"`,
		`id="ico-goto"`,
		`id="ico-cut"`,
		`id="ico-paste"`,
		`data-mod-kbd="shift-right-click"`,
	} {
		if !strings.Contains(htmlStr, snippet) {
			t.Fatalf("expected web/index.html to contain %s", snippet)
		}
	}

	stylesCSS, err := fs.ReadFile(embeddedAssets, "web/styles.css")
	if err != nil {
		t.Fatalf("read embedded styles.css: %v", err)
	}
	cssStr := string(stylesCSS)
	for _, snippet := range []string{
		`.popover-item-label`,
		`outline-offset: -2px;`,
	} {
		if !strings.Contains(cssStr, snippet) {
			t.Fatalf("expected web/styles.css to contain %s", snippet)
		}
	}

	editorJS, err := fs.ReadFile(embeddedAssets, "web/js/editor.js")
	if err != nil {
		t.Fatalf("read embedded editor.js: %v", err)
	}
	eStr := string(editorJS)
	for _, token := range []string{
		"this.onContextMenu",
		"this.onDismissContextMenu",
		"offsetFromClientPoint(",
		"resolveDefinitionAtOffset(",
		"peekRenamePlanAtOffset(",
		"getIssueSummary(",
		"triggerCompletions(",
		"toggleCommentSelection(",
		"replaceRangeUndoable(",
	} {
		if !strings.Contains(eStr, token) {
			t.Fatalf("expected web/js/editor.js to contain %s", token)
		}
	}

	appJS, err := fs.ReadFile(embeddedAssets, "web/js/app.js")
	if err != nil {
		t.Fatalf("read embedded app.js: %v", err)
	}
	aStr := string(appJS)
	for _, token := range []string{
		"openCodeContextMenu(",
		"presentPopoverMenuAt(",
		"getOpenContextMenu(",
		"hideAllContextMenus(",
		"unfoldAncestorsOfNode(",
		"data-code-ctx-op",
	} {
		if !strings.Contains(aStr, token) {
			t.Fatalf("expected web/js/app.js to contain %s", token)
		}
	}
}

func TestUIExtensibilityFrontendContracts(t *testing.T) {
	indexHTML, err := fs.ReadFile(embeddedAssets, "web/index.html")
	if err != nil {
		t.Fatalf("read embedded index.html: %v", err)
	}
	htmlStr := string(indexHTML)
	for _, slot := range []string{
		`data-ext-slot="topbar:status"`,
		`data-ext-slot="workspace:banner"`,
		`data-ext-slot="session:body"`,
		`data-ext-slot="prover:footer"`,
		`data-ext-slot="git-clone:header"`,
		`data-ext-slot="git-settings:header"`,
		`data-ext-slot="inspector:footer"`,
		`data-ext-slot="help:footer"`,
		`id="prover-pop-note"`,
		`id="global-error-banner"`,
		`id="git-clone-auth-callout"`,
		`id="git-deploy-key-box"`,
		`id="git-host-creds-section"`,
	} {
		if !strings.Contains(htmlStr, slot) {
			t.Fatalf("expected web/index.html to contain %s", slot)
		}
	}

	extJS, err := fs.ReadFile(embeddedAssets, "web/js/extension.js")
	if err != nil {
		t.Fatalf("read embedded extension.js: %v", err)
	}
	eStr := string(extJS)
	for _, token := range []string{
		"export const EXTENSION_SLOTS",
		"export const EXTENSION_EVENTS",
		"export class ExtensionHost",
		"validateSameOriginRelativePath",
		"getStatus:",
		"getWorkspace:",
		"getSelection:",
		"getGitStatus:",
		"fillGitCloneForm:",
		"applyTactic:",
		"insertSourceText:",
		"prepareForNavigation:",
	} {
		if !strings.Contains(eStr, token) {
			t.Fatalf("expected web/js/extension.js to contain %s", token)
		}
	}

	apiJS, err := fs.ReadFile(embeddedAssets, "web/js/api.js")
	if err != nil {
		t.Fatalf("read embedded api.js: %v", err)
	}
	apiStr := string(apiJS)
	for _, token := range []string{
		"export function validateSameOriginRelativePath(",
		"export function sanitizeActionUrl(",
		"export function renderActionableErrorBanner(",
		"out['Accept'] = 'application/json'",
		"out['X-Requested-With'] = 'XMLHttpRequest'",
		"code: 'auth_session_expired'",
		"this.actionLabel =",
		"this.actionUrl =",
		"this.details =",
	} {
		if !strings.Contains(apiStr, token) {
			t.Fatalf("expected web/js/api.js to contain %s", token)
		}
	}

	appJS, err := fs.ReadFile(embeddedAssets, "web/js/app.js")
	if err != nil {
		t.Fatalf("read embedded app.js: %v", err)
	}
	appStr := string(appJS)
	for _, token := range []string{
		"new ExtensionHost(",
		"document.querySelector('dialog[open]')",
		"environment:restricted",
		"prepareForNavigation:",
		"ws.shouldPreventBeforeUnload()",
		"allowManualGitCredentials",
		"allowPrivateVisibility",
		"allowMembersVisibility",
		"allowPublicVisibility",
	} {
		if !strings.Contains(appStr, token) {
			t.Fatalf("expected web/js/app.js to contain %s", token)
		}
	}
}

func TestSourceStudioGutterAndColumnZeroSpacingContracts(t *testing.T) {
	stylesCSS, err := fs.ReadFile(embeddedAssets, "web/styles.css")
	if err != nil {
		t.Fatalf("read embedded styles.css: %v", err)
	}
	cssStr := string(stylesCSS)
	for _, snippet := range []string{
		"--editor-pad-block: 12px;",
		"--editor-pad-inline-start: 3px;",
		"--editor-pad-inline-end: 14px;",
		"grid-template-columns: auto 1fr auto;",
		"--gutter-digits: 2;",
		"--gutter-import-digits: 0;",
		`.line-gutter[data-has-imports="true"]`,
		"padding-inline: var(--editor-pad-inline-start) var(--editor-pad-inline-end);",
	} {
		if !strings.Contains(cssStr, snippet) {
			t.Fatalf("expected web/styles.css to contain %s", snippet)
		}
	}
	if strings.Contains(cssStr, "grid-template-columns: minmax(3rem, auto) 1fr auto;") {
		t.Fatalf("expected legacy 3rem minimum gutter grid track to be removed from web/styles.css")
	}

	editorJS, err := fs.ReadFile(embeddedAssets, "web/js/editor.js")
	if err != nil {
		t.Fatalf("read embedded editor.js: %v", err)
	}
	eStr := string(editorJS)
	for _, token := range []string{
		"const DEFAULT_EDITOR_PAD_BLOCK = 12;",
		"const DEFAULT_EDITOR_PAD_LEFT = 3;",
		"'--gutter-digits'",
		"'--gutter-import-digits'",
		"dataset.hasImports = 'true'",
	} {
		if !strings.Contains(eStr, token) {
			t.Fatalf("expected web/js/editor.js to contain %s", token)
		}
	}
	if strings.Contains(eStr, "2.45rem") || strings.Contains(eStr, "1.4rem") {
		t.Fatalf("expected hardcoded gutter rem widths to be removed from web/js/editor.js")
	}
}

func TestSourceAutoSaveAndStaleIndicatorContracts(t *testing.T) {
	wsJS, err := fs.ReadFile(embeddedAssets, "web/js/workspace.js")
	if err != nil {
		t.Fatalf("read embedded workspace.js: %v", err)
	}
	wsStr := string(wsJS)
	for _, token := range []string{
		"export const LAYOUT_AUTOSAVE_DEBOUNCE_MS = 800;",
		"export const SOURCE_AUTOSAVE_DEBOUNCE_MS = 1_500;",
		"export const SOURCE_AUTOSAVE_MAX_WAIT_MS = 10_000;",
		"scheduleSourceAutoSave(",
		"flushAutoSaveOnHide(",
		"_runBackgroundAutoSave(",
		"this._pendingAutoSaveAfterFlight",
	} {
		if !strings.Contains(wsStr, token) {
			t.Fatalf("expected web/js/workspace.js to contain %s", token)
		}
	}

	appJS, err := fs.ReadFile(embeddedAssets, "web/js/app.js")
	if err != nil {
		t.Fatalf("read embedded app.js: %v", err)
	}
	appStr := string(appJS)
	for _, token := range []string{
		"ws.flushAutoSaveOnHide();",
		"Boolean(canExecute && (active?.dirty || unverified))",
		"Source auto-saved · press",
	} {
		if !strings.Contains(appStr, token) {
			t.Fatalf("expected web/js/app.js to contain %s", token)
		}
	}

	apiJS, err := fs.ReadFile(embeddedAssets, "web/js/api.js")
	if err != nil {
		t.Fatalf("read embedded api.js: %v", err)
	}
	apiStr := string(apiJS)
	for _, token := range []string{
		"MAX_KEEPALIVE_BODY_BYTES",
		"keepalive: useKeepalive",
	} {
		if !strings.Contains(apiStr, token) {
			t.Fatalf("expected web/js/api.js to contain %s", token)
		}
	}
}

func TestCodeViewNavigationSearchHoverAndGitDiffContracts(t *testing.T) {
	indexHTML, err := fs.ReadFile(embeddedAssets, "web/index.html")
	if err != nil {
		t.Fatalf("read embedded index.html: %v", err)
	}
	htmlStr := string(indexHTML)
	for _, snippet := range []string{
		`id="btn-source-nav-back"`,
		`id="btn-source-nav-forward"`,
		`id="source-outline-filter"`,
		`id="editor-find-bar"`,
		`id="editor-hover-popover"`,
		`id="code-palette-dialog"`,
		`id="git-diff-dialog"`,
	} {
		if !strings.Contains(htmlStr, snippet) {
			t.Fatalf("expected web/index.html to contain %s", snippet)
		}
	}

	stylesCSS, err := fs.ReadFile(embeddedAssets, "web/styles.css")
	if err != nil {
		t.Fatalf("read embedded styles.css: %v", err)
	}
	cssStr := string(stylesCSS)
	for _, snippet := range []string{
		`[data-git-diff="added"]`,
		`[data-git-diff="modified"]`,
		`[data-git-diff="deleted"]::after`,
		`::highlight(pf-syn-search-current)`,
		`::highlight(pf-syn-bracket-match)`,
		`.editor-hover-popover`,
	} {
		if !strings.Contains(cssStr, snippet) {
			t.Fatalf("expected web/styles.css to contain %s", snippet)
		}
	}

	for _, embeddedJS := range []string{
		"web/js/diff.js",
		"web/js/code-nav.js",
	} {
		raw, rErr := fs.ReadFile(embeddedAssets, embeddedJS)
		if rErr != nil || len(raw) == 0 {
			t.Fatalf("expected %s to be embedded in web assets: err=%v len=%d", embeddedJS, rErr, len(raw))
		}
	}
}
