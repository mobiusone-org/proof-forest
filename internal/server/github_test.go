// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"archive/zip"
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/prover"
	"github.com/mobiusone-org/proof-forest/internal/vcs"
)

type roundTripFunc func(*http.Request) (*http.Response, error)

func (fn roundTripFunc) RoundTrip(r *http.Request) (*http.Response, error) {
	return fn(r)
}

func buildMockGitHubZip(t *testing.T, wrapper string, comment string, files map[string]string) []byte {
	t.Helper()
	var buf bytes.Buffer
	zw := zip.NewWriter(&buf)
	if comment != "" {
		if err := zw.SetComment(comment); err != nil {
			t.Fatalf("SetComment: %v", err)
		}
	}
	prefix := ""
	if strings.TrimSpace(wrapper) != "" {
		prefix = strings.Trim(wrapper, "/") + "/"
	}
	for rel, content := range files {
		w, err := zw.Create(prefix + rel)
		if err != nil {
			t.Fatalf("zip Create(%s): %v", rel, err)
		}
		if _, err := w.Write([]byte(content)); err != nil {
			t.Fatalf("zip Write(%s): %v", rel, err)
		}
	}
	if err := zw.Close(); err != nil {
		t.Fatalf("zip Close: %v", err)
	}
	return buf.Bytes()
}

func TestParseGitHubRepoRequest(t *testing.T) {
	cases := []struct {
		spec      string
		ref       string
		dir       string
		file      string
		wantOwner string
		wantRepo  string
		wantRef   string
		wantDir   string
		wantFile  string
	}{
		{
			spec:      "mobiusone-org/proof-forest",
			wantOwner: "mobiusone-org",
			wantRepo:  "proof-forest",
		},
		{
			spec:      "mobiusone-org/proof-forest@v1.2.0",
			wantOwner: "mobiusone-org",
			wantRepo:  "proof-forest",
			wantRef:   "v1.2.0",
		},
		{
			spec:      "https://github.com/leanprover/lean4-samples.git",
			ref:       "main",
			dir:       "src/Logic",
			wantOwner: "leanprover",
			wantRepo:  "lean4-samples",
			wantRef:   "main",
			wantDir:   "src/Logic",
		},
		{
			spec:      "https://github.com/alice/my-proofs/tree/dev/Examples/TypeSafety",
			wantOwner: "alice",
			wantRepo:  "my-proofs",
			wantRef:   "dev",
			wantDir:   "Examples/TypeSafety",
		},
		{
			spec:      "https://github.com/alice/my-proofs/blob/0123456789abcdef0123456789abcdef01234567/Core/Soundness.lean",
			wantOwner: "alice",
			wantRepo:  "my-proofs",
			wantRef:   "0123456789abcdef0123456789abcdef01234567",
			wantFile:  "Core/Soundness.lean",
		},
	}

	for _, tc := range cases {
		got, err := ParseGitHubRepoRequest(tc.spec, tc.ref, tc.dir, tc.file)
		if err != nil {
			t.Fatalf("ParseGitHubRepoRequest(%q, %q, %q, %q) unexpected error: %v", tc.spec, tc.ref, tc.dir, tc.file, err)
		}
		if got.Owner != tc.wantOwner || got.Repo != tc.wantRepo || got.Ref != tc.wantRef || got.Dir != tc.wantDir || got.File != tc.wantFile {
			t.Fatalf("ParseGitHubRepoRequest(%q) = %+v, want owner=%q repo=%q ref=%q dir=%q file=%q",
				tc.spec, got, tc.wantOwner, tc.wantRepo, tc.wantRef, tc.wantDir, tc.wantFile)
		}
	}

	for _, bad := range [][4]string{
		{"", "", "", ""},
		{"only-one-segment", "", "", ""},
		{"https://gitlab.com/alice/repo", "", "", ""},
		{"../alice/repo", "", "", ""},
		{"alice/repo", "-option-injection", "", ""},
		{"alice/repo", "", "../escape", ""},
		{"alice/repo", "", ".hidden", ""},
		{"alice/repo with spaces", "", "", ""},
	} {
		if _, err := ParseGitHubRepoRequest(bad[0], bad[1], bad[2], bad[3]); err == nil {
			t.Fatalf("expected error for invalid GitHub request %v, got nil", bad)
		}
	}
}

func TestGitHubSnapshotReadOnlyCrossUserCacheSingleflightAndFork(t *testing.T) {
	const commitSHA = "a1b2c3d4e5f60718293a4b5c6d7e8f9012345678"

	archiveBytes := buildMockGitHubZip(t, "lean-logic-"+commitSHA, commitSHA, map[string]string{
		"README.md":                                 "# Lean Logic Repo\n",
		"lean-toolchain":                            "leanprover/lean4:v4.36.0\n",
		"lakefile.toml":                             "name = \"LeanLogic\"\nsrcDir = \"src\"\n",
		"src/LeanLogic/Syntax.lean":                 "theorem syntax_ok : True := trivial\n",
		"src/LeanLogic/Soundness.lean":              "import LeanLogic.Syntax\n\ntheorem soundness_goal (P : Prop) (hp : P) : P := by\n  sorry\n",
		"src/LeanLogic/Soundness.proof-forest.json": `{"version":1,"orientation":"topdown","notes":[{"id":"n1","body":"Author note","color":"mint","x":40,"y":60}]}`,
	})

	var archiveHits atomic.Int32
	mockClient := &http.Client{
		Transport: roundTripFunc(func(req *http.Request) (*http.Response, error) {
			archiveHits.Add(1)
			time.Sleep(25 * time.Millisecond) // widen window to exercise concurrent singleflight coalescing
			if req.URL.Host != "codeload.github.com" {
				t.Errorf("unexpected outbound host %q", req.URL.Host)
			}
			if !strings.HasPrefix(req.URL.Path, "/alice/lean-logic/zip/") {
				return &http.Response{
					StatusCode: http.StatusNotFound,
					Body:       io.NopCloser(strings.NewReader("not found")),
					Header:     make(http.Header),
				}, nil
			}
			hdr := make(http.Header)
			hdr.Set("Content-Type", "application/zip")
			return &http.Response{
				StatusCode: http.StatusOK,
				Body:       io.NopCloser(bytes.NewReader(archiveBytes)),
				Header:     hdr,
			}, nil
		}),
	}

	var workerElabHits atomic.Int32
	slowProofOnlyAdapter := funcAdapter(func(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
		workerElabHits.Add(1)
		time.Sleep(30 * time.Millisecond)
		return syntheticForest(in.Filename, in.Source), nil
	})

	auth, err := NewAuthenticator(AuthConfig{
		Mode:                  AuthModeProxy,
		TrustedProxyCIDRs:     "127.0.0.1/32",
		AllowPublicPlayground: true,
	})
	if err != nil {
		t.Fatal(err)
	}

	srv, mux := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(auth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverAdapter(slowProofOnlyAdapter),
		WithEnableForestCache(true),
		WithGitHubConfig(GitHubConfig{
			HTTPClient: mockClient,
		}),
	)
	srv.AddAllowedHosts("127.0.0.1:8420,proof.example.edu")
	// Shrink scratch `s.cache` to 4 entries so we can prove playground edit bursts never evict `s.immutableCache`.
	srv.cache = prover.NewForestCache(4, 1<<20)

	// 1. Concurrent burst across 8 distinct signed-in internal users coalesces both
	//    the GitHub archive download AND the Lean kernel elaboration into 1 call each!
	const callers = 8
	var wg sync.WaitGroup
	snaps := make([]WorkspaceSnapshot, callers)
	errs := make([]error, callers)

	for i := 0; i < callers; i++ {
		wg.Add(1)
		go func(idx int) {
			defer wg.Done()
			user := fmt.Sprintf("student%d@example.edu", idx+1)
			rec := httptest.NewRecorder()
			mux.ServeHTTP(rec, newProxyReq(t, http.MethodGet, "/api/github/snapshot?repo=alice/lean-logic&file=LeanLogic/Soundness.lean", user, nil))
			if rec.Code != http.StatusOK {
				errs[idx] = fmt.Errorf("caller %d status=%d body=%s", idx, rec.Code, rec.Body.String())
				return
			}
			if uErr := json.Unmarshal(rec.Body.Bytes(), &snaps[idx]); uErr != nil {
				errs[idx] = uErr
			}
		}(i)
	}
	wg.Wait()

	for i, e := range errs {
		if e != nil {
			t.Fatalf("concurrent GitHub snapshot caller %d failed: %v", i, e)
		}
	}
	if got := archiveHits.Load(); got != 1 {
		t.Fatalf("expected concurrent GitHub archive downloads to coalesce into 1 upstream request, got %d", got)
	}
	if got := workerElabHits.Load(); got != 1 {
		t.Fatalf("expected concurrent elaborations across 8 users to coalesce & share cache (1 worker hit), got %d", got)
	}

	snap0 := snaps[0]
	if snap0.CanWrite || snap0.ID != "" {
		t.Fatalf("expected read-only virtual GitHub snapshot (id='', canWrite=false), got id=%q canWrite=%v", snap0.ID, snap0.CanWrite)
	}
	if snap0.GitHub == nil || snap0.GitHub.Commit != commitSHA || snap0.GitHub.SrcDir != "src" || snap0.GitHub.CanonicalSpec != "alice/lean-logic" {
		t.Fatalf("unexpected GitHub metadata: %+v", snap0.GitHub)
	}
	if len(snap0.Files) != 2 || snap0.Files[0].Path != "LeanLogic/Soundness.lean" || snap0.Files[1].Path != "LeanLogic/Syntax.lean" {
		t.Fatalf("expected lakefile srcDir='src' stripped from module paths, got files=%+v", snap0.Files)
	}
	if snap0.Files[0].Layout == nil || snap0.Files[0].Layout.Orientation != "topdown" || len(snap0.Files[0].Layout.Notes) != 1 {
		t.Fatalf("expected committed .proof-forest.json sidecar paired onto LeanLogic/Soundness.lean, got %+v", snap0.Files[0].Layout)
	}
	if snap0.Forest == nil || snap0.Forest.Filename != "LeanLogic/Soundness.lean" {
		t.Fatalf("expected pre-elaborated ProofForest for active file, got %+v", snap0.Forest)
	}

	// 2. User A switches to sibling file `LeanLogic/Syntax.lean` via `/api/elaborate`;
	//    then a noisy guest executes 16 distinct scratch playground edits (overflowing the 4-entry `s.cache`);
	//    then User B switches to `LeanLogic/Syntax.lean` and opens the commit by explicit 40-hex SHA —
	//    verify ZERO additional archive fetches and ZERO additional worker hits!
	fileMap := SourceMapFromEntries(snap0.Files)
	recSwitchA := httptest.NewRecorder()
	mux.ServeHTTP(recSwitchA, newProxyReq(t, http.MethodPost, "/api/elaborate", "alice@example.edu", map[string]any{
		"filename":       "LeanLogic/Syntax.lean",
		"source":         fileMap["LeanLogic/Syntax.lean"],
		"workspaceFiles": map[string]string{"LeanLogic/Soundness.lean": fileMap["LeanLogic/Soundness.lean"]},
	}))
	if recSwitchA.Code != http.StatusOK {
		t.Fatalf("User A switch file elaborate failed: %d %s", recSwitchA.Code, recSwitchA.Body.String())
	}
	if got := workerElabHits.Load(); got != 2 {
		t.Fatalf("expected 2nd worker hit on first visit to Syntax.lean, got %d", got)
	}

	for k := 0; k < 16; k++ {
		recScratch := httptest.NewRecorder()
		mux.ServeHTTP(recScratch, newProxyReq(t, http.MethodPost, "/api/elaborate", "", map[string]any{
			"filename": "Scratch.lean",
			"source":   fmt.Sprintf("theorem scratch_%d : True := trivial\n", k),
		}))
		if recScratch.Code != http.StatusOK {
			t.Fatalf("scratch elaborate %d failed: %d", k, recScratch.Code)
		}
	}
	hitsAfterScratch := workerElabHits.Load()

	// User B opens `LeanLogic/Syntax.lean` via `/api/elaborate` AND via `?repo=alice/lean-logic@<commitSHA>`
	recSwitchB := httptest.NewRecorder()
	mux.ServeHTTP(recSwitchB, newProxyReq(t, http.MethodPost, "/api/elaborate", "bob@example.edu", map[string]any{
		"filename":       "LeanLogic/Syntax.lean",
		"source":         fileMap["LeanLogic/Syntax.lean"],
		"workspaceFiles": map[string]string{"LeanLogic/Soundness.lean": fileMap["LeanLogic/Soundness.lean"]},
	}))
	if recSwitchB.Code != http.StatusOK {
		t.Fatalf("User B switch file elaborate failed: %d %s", recSwitchB.Code, recSwitchB.Body.String())
	}
	recByCommit := httptest.NewRecorder()
	mux.ServeHTTP(recByCommit, newProxyReq(t, http.MethodGet, "/api/github/snapshot?repo=alice/lean-logic@"+commitSHA+"&file=LeanLogic/Soundness.lean", "bob@example.edu", nil))
	if recByCommit.Code != http.StatusOK {
		t.Fatalf("open by resolved 40-hex commit failed: %d %s", recByCommit.Code, recByCommit.Body.String())
	}

	if got := archiveHits.Load(); got != 1 {
		t.Fatalf("expected commit-indexed archive cache hit without extra GitHub download, got %d", got)
	}
	if got := workerElabHits.Load(); got != hitsAfterScratch {
		t.Fatalf("expected immutableCache to survive scratch playground thrashing with 0 extra worker hits (before=%d after=%d)", hitsAfterScratch, got)
	}

	// 3. User B tries a derivation tactic in read-only mode (`/api/mutate` with `workspaceFiles`) and forks into `My Workspaces`.
	recMut := httptest.NewRecorder()
	mux.ServeHTTP(recMut, newProxyReq(t, http.MethodPost, "/api/mutate", "bob@example.edu", prover.MutateRequest{
		Filename:       "LeanLogic/Soundness.lean",
		Source:         fileMap["LeanLogic/Soundness.lean"],
		WorkspaceFiles: map[string]string{"LeanLogic/Syntax.lean": fileMap["LeanLogic/Syntax.lean"]},
		Operation:      "apply_tactic",
		Tactic:         "exact hp",
	}))
	if recMut.Code != http.StatusOK {
		t.Fatalf("read-only derivation trial mutate failed: %d %s", recMut.Code, recMut.Body.String())
	}
	var mutRes prover.MutateResponse
	if err := json.Unmarshal(recMut.Body.Bytes(), &mutRes); err != nil {
		t.Fatal(err)
	}
	if mutRes.Persisted || !strings.Contains(mutRes.Forest.Source, "exact hp") {
		t.Fatalf("expected non-persisted trial mutation applying 'exact hp', got persisted=%v source=%q", mutRes.Persisted, mutRes.Forest.Source)
	}

	layoutBytes, _ := json.Marshal(snap0.Files[0].Layout)
	recFork := httptest.NewRecorder()
	mux.ServeHTTP(recFork, newProxyReq(t, http.MethodPost, "/api/workspaces/import", "bob@example.edu", map[string]any{
		"title":         "alice/lean-logic (Fork)",
		"activeFile":    "LeanLogic/Syntax.lean",
		"preservePaths": true,
		"files": []RawUploadFile{
			{Path: "LeanLogic/Soundness.lean", Content: mutRes.Forest.Source},
			{Path: "LeanLogic/Soundness.lean.proof-forest.json", Content: string(layoutBytes)},
			{Path: "LeanLogic/Syntax.lean", Content: fileMap["LeanLogic/Syntax.lean"]},
		},
	}))
	if recFork.Code != http.StatusCreated {
		t.Fatalf("application-layer fork import failed: %d %s", recFork.Code, recFork.Body.String())
	}
	var forkedSnap WorkspaceSnapshot
	if err := json.Unmarshal(recFork.Body.Bytes(), &forkedSnap); err != nil {
		t.Fatal(err)
	}
	if !forkedSnap.CanWrite || !randomWsIDRe.MatchString(forkedSnap.ID) || forkedSnap.Title != "alice/lean-logic (Fork)" {
		t.Fatalf("unexpected forked workspace snapshot: %+v", forkedSnap.WorkspaceMeta)
	}
}

func TestGitHubSubdirScopeAndSelfHostedUnlimitedWorkspaceLimits(t *testing.T) {
	files := make(map[string]string, 10)
	for i := 0; i < 3; i++ {
		files[fmt.Sprintf("Examples/SubA/Thm%d.lean", i)] = fmt.Sprintf("theorem sub_a_%d : True := trivial\n", i)
	}
	for i := 0; i < 5; i++ {
		files[fmt.Sprintf("Examples/SubB/Thm%d.lean", i)] = fmt.Sprintf("theorem sub_b_%d : True := trivial\n", i)
	}
	zipBytes := buildMockGitHubZip(t, "big-repo-main", "", files)

	mockClient := &http.Client{
		Transport: roundTripFunc(func(_ *http.Request) (*http.Response, error) {
			return &http.Response{
				StatusCode: http.StatusOK,
				Body:       io.NopCloser(bytes.NewReader(zipBytes)),
				Header:     make(http.Header),
			}, nil
		}),
	}

	// 1. Capped server (`MaxFilesPerWorkspace: 4`) rejects full 8-file repo with HTTP 413,
	//    but succeeds when scoped via `&dir=Examples/SubA` (3 files).
	_, cappedMux := newTestServer(
		t,
		t.TempDir(),
		WithStoreConfig(StoreConfig{
			MaxFilesPerWorkspace: 4,
			MaxWorkspaceBytes:    1 << 20,
		}),
		WithGitHubConfig(GitHubConfig{HTTPClient: mockClient}),
	)

	recFull := httptest.NewRecorder()
	cappedMux.ServeHTTP(recFull, newLoopbackReq(http.MethodGet, "/api/github/snapshot?repo=org/big-repo", nil, ""))
	if recFull.Code != http.StatusRequestEntityTooLarge {
		t.Fatalf("expected HTTP 413 when full repo exceeds MaxFilesPerWorkspace=4, got %d (%s)", recFull.Code, recFull.Body.String())
	}

	recScoped := httptest.NewRecorder()
	cappedMux.ServeHTTP(recScoped, newLoopbackReq(http.MethodGet, "/api/github/snapshot?repo=org/big-repo&dir=Examples/SubA", nil, ""))
	if recScoped.Code != http.StatusOK {
		t.Fatalf("expected scoped GitHub snapshot (?dir=Examples/SubA) to succeed, got %d (%s)", recScoped.Code, recScoped.Body.String())
	}
	var scopedSnap WorkspaceSnapshot
	if err := json.Unmarshal(recScoped.Body.Bytes(), &scopedSnap); err != nil {
		t.Fatal(err)
	}
	if len(scopedSnap.Files) != 3 || scopedSnap.Files[0].Path != "Thm0.lean" {
		t.Fatalf("expected 3 scoped files with unreferenced subdir prefix stripped, got %+v", scopedSnap.Files)
	}

	// 2. Self-hosted unlimited server (`MaxFilesPerWorkspace: -1, MaxWorkspaceBytes: -1`) opens and imports the full repo without cap errors.
	unlimSrv, unlimMux := newTestServer(
		t,
		t.TempDir(),
		WithStoreConfig(StoreConfig{
			MaxFilesPerWorkspace: -1,
			MaxWorkspaceBytes:    -1,
		}),
		WithGitHubConfig(GitHubConfig{HTTPClient: mockClient}),
	)

	recUnlim := httptest.NewRecorder()
	unlimMux.ServeHTTP(recUnlim, newLoopbackReq(http.MethodGet, "/api/github/snapshot?repo=org/big-repo", nil, ""))
	if recUnlim.Code != http.StatusOK {
		t.Fatalf("expected unlimited self-hosted server to open full repo, got %d (%s)", recUnlim.Code, recUnlim.Body.String())
	}
	var unlimSnap WorkspaceSnapshot
	if err := json.Unmarshal(recUnlim.Body.Bytes(), &unlimSnap); err != nil {
		t.Fatal(err)
	}
	if len(unlimSnap.Files) != 8 {
		t.Fatalf("expected all 8 proof files in unlimited mode, got %d", len(unlimSnap.Files))
	}

	// Verify Git worktree safety check on unlimited server also disables file-count and proof-byte caps while still blocking symlinks.
	workDir := t.TempDir()
	for i := 0; i < 6; i++ {
		if err := os.WriteFile(filepath.Join(workDir, fmt.Sprintf("F%d.lean", i)), []byte("theorem ok : True := trivial\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if unlimSrv.vcsEngine == nil {
		t.Fatal("expected vcsEngine to be initialized")
	}
	if err := unlimSrv.vcsEngine.VerifyWorktreeSafety(workDir, 0, 0); err != nil {
		t.Fatalf("expected unlimited vcsEngine.VerifyWorktreeSafety to succeed, got %v", err)
	}

	// Also verify `PROOF_FOREST_GIT_RESTRICT_HOSTS` blocks outbound GitHub snapshot fetches when github.com is not permitted.
	restrictedGuard := vcs.DefaultNetGuard("")
	if err := restrictedGuard.SetRestrictHostsCSV("gitlab.internal.edu"); err != nil {
		t.Fatal(err)
	}
	gf := newGitHubFetcher(nil)
	if _, _, err := gf.fetchArchiveBytes(context.Background(), restrictedGuard, "alice", "repo", "", 1<<20); err == nil {
		t.Fatal("expected RestrictHosts policy excluding github.com to reject GitHub archive fetch")
	}
}

func TestParseOptionalLimitEnv(t *testing.T) {
	t.Setenv("PF_TEST_LIM", "0")
	lim, unlim, set, err := prover.ParseOptionalLimitEnv("PF_TEST_LIM")
	if err != nil || !set || !unlim || lim != -1 {
		t.Fatalf("ParseOptionalLimitEnv('0') = (%d, %v, %v, %v), want (-1, true, true, nil)", lim, unlim, set, err)
	}

	t.Setenv("PF_TEST_LIM", "unlimited")
	lim, unlim, set, err = prover.ParseOptionalLimitEnv("PF_TEST_LIM")
	if err != nil || !set || !unlim || lim != -1 {
		t.Fatalf("ParseOptionalLimitEnv('unlimited') = (%d, %v, %v, %v), want (-1, true, true, nil)", lim, unlim, set, err)
	}

	t.Setenv("PF_TEST_LIM", "500")
	lim, unlim, set, err = prover.ParseOptionalLimitEnv("PF_TEST_LIM")
	if err != nil || !set || unlim || lim != 500 {
		t.Fatalf("ParseOptionalLimitEnv('500') = (%d, %v, %v, %v), want (500, false, true, nil)", lim, unlim, set, err)
	}

	t.Setenv("PF_TEST_LIM", "-5")
	if _, _, _, err := prover.ParseOptionalLimitEnv("PF_TEST_LIM"); err == nil {
		t.Fatal("expected negative limit value to return error")
	}
}

func TestOrthogonalProxyPublicPlaygroundVsPublicGitHubPolicy(t *testing.T) {
	zipBytes := buildMockGitHubZip(t, "demo-main", "", map[string]string{
		"Main.lean": "theorem ok : True := trivial\n",
	})
	var archiveFetches atomic.Int32
	mockClient := &http.Client{
		Transport: roundTripFunc(func(_ *http.Request) (*http.Response, error) {
			archiveFetches.Add(1)
			return &http.Response{
				StatusCode: http.StatusOK,
				Body:       io.NopCloser(bytes.NewReader(zipBytes)),
				Header:     make(http.Header),
			}, nil
		}),
	}

	// 1. Default `AUTH_MODE=proxy` with `AllowPublicPlayground: true` (`AllowUnauthenticated: nil`):
	//    - Anonymous external visitors CAN run `/api/elaborate` (for built-in samples & internal users' `Public Link` workspaces),
	//    - Anonymous `/api/status` advertises `policy.allowGitHubSnapshot == false`,
	//    - Anonymous `GET /api/github/snapshot` is rejected with 401 + `Sign in` remediation without touching GitHub,
	//    - Signed-in internal users (`alice@example.edu`) CAN open external GitHub snapshots normally.
	proxyAuth, err := NewAuthenticator(AuthConfig{
		Mode:                  AuthModeProxy,
		TrustedProxyCIDRs:     "127.0.0.1/32",
		AllowPublicPlayground: true,
		LoginURL:              "/oauth2/sign_in",
	})
	if err != nil {
		t.Fatal(err)
	}
	srvDefault, muxDefault := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithGitHubConfig(GitHubConfig{HTTPClient: mockClient}),
	)
	srvDefault.AddAllowedHosts("proof.example.edu")

	recGuestStatus := httptest.NewRecorder()
	muxDefault.ServeHTTP(recGuestStatus, newProxyReq(t, http.MethodGet, "/api/status", "", nil))
	if recGuestStatus.Code != http.StatusOK {
		t.Fatalf("guest /api/status failed: %d", recGuestStatus.Code)
	}
	var guestSt StatusResponse
	if err := json.Unmarshal(recGuestStatus.Body.Bytes(), &guestSt); err != nil {
		t.Fatal(err)
	}
	if !guestSt.CanExecute || guestSt.Policy == nil || guestSt.Policy.AllowGitHubSnapshot == nil || *guestSt.Policy.AllowGitHubSnapshot {
		t.Fatalf("expected guest in proxy mode to have CanExecute=true and Policy.AllowGitHubSnapshot=false, got canExecute=%v policy=%+v", guestSt.CanExecute, guestSt.Policy)
	}

	recGuestElab := httptest.NewRecorder()
	muxDefault.ServeHTTP(recGuestElab, newProxyReq(t, http.MethodPost, "/api/elaborate", "", map[string]string{
		"filename": "Sample.lean",
		"source":   "theorem guest_sample : True := trivial\n",
	}))
	if recGuestElab.Code != http.StatusOK {
		t.Fatalf("expected guest playground elaboration on shared/sample content to remain allowed, got %d", recGuestElab.Code)
	}

	recGuestGH := httptest.NewRecorder()
	muxDefault.ServeHTTP(recGuestGH, newProxyReq(t, http.MethodGet, "/api/github/snapshot?repo=alice/demo", "", nil))
	if recGuestGH.Code != http.StatusUnauthorized {
		t.Fatalf("expected guest GitHub snapshot in proxy mode to require sign-in (401), got %d (%s)", recGuestGH.Code, recGuestGH.Body.String())
	}
	var ghErr APIErrorResponse
	if err := json.Unmarshal(recGuestGH.Body.Bytes(), &ghErr); err != nil {
		t.Fatal(err)
	}
	if ghErr.Code != "github_auth_required" || ghErr.ActionLabel != "Sign in" || ghErr.ActionURL != "/oauth2/sign_in" {
		t.Fatalf("unexpected guest 401 actionable error payload: %+v", ghErr)
	}
	if got := archiveFetches.Load(); got != 0 {
		t.Fatalf("expected 0 outbound GitHub fetches for blocked unauthenticated guest, got %d", got)
	}

	recAliceStatus := httptest.NewRecorder()
	muxDefault.ServeHTTP(recAliceStatus, newProxyReq(t, http.MethodGet, "/api/status", "alice@example.edu", nil))
	var aliceSt StatusResponse
	_ = json.Unmarshal(recAliceStatus.Body.Bytes(), &aliceSt)
	if aliceSt.Policy != nil && aliceSt.Policy.AllowGitHubSnapshot != nil && !*aliceSt.Policy.AllowGitHubSnapshot {
		t.Fatalf("expected signed-in user to have allowGitHubSnapshot enabled, got policy=%+v", aliceSt.Policy)
	}

	recAliceGH := httptest.NewRecorder()
	muxDefault.ServeHTTP(recAliceGH, newProxyReq(t, http.MethodGet, "/api/github/snapshot?repo=alice/demo", "alice@example.edu", nil))
	if recAliceGH.Code != http.StatusOK {
		t.Fatalf("expected signed-in internal user to open GitHub snapshot, got %d (%s)", recAliceGH.Code, recAliceGH.Body.String())
	}

	// 2. Explicit opt-in (`AllowUnauthenticated: true` / `PROOF_FOREST_ALLOW_PUBLIC_GITHUB=true`) allows guest `?gh=` in proxy mode.
	allowTrue := true
	srvOptIn, muxOptIn := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithGitHubConfig(GitHubConfig{
			HTTPClient:           mockClient,
			AllowUnauthenticated: &allowTrue,
		}),
	)
	srvOptIn.AddAllowedHosts("proof.example.edu")

	recOptInGH := httptest.NewRecorder()
	muxOptIn.ServeHTTP(recOptInGH, newProxyReq(t, http.MethodGet, "/api/github/snapshot?repo=alice/demo", "", nil))
	if recOptInGH.Code != http.StatusOK {
		t.Fatalf("expected explicit AllowUnauthenticated=true to permit guest GitHub snapshot, got %d (%s)", recOptInGH.Code, recOptInGH.Body.String())
	}
}

func TestExtractScopedGitHubArchiveDeterministicPrefixAndElabFlightCancelIsolation(t *testing.T) {
	// 1. A repository containing both top-level `Examples/` and `src/Examples/` with `srcDir = "src"`
	//    must deterministically select `Examples/` (primary prefix) rather than merging both trees.
	dualTreeZip := buildMockGitHubZip(t, "repo-main", "", map[string]string{
		"lakefile.toml":          "name = \"Dual\"\nsrcDir = \"src\"\n",
		"Examples/TopDemo.lean":  "theorem top_demo : True := trivial\n",
		"src/Examples/Lib.lean":  "theorem lib_demo : True := trivial\n",
		"src/Core/CoreMain.lean": "theorem core_main : True := trivial\n",
	})
	exPrimary, err := extractScopedGitHubArchive(dualTreeZip, "Examples", 64, 1<<20)
	if err != nil {
		t.Fatalf("extractScopedGitHubArchive(Examples): %v", err)
	}
	if len(exPrimary.Entries) != 1 || exPrimary.Entries[0].Path != "TopDemo.lean" || exPrimary.EffectiveDir != "Examples" {
		t.Fatalf("expected deterministic selection of top-level Examples/ only, got dir=%q entries=%+v", exPrimary.EffectiveDir, exPrimary.Entries)
	}

	// When top-level `Core/` has no proof files, `dir=Core` falls back cleanly to `src/Core/`.
	exAlt, err := extractScopedGitHubArchive(dualTreeZip, "Core", 64, 1<<20)
	if err != nil {
		t.Fatalf("extractScopedGitHubArchive(Core): %v", err)
	}
	if len(exAlt.Entries) != 1 || exAlt.Entries[0].Path != "CoreMain.lean" || exAlt.EffectiveDir != "src/Core" {
		t.Fatalf("expected fallback to src/Core/ when top-level Core/ is absent, got dir=%q entries=%+v", exAlt.EffectiveDir, exAlt.Entries)
	}

	// 2. Canceling one caller in a coalesced cold-cache elaboration flight must NOT cancel remaining waiters,
	//    and canceling ALL waiters must evict the canceled flight cleanly so a fresh caller succeeds.
	started := make(chan struct{})
	releaseElab := make(chan struct{})
	var elabCalls atomic.Int32
	gatedAdapter := funcAdapter(func(ctx context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
		n := elabCalls.Add(1)
		if n == 1 {
			close(started)
			select {
			case <-releaseElab:
			case <-ctx.Done():
				return nil, ctx.Err()
			}
		}
		return syntheticForest(in.Filename, in.Source), nil
	})

	srv, mux := newTestServer(
		t,
		t.TempDir(),
		WithProverAdapter(gatedAdapter),
		WithEnableForestCache(true),
	)
	_ = srv

	ctxCancelEarly, cancelEarly := context.WithCancel(context.Background())
	var wg sync.WaitGroup
	wg.Add(2)

	var recCanceled, recSurvivor *httptest.ResponseRecorder
	go func() {
		defer wg.Done()
		body, _ := json.Marshal(map[string]string{
			"filename": "Shared.lean",
			"source":   "theorem shared_goal : True := trivial\n",
		})
		req := httptest.NewRequest(http.MethodPost, "http://127.0.0.1:8420/api/elaborate", bytes.NewReader(body)).WithContext(ctxCancelEarly)
		req.Header.Set("Content-Type", "application/json")
		recCanceled = httptest.NewRecorder()
		mux.ServeHTTP(recCanceled, req)
	}()

	<-started // Flight 1 is running inside the adapter

	go func() {
		defer wg.Done()
		body, _ := json.Marshal(map[string]string{
			"filename": "Shared.lean",
			"source":   "theorem shared_goal : True := trivial\n",
		})
		req := httptest.NewRequest(http.MethodPost, "http://127.0.0.1:8420/api/elaborate", bytes.NewReader(body))
		req.Header.Set("Content-Type", "application/json")
		recSurvivor = httptest.NewRecorder()
		mux.ServeHTTP(recSurvivor, req)
	}()

	time.Sleep(15 * time.Millisecond) // Let caller 2 join the in-flight elaboration
	cancelEarly()                     // Caller 1 disconnects early
	time.Sleep(10 * time.Millisecond)
	close(releaseElab) // Flight 1 completes for caller 2
	wg.Wait()

	if recSurvivor.Code != http.StatusOK {
		t.Fatalf("expected surviving waiter to receive 200 OK after sibling canceled, got %d (%s)", recSurvivor.Code, recSurvivor.Body.String())
	}
	if got := elabCalls.Load(); got != 1 {
		t.Fatalf("expected single coalesced adapter invocation for surviving waiter, got %d", got)
	}
}

type staticEnvAdapter struct {
	info prover.EnvironmentInfo
}

func (a staticEnvAdapter) Info(_ context.Context) prover.WorkerInfoResponse {
	return prover.WorkerInfoResponse{
		OK:              true,
		ProtocolVersion: prover.ProtocolVersion,
		Environment:     a.info,
		WorkerActive:    true,
		WorkerSlots:     1,
	}
}

func (a staticEnvAdapter) Elaborate(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
	f := syntheticForest(in.Filename, in.Source)
	f.EnvironmentID = a.info.ID
	return f, nil
}

func (a staticEnvAdapter) Mutate(_ context.Context, _ prover.DispatchContext, in prover.MutateInput) (*prover.MutateResponse, error) {
	f := syntheticForest(in.Request.Filename, in.Request.Source)
	f.EnvironmentID = a.info.ID
	return &prover.MutateResponse{Forest: f}, nil
}

func TestGitHubSubdirConfigProofFileSelectionAndMathlibEnvironmentAutoSelect(t *testing.T) {
	// Simulates a monorepo like `leanprover/lean4-samples` (`?dir=NaturalNumbers`) where:
	//   - `NaturalNumbers/lean-toolchain` and `NaturalNumbers/lakefile.toml` live inside the subdirectory,
	//   - Top-level `AdditionWorld.lean` / `MyNat.lean` are `import` + `/-! ... -/` umbrella files with 0 proofs,
	//   - Leaf files import `Mathlib.Tactic.Basic` and declare `lemma` / `theorem` proofs.
	monorepoZip := buildMockGitHubZip(t, "lean4-samples-main", "", map[string]string{
		"NaturalNumbers/lean-toolchain":              "leanprover/lean4:v4.7.0\n",
		"NaturalNumbers/lakefile.toml":               "name = \"NaturalNumbers\"\n",
		"NaturalNumbers/AdditionWorld.lean":          "import AdditionWorld.Level1\n/-!\n# Addition World\nNotice the lemma keyword.\n-/\n",
		"NaturalNumbers/MyNat.lean":                  "import MyNat.Definition\n",
		"NaturalNumbers/MyNat/Definition.lean":       "import Mathlib.Tactic.Basic\nnamespace MyNat\ninductive MyNat where\n| zero : MyNat\n| succ : MyNat → MyNat\n",
		"NaturalNumbers/AdditionWorld/Level1.lean":   "import MyNat.Definition\nlemma zero_add : True := by\n  trivial\n",
		"SubSrcProject/lean-toolchain":               "leanprover/lean4:v4.36.0\n",
		"SubSrcProject/lakefile.toml":                "name = \"SubSrcProject\"\nsrcDir = \"src\"\n",
		"SubSrcProject/src/SubSrcProject.lean":       "import SubSrcProject.Basic\n",
		"SubSrcProject/src/SubSrcProject/Basic.lean": "theorem sub_basic : True := trivial\n",
		"OlderStdProject/lean-toolchain":             "leanprover/lean4:v4.20.0\n",
		"OlderStdProject/Main.lean":                  "theorem old_std : True := trivial\n",
	})

	mockClient := &http.Client{
		Transport: roundTripFunc(func(_ *http.Request) (*http.Response, error) {
			return &http.Response{
				StatusCode: http.StatusOK,
				Body:       io.NopCloser(bytes.NewReader(monorepoZip)),
				Header:     make(http.Header),
			}, nil
		}),
	}

	reg := prover.NewRegistry()
	reg.SetDefaultEnvironmentID("lean4-4.37.1-proof-only")
	for _, env := range []prover.EnvironmentInfo{
		{
			ID:              "lean4-4.37.1-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean (version 4.37.1)",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyProofOnly,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
		{
			ID:              "lean4-4.37.1-mathlib",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean (version 4.37.1)",
			EngineMode:      "lean4-kernel",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyUnrestricted,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
		{
			ID:              "lean4-4.36.0-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4.36.0",
			EngineVersion:   "Lean (version 4.36.0)",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyProofOnly,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
	} {
		reg.RegisterLocalAdapter(staticEnvAdapter{info: env})
	}

	_, mux := newTestServer(
		t,
		t.TempDir(),
		WithProverRegistry(reg),
		WithGitHubConfig(GitHubConfig{HTTPClient: mockClient}),
	)

	// 1. `?dir=NaturalNumbers`: detects subdir `lean-toolchain`, skips 0-declaration `AdditionWorld.lean` / `MyNat.lean`,
	//    opens `AdditionWorld/Level1.lean`, and auto-selects `lean4-4.37.1-mathlib` with `autoEnvironmentReason`.
	recNN := httptest.NewRecorder()
	mux.ServeHTTP(recNN, newLoopbackReq(http.MethodGet, "/api/github/snapshot?repo=leanprover/lean4-samples&dir=NaturalNumbers", nil, ""))
	if recNN.Code != http.StatusOK {
		t.Fatalf("expected 200 OK for NaturalNumbers snapshot, got %d (%s)", recNN.Code, recNN.Body.String())
	}
	var nnSnap WorkspaceSnapshot
	if err := json.Unmarshal(recNN.Body.Bytes(), &nnSnap); err != nil {
		t.Fatal(err)
	}
	if nnSnap.GitHub == nil || nnSnap.GitHub.LeanToolchain != "leanprover/lean4:v4.7.0" {
		t.Fatalf("expected subdir lean-toolchain detected, got %+v", nnSnap.GitHub)
	}
	if nnSnap.ActiveFile != "AdditionWorld/Level1.lean" {
		t.Fatalf("expected proof-bearing file AdditionWorld/Level1.lean chosen over import-only index files, got %q", nnSnap.ActiveFile)
	}
	if nnSnap.EnvironmentID != "lean4-4.37.1-mathlib" || nnSnap.AutoEnvironmentReason != "import Mathlib · lean-toolchain v4.7.0 → 4.37.1" {
		t.Fatalf("expected Mathlib environment auto-selected with nearest-version fallback reason, got env=%q reason=%q",
			nnSnap.EnvironmentID, nnSnap.AutoEnvironmentReason)
	}
	if nnSnap.Forest == nil || nnSnap.Forest.EnvironmentID != "lean4-4.37.1-mathlib" {
		t.Fatalf("expected pre-elaborated forest to run on lean4-4.37.1-mathlib, got %+v", nnSnap.Forest)
	}

	// 2. `?dir=SubSrcProject`: strips subdir `lakefile.toml` `srcDir = "src"`, skips aggregator `SubSrcProject.lean`,
	//    opens `SubSrcProject/Basic.lean`, and matches `lean4-4.36.0-proof-only` from subdir `lean-toolchain`.
	recSub := httptest.NewRecorder()
	mux.ServeHTTP(recSub, newLoopbackReq(http.MethodGet, "/api/github/snapshot?repo=leanprover/lean4-samples&dir=SubSrcProject", nil, ""))
	if recSub.Code != http.StatusOK {
		t.Fatalf("expected 200 OK for SubSrcProject snapshot, got %d (%s)", recSub.Code, recSub.Body.String())
	}
	var subSnap WorkspaceSnapshot
	if err := json.Unmarshal(recSub.Body.Bytes(), &subSnap); err != nil {
		t.Fatal(err)
	}
	if subSnap.GitHub == nil || subSnap.GitHub.SrcDir != "src" {
		t.Fatalf("expected subdir lakefile srcDir='src' detected, got %+v", subSnap.GitHub)
	}
	if subSnap.ActiveFile != "SubSrcProject/Basic.lean" {
		t.Fatalf("expected SubSrcProject/Basic.lean selected after stripping nested src/, got %q (files=%+v)", subSnap.ActiveFile, subSnap.Files)
	}
	if subSnap.EnvironmentID != "lean4-4.36.0-proof-only" || subSnap.AutoEnvironmentReason != "lean-toolchain v4.36.0" {
		t.Fatalf("expected lean4-4.36.0-proof-only selected with reason 'lean-toolchain v4.36.0', got env=%q reason=%q",
			subSnap.EnvironmentID, subSnap.AutoEnvironmentReason)
	}

	// 3. `?dir=OlderStdProject`: `lean-toolchain` targets `v4.20.0` (not provisioned); selects SemVer-closest
	//    `lean4-4.36.0-proof-only` over default `4.37.1` and surfaces `"lean-toolchain v4.20.0 → 4.36.0"`.
	recOld := httptest.NewRecorder()
	mux.ServeHTTP(recOld, newLoopbackReq(http.MethodGet, "/api/github/snapshot?repo=leanprover/lean4-samples&dir=OlderStdProject", nil, ""))
	if recOld.Code != http.StatusOK {
		t.Fatalf("expected 200 OK for OlderStdProject snapshot, got %d (%s)", recOld.Code, recOld.Body.String())
	}
	var oldSnap WorkspaceSnapshot
	if err := json.Unmarshal(recOld.Body.Bytes(), &oldSnap); err != nil {
		t.Fatal(err)
	}
	if oldSnap.EnvironmentID != "lean4-4.36.0-proof-only" || oldSnap.AutoEnvironmentReason != "lean-toolchain v4.20.0 → 4.36.0" {
		t.Fatalf("expected SemVer-closest lean4-4.36.0-proof-only with fallback reason, got env=%q reason=%q",
			oldSnap.EnvironmentID, oldSnap.AutoEnvironmentReason)
	}
}

func TestGitHubUnauthConcurrencyIsolationAndOutboundDownloadSemaphore(t *testing.T) {
	demoZip := buildMockGitHubZip(t, "repo-main", "", map[string]string{
		"Main.lean": "theorem demo_ok : True := trivial\n",
	})

	var curDownloads atomic.Int32
	var maxObservedDownloads atomic.Int32
	blockDownloads := make(chan struct{})
	downloadEntered := make(chan string, 32)

	mockClient := &http.Client{
		Transport: roundTripFunc(func(req *http.Request) (*http.Response, error) {
			if strings.Contains(req.URL.Path, "/cached/repo/") {
				return &http.Response{
					StatusCode: http.StatusOK,
					Body:       io.NopCloser(bytes.NewReader(demoZip)),
					Header:     make(http.Header),
				}, nil
			}
			cur := curDownloads.Add(1)
			for {
				prev := maxObservedDownloads.Load()
				if cur <= prev || maxObservedDownloads.CompareAndSwap(prev, cur) {
					break
				}
			}
			downloadEntered <- req.URL.Path
			defer curDownloads.Add(-1)
			select {
			case <-blockDownloads:
			case <-req.Context().Done():
				return nil, req.Context().Err()
			}
			return &http.Response{
				StatusCode: http.StatusOK,
				Body:       io.NopCloser(bytes.NewReader(demoZip)),
				Header:     make(http.Header),
			}, nil
		}),
	}

	allowTrue := true
	proxyAuth, err := NewAuthenticator(AuthConfig{
		Mode:                  AuthModeProxy,
		TrustedProxyCIDRs:     "127.0.0.1/32",
		AllowPublicPlayground: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	srv, mux := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverAdapter(defaultMockAdapter()),
		WithGitHubConfig(GitHubConfig{
			HTTPClient:           mockClient,
			AllowUnauthenticated: &allowTrue,
		}),
	)
	srv.AddAllowedHosts("proof.example.edu")

	newGuestGHReq := func(clientIP, repoSpec string) *http.Request {
		r := httptest.NewRequest(http.MethodGet, "https://proof.example.edu/api/github/snapshot?repo="+repoSpec, nil)
		r.RemoteAddr = "127.0.0.1:44321"
		r.Header.Set("X-Forwarded-Proto", "https")
		r.Header.Set("X-Forwarded-For", clientIP)
		return r
	}

	// Pre-populate one cached repository before blocking slow downloads.
	recWarm := httptest.NewRecorder()
	mux.ServeHTTP(recWarm, newGuestGHReq("198.51.100.1", "cached/repo"))
	if recWarm.Code != http.StatusOK {
		t.Fatalf("expected warm cache populate 200 OK, got %d: %s", recWarm.Code, recWarm.Body.String())
	}

	// Create a public persisted workspace owned by `alice` to verify static workspace reads
	// do not share or starve behind slow unauthenticated `?gh=` snapshot downloads.
	recCreateWs := httptest.NewRecorder()
	mux.ServeHTTP(recCreateWs, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice@example.edu", map[string]any{
		"title": "Public Local Proof",
	}))
	if recCreateWs.Code != http.StatusCreated {
		t.Fatalf("alice create workspace failed: %d: %s", recCreateWs.Code, recCreateWs.Body.String())
	}
	var pubWs WorkspaceSnapshot
	_ = json.Unmarshal(recCreateWs.Body.Bytes(), &pubWs)
	recPubWs := httptest.NewRecorder()
	mux.ServeHTTP(recPubWs, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+pubWs.ID, "alice@example.edu", map[string]any{
		"visibility": VisibilityPublic,
	}))
	if recPubWs.Code != http.StatusOK {
		t.Fatalf("alice publish workspace failed: %d: %s", recPubWs.Code, recPubWs.Body.String())
	}

	// 1. Launch 4 unauthenticated `?gh=` requests from the SAME IP (`203.0.113.10`) plus 2 authenticated
	//    requests for distinct repositories (total 6 distinct cache-miss repos).
	//    - Outbound concurrent downloads must cap at `defaultGitHubMaxConcurrentDownloads` (4).
	//    - A 5th unauthenticated request from `203.0.113.10` must immediately return 429 + Retry-After: 1.
	//    - Static public workspace read from the SAME IP (`203.0.113.10`) must still succeed (200 OK)!
	//    - Cached repo request from a different IP (`203.0.113.99`) must return 200 OK immediately without waiting on downloadSem!
	var wg sync.WaitGroup
	guestRecs := make([]*httptest.ResponseRecorder, 4)
	for i := 0; i < 4; i++ {
		wg.Add(1)
		idx := i
		go func() {
			defer wg.Done()
			rec := httptest.NewRecorder()
			guestRecs[idx] = rec
			mux.ServeHTTP(rec, newGuestGHReq("203.0.113.10", fmt.Sprintf("org/guest-repo-%d", idx)))
		}()
	}

	// Wait until all 4 outbound download semaphore slots are occupied.
	for i := 0; i < defaultGitHubMaxConcurrentDownloads; i++ {
		select {
		case <-downloadEntered:
		case <-time.After(3 * time.Second):
			t.Fatalf("timed out waiting for download slot %d to enter", i)
		}
	}

	authRecs := make([]*httptest.ResponseRecorder, 2)
	for i := 0; i < 2; i++ {
		wg.Add(1)
		idx := i
		go func() {
			defer wg.Done()
			rec := httptest.NewRecorder()
			authRecs[idx] = rec
			mux.ServeHTTP(rec, newProxyReq(t, http.MethodGet, fmt.Sprintf("/api/github/snapshot?repo=org/auth-repo-%d", idx), "alice@example.edu", nil))
		}()
	}
	time.Sleep(25 * time.Millisecond)
	if got := curDownloads.Load(); got > defaultGitHubMaxConcurrentDownloads {
		t.Fatalf("outbound concurrent downloads exceeded semaphore cap %d: got %d", defaultGitHubMaxConcurrentDownloads, got)
	}

	// 5th unauthenticated request from `203.0.113.10` -> 429 Too Many Requests + Retry-After: 1.
	recPerIP429 := httptest.NewRecorder()
	mux.ServeHTTP(recPerIP429, newGuestGHReq("203.0.113.10", "org/fifth-from-same-ip"))
	if recPerIP429.Code != http.StatusTooManyRequests || recPerIP429.Header().Get("Retry-After") != "1" {
		t.Fatalf("expected 429 with Retry-After=1 on 5th unauthenticated request from same IP, got %d hdr=%v body=%s",
			recPerIP429.Code, recPerIP429.Header(), recPerIP429.Body.String())
	}
	var rateErr APIErrorResponse
	_ = json.Unmarshal(recPerIP429.Body.Bytes(), &rateErr)
	if rateErr.Code != "github_too_many_requests" {
		t.Fatalf("expected code=github_too_many_requests, got %+v", rateErr)
	}

	// Static public workspace read from the SAME IP (`203.0.113.10`) must NOT be starved by GitHub limiter!
	staticReq := httptest.NewRequest(http.MethodGet, "https://proof.example.edu/api/workspaces/"+pubWs.ID, nil)
	staticReq.RemoteAddr = "127.0.0.1:44321"
	staticReq.Header.Set("X-Forwarded-Proto", "https")
	staticReq.Header.Set("X-Forwarded-For", "203.0.113.10")
	recStatic := httptest.NewRecorder()
	mux.ServeHTTP(recStatic, staticReq)
	if recStatic.Code != http.StatusOK {
		t.Fatalf("expected static public workspace read to remain 200 OK while GitHub slots are full, got %d: %s",
			recStatic.Code, recStatic.Body.String())
	}

	// Cached GitHub snapshot from another IP (`203.0.113.99`) must bypass downloadSem and return 200 OK immediately!
	recCachedHit := httptest.NewRecorder()
	mux.ServeHTTP(recCachedHit, newGuestGHReq("203.0.113.99", "cached/repo"))
	if recCachedHit.Code != http.StatusOK {
		t.Fatalf("expected cached GitHub archive hit to succeed while downloadSem is full, got %d: %s",
			recCachedHit.Code, recCachedHit.Body.String())
	}

	// Release blocked downloads and verify all 6 queued/in-flight requests finish cleanly within semaphore cap.
	close(blockDownloads)
	wg.Wait()

	for i, rec := range guestRecs {
		if rec.Code != http.StatusOK {
			t.Fatalf("guest request %d failed: %d (%s)", i, rec.Code, rec.Body.String())
		}
	}
	for i, rec := range authRecs {
		if rec.Code != http.StatusOK {
			t.Fatalf("authenticated queued request %d failed: %d (%s)", i, rec.Code, rec.Body.String())
		}
	}
	if got := maxObservedDownloads.Load(); got > defaultGitHubMaxConcurrentDownloads {
		t.Fatalf("max observed concurrent outbound downloads = %d, want <= %d", got, defaultGitHubMaxConcurrentDownloads)
	}
}

func TestGitHubProofOnlySkipsIncompatibleTransitiveMathlibAndFullImports(t *testing.T) {
	mixedZip := buildMockGitHubZip(t, "mixed-repo-main", "", map[string]string{
		"MyNat/Defs.lean": "import Mathlib.Tactic.Basic\ndef myZero : Nat := 0\n",
		"Level1.lean":     "import MyNat.Defs\ntheorem level1_ok : True := trivial\n",
		"MetaTool.lean":   "import Lean\ntheorem meta_ok : True := trivial\n",
		"PureStd.lean":    "theorem pure_std_ok : True := trivial\n",
	})
	mockClient := &http.Client{
		Transport: roundTripFunc(func(_ *http.Request) (*http.Response, error) {
			return &http.Response{
				StatusCode: http.StatusOK,
				Body:       io.NopCloser(bytes.NewReader(mixedZip)),
				Header:     make(http.Header),
			}, nil
		}),
	}

	// 1. Standalone `worker-slim` deployment (only `proof-only` registered):
	//    - Transitive `Mathlib` import (`Level1.lean` -> `MyNat.Defs` -> `Mathlib.Tactic.Basic`) skips worker-slim (0 hits).
	//    - Direct `Lean` import (`MetaTool.lean`) skips worker-slim (0 hits).
	//    - Pure `Init`/`Std` file (`PureStd.lean`) inside the same repository elaborates normally (1 hit).
	var slimHits atomic.Int32
	slimAdapter := funcAdapter(func(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
		slimHits.Add(1)
		return syntheticForest(in.Filename, in.Source), nil
	})
	_, slimMux := newTestServer(
		t,
		t.TempDir(),
		WithProverAdapter(slimAdapter),
		WithGitHubConfig(GitHubConfig{HTTPClient: mockClient}),
	)

	recLevel1 := httptest.NewRecorder()
	slimMux.ServeHTTP(recLevel1, newLoopbackReq(http.MethodGet, "/api/github/snapshot?repo=org/mixed&file=Level1.lean", nil, ""))
	if recLevel1.Code != http.StatusOK {
		t.Fatalf("Level1 snapshot failed: %d (%s)", recLevel1.Code, recLevel1.Body.String())
	}
	var snapLevel1 WorkspaceSnapshot
	_ = json.Unmarshal(recLevel1.Body.Bytes(), &snapLevel1)
	if snapLevel1.Forest != nil || !strings.Contains(snapLevel1.ElaborationSkipped, "import Mathlib requires a Mathlib prover environment") {
		t.Fatalf("expected transitive Mathlib import to skip slim worker, got forest=%+v skipped=%q", snapLevel1.Forest, snapLevel1.ElaborationSkipped)
	}
	if slimHits.Load() != 0 {
		t.Fatalf("expected 0 slim worker hits on transitive Mathlib file, got %d", slimHits.Load())
	}

	recMeta := httptest.NewRecorder()
	slimMux.ServeHTTP(recMeta, newLoopbackReq(http.MethodGet, "/api/github/snapshot?repo=org/mixed&file=MetaTool.lean", nil, ""))
	var snapMeta WorkspaceSnapshot
	_ = json.Unmarshal(recMeta.Body.Bytes(), &snapMeta)
	if snapMeta.Forest != nil || !strings.Contains(snapMeta.ElaborationSkipped, "import Lean requires an unrestricted Full prover environment") {
		t.Fatalf("expected Lean metaprogramming import to skip slim worker, got forest=%+v skipped=%q", snapMeta.Forest, snapMeta.ElaborationSkipped)
	}
	if slimHits.Load() != 0 {
		t.Fatalf("expected 0 slim worker hits on Lean import file, got %d", slimHits.Load())
	}

	recPure := httptest.NewRecorder()
	slimMux.ServeHTTP(recPure, newLoopbackReq(http.MethodGet, "/api/github/snapshot?repo=org/mixed&file=PureStd.lean", nil, ""))
	var snapPure WorkspaceSnapshot
	_ = json.Unmarshal(recPure.Body.Bytes(), &snapPure)
	if snapPure.Forest == nil || snapPure.ElaborationSkipped != "" || slimHits.Load() != 1 {
		t.Fatalf("expected pure Std file in mixed repo to elaborate on slim worker (hits=1), got forest=%+v skipped=%q hits=%d",
			snapPure.Forest, snapPure.ElaborationSkipped, slimHits.Load())
	}

	// 2. Guest in `AUTH_MODE=proxy` (`AllowPublicPlayground` + `AllowUnauthenticated`) where `worker-mathlib`
	//    is provisioned but restricted to signed-in users: skips slim worker with `"Sign in to use Lean 4.37.1 · Mathlib."`.
	var guestSlimHits, guestMathlibHits atomic.Int32
	reg := prover.NewRegistry()
	reg.SetAllowUnrestricted(true)
	reg.SetDefaultEnvironmentID("lean4-4.37.1-proof-only")
	reg.RegisterLocalAdapter(countedStaticEnvAdapter{
		hits: &guestSlimHits,
		info: prover.EnvironmentInfo{
			ID:              "lean4-4.37.1-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean 4.37.1",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyProofOnly,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
	})
	reg.RegisterLocalAdapter(countedStaticEnvAdapter{
		hits: &guestMathlibHits,
		info: prover.EnvironmentInfo{
			ID:              "lean4-4.37.1-mathlib",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean 4.37.1",
			EngineMode:      "lean4-kernel",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyUnrestricted,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
	})

	allowTrue := true
	proxyAuth, err := NewAuthenticator(AuthConfig{
		Mode:                     AuthModeProxy,
		TrustedProxyCIDRs:        "127.0.0.1/32",
		AllowPublicPlayground:    true,
		AllowUnrestrictedWorkers: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	guestSrv, guestMux := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverRegistry(reg),
		WithGitHubConfig(GitHubConfig{
			HTTPClient:           mockClient,
			AllowUnauthenticated: &allowTrue,
		}),
	)
	guestSrv.AddAllowedHosts("proof.example.edu")

	recGuestMathlib := httptest.NewRecorder()
	guestMux.ServeHTTP(recGuestMathlib, newProxyReq(t, http.MethodGet, "/api/github/snapshot?repo=org/mixed&file=Level1.lean", "", nil))
	if recGuestMathlib.Code != http.StatusOK {
		t.Fatalf("guest Mathlib snapshot failed: %d (%s)", recGuestMathlib.Code, recGuestMathlib.Body.String())
	}
	var guestSnap WorkspaceSnapshot
	_ = json.Unmarshal(recGuestMathlib.Body.Bytes(), &guestSnap)
	if guestSnap.Forest != nil || guestSnap.ElaborationSkipped != "Sign in to use Lean 4.37.1 · Mathlib." {
		t.Fatalf("expected guest Mathlib snapshot to skip with sign-in message, got forest=%+v skipped=%q",
			guestSnap.Forest, guestSnap.ElaborationSkipped)
	}
	if guestSlimHits.Load() != 0 || guestMathlibHits.Load() != 0 {
		t.Fatalf("expected 0 worker hits (slim=%d mathlib=%d) on skipped guest Mathlib snapshot",
			guestSlimHits.Load(), guestMathlibHits.Load())
	}
}

type countedStaticEnvAdapter struct {
	info prover.EnvironmentInfo
	hits *atomic.Int32
}

func (a countedStaticEnvAdapter) Info(_ context.Context) prover.WorkerInfoResponse {
	return prover.WorkerInfoResponse{
		OK:              true,
		ProtocolVersion: prover.ProtocolVersion,
		Environment:     a.info,
		WorkerActive:    true,
		WorkerSlots:     1,
	}
}

func (a countedStaticEnvAdapter) Elaborate(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
	if a.hits != nil {
		a.hits.Add(1)
	}
	f := syntheticForest(in.Filename, in.Source)
	f.EnvironmentID = a.info.ID
	return f, nil
}

func (a countedStaticEnvAdapter) Mutate(_ context.Context, _ prover.DispatchContext, in prover.MutateInput) (*prover.MutateResponse, error) {
	if a.hits != nil {
		a.hits.Add(1)
	}
	f := syntheticForest(in.Request.Filename, in.Request.Source)
	f.EnvironmentID = a.info.ID
	return &prover.MutateResponse{Forest: f}, nil
}

func TestVerificationStoreZeroWorkerDeliveryFileSwitchEditFallbackAndBundleStore(t *testing.T) {
	const verifiedSHA = "1111111111111111111111111111111111111111"
	const unverifiedHeadSHA = "2222222222222222222222222222222222222222"

	fileASrc := "import Mathlib.Tactic\ntheorem a_verified : True := trivial\n"
	fileBSrc := "import Mathlib.Algebra.Group.Defs\ntheorem b_verified : True := trivial\n"
	headFileASrc := "import Mathlib.Tactic\ntheorem a_wip : True := by\n  sorry\n"

	verifiedZip := buildMockGitHubZip(t, "math-repo-"+verifiedSHA, verifiedSHA, map[string]string{
		"lakefile.toml":  "name = \"MathRepo\"\nsrcDir = \"src\"\n",
		"lean-toolchain": "leanprover/lean4:v4.37.1\n",
		"src/Main.lean":  fileASrc,
		"src/Sub.lean":   fileBSrc,
	})
	headZip := buildMockGitHubZip(t, "math-repo-"+unverifiedHeadSHA, unverifiedHeadSHA, map[string]string{
		"lakefile.toml":  "name = \"MathRepo\"\nsrcDir = \"src\"\n",
		"lean-toolchain": "leanprover/lean4:v4.37.1\n",
		"src/Main.lean":  headFileASrc,
		"src/Sub.lean":   fileBSrc,
	})

	mockClient := &http.Client{
		Transport: roundTripFunc(func(req *http.Request) (*http.Response, error) {
			if strings.HasSuffix(req.URL.Path, "/"+verifiedSHA) {
				return &http.Response{
					StatusCode: http.StatusOK,
					Body:       io.NopCloser(bytes.NewReader(verifiedZip)),
					Header:     make(http.Header),
				}, nil
			}
			return &http.Response{
				StatusCode: http.StatusOK,
				Body:       io.NopCloser(bytes.NewReader(headZip)),
				Header:     make(http.Header),
			}, nil
		}),
	}

	// Build a directory bundle matching `proof-forest verify --out <bundleDir>` format and load via `NewBundleVerificationStore`.
	bundleDir := t.TempDir()
	if err := os.MkdirAll(filepath.Join(bundleDir, "forests"), 0o755); err != nil {
		t.Fatal(err)
	}
	wantDigest := ComputeSnapshotFilesDigest([]WorkspaceFileEntry{
		{Path: "Main.lean", Source: fileASrc},
		{Path: "Sub.lean", Source: fileBSrc},
	})
	forestA := syntheticForest("Main.lean", fileASrc)
	forestA.EngineMode = "lean4-kernel"
	forestA.LeanVersion = "Lean 4.37.1"
	forestA.Trees[0].Name = "a_verified"

	forestB := syntheticForest("Sub.lean", fileBSrc)
	forestB.EngineMode = "lean4-kernel"
	forestB.LeanVersion = "Lean 4.37.1"
	forestB.Trees[0].Name = "b_verified"

	rawA, _ := json.Marshal(forestA)
	rawB, _ := json.Marshal(forestB)
	if err := os.WriteFile(filepath.Join(bundleDir, "forests", "a.json"), rawA, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(bundleDir, "forests", "b.json"), rawB, 0o644); err != nil {
		t.Fatal(err)
	}
	manifestObj := map[string]any{
		"schema":        "pf-verify-v1",
		"status":        "passed",
		"repo":          "org/math-repo",
		"commit":        verifiedSHA,
		"leanToolchain": "leanprover/lean4:v4.37.1",
		"leanVersion":   "Lean 4.37.1",
		"filesDigest":   wantDigest,
		"verifiedAt":    "2026-12-30T10:00:00Z",
		"files": []map[string]any{
			{
				"path":       "Main.lean",
				"sourceHash": prover.ComputeSourceHash(fileASrc),
				"forestFile": "forests/a.json",
			},
			{
				"path":       "Sub.lean",
				"sourceHash": prover.ComputeSourceHash(fileBSrc),
				"forestFile": "forests/b.json",
			},
		},
	}
	manifestRaw, _ := json.Marshal(manifestObj)
	if err := os.WriteFile(filepath.Join(bundleDir, "manifest.json"), manifestRaw, 0o644); err != nil {
		t.Fatal(err)
	}

	vStore, err := NewBundleVerificationStore(bundleDir)
	if err != nil {
		t.Fatalf("NewBundleVerificationStore: %v", err)
	}

	var slimHits, mathlibHits atomic.Int32
	reg := prover.NewRegistry()
	reg.SetAllowUnrestricted(true)
	reg.SetDefaultEnvironmentID("lean4-4.37.1-proof-only")
	reg.RegisterLocalAdapter(countedStaticEnvAdapter{
		hits: &slimHits,
		info: prover.EnvironmentInfo{
			ID:              "lean4-4.37.1-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean 4.37.1",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyProofOnly,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
	})
	reg.RegisterLocalAdapter(countedStaticEnvAdapter{
		hits: &mathlibHits,
		info: prover.EnvironmentInfo{
			ID:              "lean4-4.37.1-mathlib",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineVersion:   "Lean 4.37.1",
			EngineMode:      "lean4-kernel",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyUnrestricted,
			Capabilities:    prover.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
	})

	allowTrue := true
	proxyAuth, err := NewAuthenticator(AuthConfig{
		Mode:                     AuthModeProxy,
		TrustedProxyCIDRs:        "127.0.0.1/32",
		AllowPublicPlayground:    true,
		AllowUnrestrictedWorkers: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	srv, mux := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverRegistry(reg),
		WithVerificationStore(vStore),
		WithGitHubConfig(GitHubConfig{
			HTTPClient:           mockClient,
			AllowUnauthenticated: &allowTrue,
		}),
	)
	srv.AddAllowedHosts("proof.example.edu")

	// 1. Unauthenticated guest opens verified Mathlib commit (`?gh=org/math-repo@<verifiedSHA>`):
	//    serves pre-verified `a_verified` forest + `VerificationMeta` with ZERO worker invocations!
	recSnap := httptest.NewRecorder()
	mux.ServeHTTP(recSnap, newProxyReq(t, http.MethodGet, "/api/github/snapshot?repo=org/math-repo@"+verifiedSHA, "", nil))
	if recSnap.Code != http.StatusOK {
		t.Fatalf("expected verified snapshot 200 OK, got %d (%s)", recSnap.Code, recSnap.Body.String())
	}
	var snap WorkspaceSnapshot
	_ = json.Unmarshal(recSnap.Body.Bytes(), &snap)
	if snap.Forest == nil || len(snap.Forest.Trees) != 1 || snap.Forest.Trees[0].Name != "a_verified" {
		t.Fatalf("expected pre-verified Main.lean forest served from VerificationStore, got %+v", snap.Forest)
	}
	if snap.Verification == nil || snap.Verification.Commit != verifiedSHA || snap.Verification.FilesDigest != wantDigest {
		t.Fatalf("expected VerificationMeta populated on snapshot, got %+v", snap.Verification)
	}
	if slimHits.Load() != 0 || mathlibHits.Load() != 0 {
		t.Fatalf("expected 0 worker hits on pre-verified snapshot, got slim=%d mathlib=%d", slimHits.Load(), mathlibHits.Load())
	}

	// 2. Guest switches to `Sub.lean` unedited (`POST /api/elaborate` with `githubOrigin` + unmodified `workspaceFiles`):
	//    statelessly verifies `FilesDigest` + `SourceHash` and serves `b_verified` with ZERO worker invocations!
	recSwitch := httptest.NewRecorder()
	mux.ServeHTTP(recSwitch, newProxyReq(t, http.MethodPost, "/api/elaborate", "", map[string]any{
		"filename": "Sub.lean",
		"source":   fileBSrc,
		"workspaceFiles": map[string]string{
			"Main.lean": fileASrc,
		},
		"githubOrigin": map[string]string{
			"owner":  "org",
			"repo":   "math-repo",
			"ref":    verifiedSHA,
			"commit": verifiedSHA,
		},
	}))
	if recSwitch.Code != http.StatusOK {
		t.Fatalf("expected verified Sub.lean switch 200 OK, got %d (%s)", recSwitch.Code, recSwitch.Body.String())
	}
	var subForest prover.ProofForest
	_ = json.Unmarshal(recSwitch.Body.Bytes(), &subForest)
	if len(subForest.Trees) != 1 || subForest.Trees[0].Name != "b_verified" {
		t.Fatalf("expected pre-verified Sub.lean forest b_verified, got %+v", subForest)
	}
	if slimHits.Load() != 0 || mathlibHits.Load() != 0 {
		t.Fatalf("expected 0 worker hits on pre-verified file switch, got slim=%d mathlib=%d", slimHits.Load(), mathlibHits.Load())
	}

	// 3. Spoofing `githubOrigin` while modifying 1 character of source (and requesting restricted `lean4-4.37.1-mathlib`)
	//    MUST miss `VerificationStore` digest validation and enforce live `EnvironmentPolicy` (401 Unauthorized)!
	recTampered := httptest.NewRecorder()
	mux.ServeHTTP(recTampered, newProxyReq(t, http.MethodPost, "/api/elaborate", "", map[string]any{
		"environmentId": "lean4-4.37.1-mathlib",
		"filename":      "Sub.lean",
		"source":        fileBSrc + "-- 1-char edit\n",
		"workspaceFiles": map[string]string{
			"Main.lean": fileASrc,
		},
		"githubOrigin": map[string]string{
			"owner":  "org",
			"repo":   "math-repo",
			"commit": verifiedSHA,
		},
	}))
	if recTampered.Code != http.StatusUnauthorized {
		t.Fatalf("expected modified source with restricted mathlib env to enforce 401 policy, got %d (%s)",
			recTampered.Code, recTampered.Body.String())
	}
	if mathlibHits.Load() != 0 {
		t.Fatalf("expected 0 mathlib hits on rejected tampered request, got %d", mathlibHits.Load())
	}

	// 4. Guest opens unverified `HEAD` (`org/math-repo` without `@sha`):
	//    skips `proof-only` worker (`ElaborationSkipped`) AND surfaces `Verification.LatestVerifiedCommit == verifiedSHA`!
	recHead := httptest.NewRecorder()
	mux.ServeHTTP(recHead, newProxyReq(t, http.MethodGet, "/api/github/snapshot?repo=org/math-repo", "", nil))
	if recHead.Code != http.StatusOK {
		t.Fatalf("expected unverified HEAD snapshot 200 OK, got %d (%s)", recHead.Code, recHead.Body.String())
	}
	var headSnap WorkspaceSnapshot
	_ = json.Unmarshal(recHead.Body.Bytes(), &headSnap)
	if headSnap.Forest != nil || headSnap.ElaborationSkipped != "Sign in to use Lean 4.37.1 · Mathlib." {
		t.Fatalf("expected unverified Mathlib HEAD to skip futile proof-only elaboration, got forest=%+v skipped=%q",
			headSnap.Forest, headSnap.ElaborationSkipped)
	}
	if headSnap.Verification == nil || headSnap.Verification.LatestVerifiedCommit != verifiedSHA {
		t.Fatalf("expected LatestVerifiedCommit hint %s on unverified HEAD, got %+v", verifiedSHA, headSnap.Verification)
	}
	if slimHits.Load() != 0 || mathlibHits.Load() != 0 {
		t.Fatalf("expected 0 worker hits across entire VerificationStore scenario, got slim=%d mathlib=%d",
			slimHits.Load(), mathlibHits.Load())
	}

	// 5. When `AllowUnauthenticated` is false (default in `AUTH_MODE=proxy`), an unauthenticated guest
	//    cannot use `githubOrigin` on `POST /api/elaborate` to read external `VerificationStore` records.
	srvNoGuestGH, muxNoGuestGH := newTestServer(
		t,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverRegistry(reg),
		WithVerificationStore(vStore),
		WithGitHubConfig(GitHubConfig{HTTPClient: mockClient}),
	)
	srvNoGuestGH.AddAllowedHosts("proof.example.edu")

	recGuestBlockedOrigin := httptest.NewRecorder()
	muxNoGuestGH.ServeHTTP(recGuestBlockedOrigin, newProxyReq(t, http.MethodPost, "/api/elaborate", "", map[string]any{
		"filename": "Sub.lean",
		"source":   fileBSrc,
		"workspaceFiles": map[string]string{
			"Main.lean": fileASrc,
		},
		"githubOrigin": map[string]string{
			"owner":  "org",
			"repo":   "math-repo",
			"commit": verifiedSHA,
		},
	}))
	if recGuestBlockedOrigin.Code != http.StatusOK || slimHits.Load() != 1 {
		t.Fatalf("expected guest githubOrigin lookup bypassed when AllowUnauthenticated=false (falling back to proof-only slimHits=1), got code=%d slimHits=%d",
			recGuestBlockedOrigin.Code, slimHits.Load())
	}
}
