// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package proofforest_test

import (
	"bytes"
	"context"
	"encoding/json"
	"go/parser"
	"go/token"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"testing"

	pf "github.com/mobiusone-org/proof-forest/proofforest"
)

type stubEmbedAdapter struct{}

func (stubEmbedAdapter) Info(_ context.Context) pf.WorkerInfoResponse {
	return pf.WorkerInfoResponse{
		OK:              true,
		ProtocolVersion: pf.ProtocolVersion,
		WorkerActive:    true,
		WorkerSlots:     1,
		EngineMode:      "lean4-proof-only",
		LeanMode:        pf.PolicyProofOnly,
		Environment: pf.EnvironmentInfo{
			ID:              "lean4-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: pf.PolicyProofOnly,
			Capabilities:    pf.Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			Available:       true,
		},
	}
}

func (stubEmbedAdapter) Elaborate(_ context.Context, _ pf.DispatchContext, in pf.ElaborateInput) (*pf.ProofForest, error) {
	return &pf.ProofForest{
		Language:   "lean4",
		FileExt:    ".lean",
		Filename:   in.Filename,
		Source:     in.Source,
		SourceHash: pf.ComputeSourceHash(in.Source),
		EngineMode: "lean4-proof-only",
	}, nil
}

func (stubEmbedAdapter) Mutate(_ context.Context, _ pf.DispatchContext, _ pf.MutateInput) (*pf.MutateResponse, error) {
	return nil, pf.ErrMutateUnsupported
}

func TestPublicPackageNeverImportsLean(t *testing.T) {
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatalf("ReadDir: %v", err)
	}
	fset := token.NewFileSet()
	for _, ent := range entries {
		if ent.IsDir() || !strings.HasSuffix(ent.Name(), ".go") {
			continue
		}
		f, pErr := parser.ParseFile(fset, ent.Name(), nil, parser.ImportsOnly)
		if pErr != nil {
			t.Fatalf("ParseFile(%s): %v", ent.Name(), pErr)
		}
		for _, imp := range f.Imports {
			pathVal, _ := strconv.Unquote(imp.Path.Value)
			if strings.HasSuffix(pathVal, "/internal/lean") || strings.Contains(pathVal, "/internal/lean/") {
				t.Fatalf("proofforest/%s must remain prover-agnostic and never import %q", ent.Name(), pathVal)
			}
		}
	}
}

func TestPublicEmbeddingPackageAssetsAndOptions(t *testing.T) {
	order, snaps, err := pf.BuildSystemSampleSnapshots(pf.ExamplesFS())
	if err != nil || len(order) != 5 || len(snaps) != 5 {
		t.Fatalf("expected 5 built-in sample snapshots from ExamplesFS(), got len=%d err=%v", len(order), err)
	}

	auth, err := pf.NewAuthenticator(pf.AuthConfig{Mode: pf.AuthModeProxy})
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}

	srv, err := pf.NewServer(
		pf.WithWorkspacesDir(t.TempDir()),
		pf.WithAuthenticator(auth),
		pf.WithStoreConfig(pf.DefaultStoreConfig(pf.AuthModeProxy)),
		pf.WithProverAdapter(stubEmbedAdapter{}),
		pf.WithUIExtensionURL("/ext/host.js"),
		pf.WithSourceURL("https://git.example.test/org/proof-forest-embedded"),
		pf.WithStatusDecorator(func(_ *http.Request, p pf.Principal, st *pf.StatusResponse) {
			if p.Authenticated {
				st.SessionBadge = "Embedded"
			}
		}),
	)
	if err != nil {
		t.Fatalf("NewServer: %v", err)
	}
	t.Cleanup(func() { _ = srv.Shutdown(context.Background()) })
	srv.AddAllowedHosts("embedded.example.test")

	mux := http.NewServeMux()
	pf.RegisterDefaultRoutes(mux, srv)

	// 1. Embedded frontend assets serve cleanly while `embed.go` stays unexposed (`404`)
	recIndex := httptest.NewRecorder()
	reqIndex := httptest.NewRequest(http.MethodGet, "/", nil)
	reqIndex.Host = "embedded.example.test"
	mux.ServeHTTP(recIndex, reqIndex)
	if recIndex.Code != http.StatusOK || !strings.Contains(recIndex.Body.String(), "Proof Forest") {
		t.Fatalf("expected embedded index.html on GET /, got %d", recIndex.Code)
	}

	recEmbedGo := httptest.NewRecorder()
	reqEmbedGo := httptest.NewRequest(http.MethodGet, "/embed.go", nil)
	reqEmbedGo.Host = "embedded.example.test"
	mux.ServeHTTP(recEmbedGo, reqEmbedGo)
	if recEmbedGo.Code != http.StatusNotFound {
		t.Fatalf("expected GET /embed.go to return 404, got %d", recEmbedGo.Code)
	}

	// 2. `/api/status` reflects both `WithUIExtensionURL` and `WithStatusDecorator`
	recSt := httptest.NewRecorder()
	reqSt := httptest.NewRequest(http.MethodGet, "/api/status", nil)
	reqSt.Host = "embedded.example.test"
	reqSt.RemoteAddr = "127.0.0.1:41000"
	reqSt.Header.Set("X-Forwarded-Proto", "https")
	reqSt.Header.Set("X-Forwarded-User", "alice")
	mux.ServeHTTP(recSt, reqSt)
	if recSt.Code != http.StatusOK {
		t.Fatalf("GET /api/status failed: %d %s", recSt.Code, recSt.Body.String())
	}
	var st pf.StatusResponse
	if err := json.Unmarshal(recSt.Body.Bytes(), &st); err != nil {
		t.Fatalf("unmarshal status: %v", err)
	}
	if st.UIExtensionURL != "/ext/host.js" || st.SessionBadge != "Embedded" {
		t.Fatalf("unexpected decorated status: %+v", st)
	}
	if st.SourceURL != "https://git.example.test/org/proof-forest-embedded" || st.License != "AGPL-3.0-or-later" || st.Version == "" {
		t.Fatalf("expected WithSourceURL, license, and version in embedded /api/status, got %+v", st)
	}
}

// TestExternalGoModuleCanImplementStoreAndVault verifies via `go test` in an independent temporary
// Go module (`module example.com/downstream`) that zero `internal/` package restrictions block an
// external Go repository from implementing `proofforest.Store`, `proofforest.Vault`, and
// `proofforest.Authenticator` from scratch and booting the embedded Proof Forest server.
func TestExternalGoModuleCanImplementStoreAndVault(t *testing.T) {
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("runtime.Caller failed")
	}
	repoRoot := filepath.Clean(filepath.Join(filepath.Dir(thisFile), ".."))

	extDir := t.TempDir()
	goMod := "module example.com/downstream\n\ngo 1.25\n\nrequire github.com/mobiusone-org/proof-forest v0.0.0\n\nreplace github.com/mobiusone-org/proof-forest => " + filepath.ToSlash(repoRoot) + "\n"
	if err := os.WriteFile(filepath.Join(extDir, "go.mod"), []byte(goMod), 0o644); err != nil {
		t.Fatal(err)
	}

	extTestSrc := `package downstream_test

import (
	"bytes"
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"testing"

	pf "github.com/mobiusone-org/proof-forest/proofforest"
)

// Compile-time verification that an external module can implement Store, optional ForestCacheStore,
// Vault, and Authenticator from scratch using ONLY exported symbols in github.com/mobiusone-org/proof-forest/proofforest.
type externalStore struct {
	samples     map[string]pf.WorkspaceSnapshot
	order       []string
	cacheWrites int
}

var (
	_ pf.Store            = (*externalStore)(nil)
	_ pf.ForestCacheStore = (*externalStore)(nil)
)

func (s *externalStore) AllowPublicListing() bool { return true }
func (s *externalStore) GetWorkspaceMeta(_ context.Context, wsID string) (pf.WorkspaceMeta, bool, error) {
	if snap, ok := s.samples[wsID]; ok {
		return snap.WorkspaceMeta, true, nil
	}
	return pf.WorkspaceMeta{}, false, nil
}
func (s *externalStore) QueryWorkspaces(_ context.Context, p pf.Principal, _ pf.WorkspaceQueryOptions) (*pf.WorkspaceQueryResult, error) {
	out := make([]pf.WorkspaceMeta, 0, len(s.order))
	for _, id := range s.order {
		out = append(out, pf.AnnotateMetaForPrincipal(s.samples[id].WorkspaceMeta, p))
	}
	return &pf.WorkspaceQueryResult{Workspaces: out, Samples: out, PinnedIDs: []string{}, Total: len(out), SamplesTotal: len(out)}, nil
}
func (s *externalStore) GetUserWorkspacePrefs(_ context.Context, _ string) (pf.UserWorkspacePrefs, error) {
	return pf.UserWorkspacePrefs{PinnedIDs: []string{}, Recent: []pf.RecentWorkspaceRef{}}, nil
}
func (s *externalStore) UpdateUserWorkspacePrefs(ctx context.Context, uid string, _ pf.UserWorkspacePrefsUpdate) (pf.UserWorkspacePrefs, error) {
	return s.GetUserWorkspacePrefs(ctx, uid)
}
func (s *externalStore) ReadCachedWorkspaceForest(_ context.Context, _, _, _, _ string) (json.RawMessage, bool, error) {
	return nil, false, nil
}
func (s *externalStore) WriteCachedWorkspaceForest(_ context.Context, _ string, _ pf.ForestCacheEntry) error {
	s.cacheWrites++
	return nil
}
func (s *externalStore) SyncWorkspaceOwnerDisplay(_ context.Context, _, _, lbl string) (string, error) {
	return lbl, nil
}
func (s *externalStore) CreateWorkspaceWithEnvironment(_ context.Context, _, _, _, _, _ string) (*pf.WorkspaceSnapshot, error) {
	return nil, &pf.APIError{
		Status:      http.StatusForbidden,
		Message:     "Quota exceeded on external cloud store",
		Code:        "external_quota",
		ActionLabel: "Manage Plan",
		ActionURL:   "/account/plan",
	}
}
func (s *externalStore) ForkWorkspace(_ context.Context, _, _, _, _ string, _ []pf.BatchFileUpdate) (*pf.WorkspaceSnapshot, error) {
	return nil, pf.ErrWorkspaceConflict
}
func (s *externalStore) LoadWorkspace(_ context.Context, wsID string) (*pf.WorkspaceSnapshot, error) {
	if snap, ok := s.samples[wsID]; ok {
		cp := snap
		return &cp, nil
	}
	return nil, pf.ErrWorkspaceNotFound
}
func (s *externalStore) UpdateWorkspaceMetaWithEnvironment(_ context.Context, _, _, _, _ string, _ *string) (*pf.WorkspaceSnapshot, error) {
	return nil, pf.ErrStoreUnavailable
}
func (s *externalStore) DeleteWorkspace(_ context.Context, _ string) error { return nil }
func (s *externalStore) SaveFiles(_ context.Context, _ string, _ []pf.BatchFileUpdate, _ string, _ bool) (*pf.WorkspaceSnapshot, []string, error) {
	return nil, nil, pf.ErrWorkspaceConflict
}
func (s *externalStore) RenameEntry(_ context.Context, _, _, _ string) (*pf.WorkspaceSnapshot, string, error) {
	return nil, "", pf.ErrStoreUnavailable
}
func (s *externalStore) DeleteEntry(_ context.Context, _, _ string) (*pf.WorkspaceSnapshot, error) {
	return nil, pf.ErrStoreUnavailable
}
func (s *externalStore) ReadSourceMap(_ context.Context, wsID string) (map[string]string, error) {
	if snap, ok := s.samples[wsID]; ok {
		return pf.SourceMapFromEntries(snap.Files), nil
	}
	return nil, pf.ErrWorkspaceNotFound
}
func (s *externalStore) ImportEntries(_ context.Context, _, _, _ string, _ []pf.WorkspaceFileEntry) (*pf.WorkspaceSnapshot, error) {
	return nil, pf.ErrStoreUnavailable
}

type externalVault struct {
	saved []pf.CredentialSummary
}

var _ pf.Vault = (*externalVault)(nil)

func (v *externalVault) ListUserCredentials(_ context.Context, _ string) ([]pf.CredentialSummary, error) {
	return v.saved, nil
}
func (v *externalVault) ResolveUserCredential(_ context.Context, _, _ string, _ pf.AuthKind) (*pf.StoredUserCredential, error) {
	return nil, nil
}
func (v *externalVault) UpsertUserCredential(_ context.Context, rec pf.StoredUserCredential) (pf.CredentialSummary, error) {
	v.saved = append(v.saved, rec.CredentialSummary)
	return rec.CredentialSummary, nil
}
func (v *externalVault) DeleteUserCredential(_ context.Context, _, _ string) error { return nil }
func (v *externalVault) GetDeployKey(_ context.Context, _ string) (*pf.StoredDeployKey, error) {
	return nil, nil
}
func (v *externalVault) PutDeployKey(_ context.Context, k pf.StoredDeployKey, _ bool) (*pf.StoredDeployKey, error) {
	return &k, nil
}
func (v *externalVault) DeleteDeployKey(_ context.Context, _ string) error { return nil }

type externalAuth struct{}

var _ pf.Authenticator = externalAuth{}

func (externalAuth) Mode() string { return pf.AuthModeProxy }
func (externalAuth) ResolveActor(_ *http.Request) pf.RequestActor {
	return pf.RequestActor{Key: "user:ext-alice"}
}
func (externalAuth) ResolvePrincipal(_ *http.Request) (pf.Principal, error) {
	return pf.Principal{UserID: "ext-alice", DisplayLabel: "alice", Authenticated: true, CanPersist: true, CanExecute: true}, nil
}

type externalProverAdapter struct {
	info pf.EnvironmentInfo
}

func (a externalProverAdapter) Info(_ context.Context) pf.WorkerInfoResponse {
	return pf.WorkerInfoResponse{
		OK:              true,
		ProtocolVersion: pf.ProtocolVersion,
		WorkerActive:    true,
		WorkerSlots:     1,
		EngineMode:      a.info.EngineMode,
		Environment:     a.info,
	}
}

func (a externalProverAdapter) Elaborate(_ context.Context, _ pf.DispatchContext, in pf.ElaborateInput) (*pf.ProofForest, error) {
	return &pf.ProofForest{
		EnvironmentID: a.info.ID,
		Language:      a.info.Language,
		FileExt:       ".lean",
		Filename:      in.Filename,
		Source:        in.Source,
		SourceHash:    pf.ComputeSourceHash(in.Source),
		EngineMode:    a.info.EngineMode,
	}, nil
}

func (externalProverAdapter) Mutate(_ context.Context, _ pf.DispatchContext, _ pf.MutateInput) (*pf.MutateResponse, error) {
	return nil, pf.ErrMutateUnsupported
}

type externalVerificationStore struct {
	digest string
	hash   string
	raw    json.RawMessage
}

var _ pf.VerificationStore = (*externalVerificationStore)(nil)

func (vs *externalVerificationStore) LookupVerifiedForest(_ context.Context, q pf.VerificationLookupQuery) (*pf.VerificationLookupResult, bool, error) {
	if q.FilesDigest == vs.digest && q.SourceHash == vs.hash {
		return &pf.VerificationLookupResult{
			FilesDigest: vs.digest,
			SourceHash:  vs.hash,
			Forest:      vs.raw,
			Meta: &pf.VerificationMeta{
				Source:      "ci",
				Commit:      q.Commit,
				FilesDigest: vs.digest,
				LeanVersion: "Lean 4.37.1",
			},
		}, true, nil
	}
	return nil, false, nil
}

func TestDownstreamEmbedding(t *testing.T) {
	order, snaps, err := pf.BuildSystemSampleSnapshots(pf.ExamplesFS())
	if err != nil {
		t.Fatal(err)
	}
	st := &externalStore{samples: snaps, order: order}
	vt := &externalVault{}

	reg := pf.NewRegistry()
	reg.SetAllowUnrestricted(true)
	reg.SetDefaultEnvironmentID("lean4-mathlib")
	reg.RegisterLocalAdapter(externalProverAdapter{
		info: pf.EnvironmentInfo{
			ID:              "lean4-mathlib",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineMode:      "lean4-kernel",
			Extensions:      []string{".lean"},
			ExecutionPolicy: pf.PolicyUnrestricted,
			Capabilities:    pf.Capabilities{Diagnostics: true, Forest: true},
			Available:       true,
		},
	})
	reg.RegisterLocalAdapter(externalProverAdapter{
		info: pf.EnvironmentInfo{
			ID:              "lean4-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4.37.1",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: pf.PolicyProofOnly,
			Capabilities:    pf.Capabilities{Diagnostics: true, Forest: true},
			Available:       true,
		},
	})

	preSrc := "import Mathlib.Tactic\ntheorem pre_ok : True := trivial\n"
	preDigest := pf.ComputeSnapshotFilesDigest([]pf.WorkspaceFileEntry{{Path: "Pre.lean", Source: preSrc}})
	if preDigest != pf.ComputeSourceMapFilesDigest(map[string]string{"Pre.lean": preSrc}) {
		t.Fatalf("expected ComputeSnapshotFilesDigest and ComputeSourceMapFilesDigest to match")
	}
	preForestRaw, _ := json.Marshal(pf.ProofForest{
		EnvironmentID: "lean4-mathlib",
		Language:      "lean4",
		FileExt:       ".lean",
		Filename:      "Pre.lean",
		EngineMode:    "lean4-kernel",
		LeanVersion:   "Lean 4.37.1",
	})
	vs := &externalVerificationStore{
		digest: preDigest,
		hash:   pf.ComputeSourceHash(preSrc),
		raw:    preForestRaw,
	}

	srv, err := pf.NewServer(
		pf.WithAuthenticator(externalAuth{}),
		pf.WithStore(st),
		pf.WithVCSVault(vt),
		pf.WithProverRegistry(reg),
		pf.WithVerificationStore(vs),
		pf.WithEnvironmentPolicy(func(r *http.Request, p pf.Principal, env pf.EnvironmentInfo) *pf.EnvironmentRestriction {
			if p.Authenticated && env.ExecutionPolicy == pf.PolicyUnrestricted && (r == nil || r.Header.Get("X-Tier") != "pro") {
				return &pf.EnvironmentRestriction{
					Badge:   "MATHLIB · PRO",
					Message: "Mathlib requires Pro tier.",
					Err: &pf.APIError{
						Status:      http.StatusForbidden,
						Code:        "pro_tier_required",
						Message:     "Mathlib requires Pro tier.",
						ActionLabel: "Upgrade",
						ActionURL:   "/account/upgrade",
					},
				}
			}
			return nil
		}),
	)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = srv.Shutdown(context.Background()) }()
	mux := http.NewServeMux()
	pf.RegisterDefaultRoutes(mux, srv)

	// Verify WithEnvironmentPolicy status decoration + default environment fallback
	recSt := httptest.NewRecorder()
	reqSt := httptest.NewRequest(http.MethodGet, "/api/status", nil)
	reqSt.Host = "127.0.0.1:8420"
	mux.ServeHTTP(recSt, reqSt)
	if recSt.Code != http.StatusOK {
		t.Fatalf("GET /api/status failed: %d: %s", recSt.Code, recSt.Body.String())
	}
	var stRes pf.StatusResponse
	_ = json.Unmarshal(recSt.Body.Bytes(), &stRes)
	if stRes.DefaultEnvironmentID != "lean4-proof-only" || stRes.LeanMode != pf.PolicyProofOnly {
		t.Fatalf("expected /api/status fallback to lean4-proof-only, got %+v", stRes)
	}

	// Verify WithEnvironmentPolicy execution rejection with structured APIError
	recElabBlocked := httptest.NewRecorder()
	reqElabBlocked := httptest.NewRequest(http.MethodPost, "/api/elaborate", bytes.NewBufferString("{\"environmentId\":\"lean4-mathlib\",\"filename\":\"Main.lean\",\"source\":\"theorem t : True := trivial\"}"))
	reqElabBlocked.Host = "127.0.0.1:8420"
	reqElabBlocked.Header.Set("Content-Type", "application/json")
	mux.ServeHTTP(recElabBlocked, reqElabBlocked)
	if recElabBlocked.Code != http.StatusForbidden {
		t.Fatalf("expected 403 pro_tier_required on restricted elaborate, got %d: %s", recElabBlocked.Code, recElabBlocked.Body.String())
	}
	var elabErr pf.APIErrorResponse
	_ = json.Unmarshal(recElabBlocked.Body.Bytes(), &elabErr)
	if elabErr.Code != "pro_tier_required" || elabErr.ActionURL != "/account/upgrade" {
		t.Fatalf("unexpected restricted elaborate error payload: %+v", elabErr)
	}

	// Verify actionable error propagation from external Store
	recCreate := httptest.NewRecorder()
	reqCreate := httptest.NewRequest(http.MethodPost, "/api/workspaces", bytes.NewBufferString("{\"title\":\"Demo\"}"))
	reqCreate.Host = "127.0.0.1:8420"
	reqCreate.Header.Set("Content-Type", "application/json")
	mux.ServeHTTP(recCreate, reqCreate)
	if recCreate.Code != http.StatusForbidden {
		t.Fatalf("expected 403 actionable error, got %d: %s", recCreate.Code, recCreate.Body.String())
	}
	var apiErr pf.APIErrorResponse
	_ = json.Unmarshal(recCreate.Body.Bytes(), &apiErr)
	if apiErr.Code != "external_quota" || apiErr.ActionURL != "/account/plan" {
		t.Fatalf("unexpected actionable error payload: %+v", apiErr)
	}

	// Verify custom external Vault via HTTP
	recCred := httptest.NewRecorder()
	reqCred := httptest.NewRequest(http.MethodPut, "/api/git/credentials", bytes.NewBufferString("{\"host\":\"github.com\",\"kind\":\"pat\",\"secret\":\"ghp_external_12345678\"}"))
	reqCred.Host = "127.0.0.1:8420"
	reqCred.Header.Set("Content-Type", "application/json")
	mux.ServeHTTP(recCred, reqCred)
	if recCred.Code != http.StatusOK || len(vt.saved) != 1 {
		t.Fatalf("expected externalVault upsert 200 OK, got %d: %s", recCred.Code, recCred.Body.String())
	}

	// Verify WithVerificationStore serves pre-verified Mathlib commit on clean read-only file switch even for non-Pro principal
	recPreElab := httptest.NewRecorder()
	prePayload, _ := json.Marshal(map[string]any{
		"filename": "Pre.lean",
		"source":   preSrc,
		"githubOrigin": pf.GitHubOriginHint{
			Owner:  "org",
			Repo:   "mathlib-proj",
			Commit: "0123456789abcdef0123456789abcdef01234567",
		},
	})
	reqPreElab := httptest.NewRequest(http.MethodPost, "/api/elaborate", bytes.NewReader(prePayload))
	reqPreElab.Host = "127.0.0.1:8420"
	reqPreElab.Header.Set("Content-Type", "application/json")
	mux.ServeHTTP(recPreElab, reqPreElab)
	if recPreElab.Code != http.StatusOK {
		t.Fatalf("expected pre-verified elaborate 200 OK for non-Pro reader, got %d: %s", recPreElab.Code, recPreElab.Body.String())
	}
}
`
	if err := os.WriteFile(filepath.Join(extDir, "embed_test.go"), []byte(extTestSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	cmd := exec.Command("go", "test", "-v", ".")
	cmd.Dir = extDir
	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out
	if err := cmd.Run(); err != nil {
		t.Fatalf("external Go module compilation/test failed: %v\noutput:\n%s", err, out.String())
	}
}
