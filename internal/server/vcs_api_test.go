// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os/exec"
	"path/filepath"
	"sync"
	"testing"

	"github.com/mobiusone-org/proof-forest/internal/vcs"
)

func TestGitWorkspaceAPISmokeAndAuthBoundary(t *testing.T) {
	if !vcs.DetectGit() {
		t.Skip("git binary not installed")
	}

	rootFS, webSub := fixtureAssetsFS(t)
	proxyAuth, err := NewAuthenticator(AuthConfig{Mode: AuthModeProxy})
	if err != nil {
		t.Fatal(err)
	}

	bareUpstream := filepath.Join(t.TempDir(), "smoke.git")
	if out, gErr := exec.Command("git", "init", "--bare", "--initial-branch=main", bareUpstream).CombinedOutput(); gErr != nil {
		t.Fatalf("git init --bare: %v (%s)", gErr, string(out))
	}
	remoteURL := "file://" + bareUpstream

	srv, err := NewWithWorkspaces(
		rootFS,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverAdapter(defaultMockAdapter()),
		WithVCSConfig(VCSConfig{
			AllowFileProtocol: true,
			MasterKeyRaw:      "test-master-key",
		}),
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces: %v", err)
	}
	srv.AddAllowedHosts("proof.example.edu")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	// Alice creates a workspace, initializes Git, commits, and pushes.
	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice@example.edu", map[string]string{
		"title": "Alice Git Workspace",
	}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("create workspace: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var aliceSnap WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &aliceSnap)

	recInit := httptest.NewRecorder()
	mux.ServeHTTP(recInit, newProxyReq(t, http.MethodPost, "/api/workspaces/"+aliceSnap.ID+"/git/init", "alice@example.edu", map[string]any{
		"remoteUrl": remoteURL,
	}))
	if recInit.Code != http.StatusOK {
		t.Fatalf("git/init: %d %s", recInit.Code, recInit.Body.String())
	}

	recCommit := httptest.NewRecorder()
	mux.ServeHTTP(recCommit, newProxyReq(t, http.MethodPost, "/api/workspaces/"+aliceSnap.ID+"/git/commit", "alice@example.edu", map[string]any{
		"message": "Initial commit",
	}))
	if recCommit.Code != http.StatusOK {
		t.Fatalf("git/commit: %d %s", recCommit.Code, recCommit.Body.String())
	}

	recPush := httptest.NewRecorder()
	mux.ServeHTTP(recPush, newProxyReq(t, http.MethodPost, "/api/workspaces/"+aliceSnap.ID+"/git/sync", "alice@example.edu", map[string]any{
		"mode": "push",
	}))
	if recPush.Code != http.StatusOK {
		t.Fatalf("git/sync push: %d %s", recPush.Code, recPush.Body.String())
	}

	// Another user cannot mutate Alice's Git workspace, even when shared read-only (`unlisted`).
	mux.ServeHTTP(httptest.NewRecorder(), newProxyReq(t, http.MethodPatch, "/api/workspaces/"+aliceSnap.ID, "alice@example.edu", map[string]string{
		"visibility": "unlisted",
	}))
	recBobCommit := httptest.NewRecorder()
	mux.ServeHTTP(recBobCommit, newProxyReq(t, http.MethodPost, "/api/workspaces/"+aliceSnap.ID+"/git/commit", "bob@example.edu", map[string]string{
		"message": "unauthorized",
	}))
	if recBobCommit.Code != http.StatusForbidden {
		t.Fatalf("expected 403 on non-owner Git mutation, got %d", recBobCommit.Code)
	}

	// Bob can clone into his own workspace independently.
	recBobClone := httptest.NewRecorder()
	mux.ServeHTTP(recBobClone, newProxyReq(t, http.MethodPost, "/api/workspaces/clone", "bob@example.edu", map[string]any{
		"remoteUrl": remoteURL,
	}))
	if recBobClone.Code != http.StatusCreated {
		t.Fatalf("Bob clone: %d %s", recBobClone.Code, recBobClone.Body.String())
	}
}

func TestGitRestrictHostsEnforcedOnServerAndCredentialsAPI(t *testing.T) {
	rootFS, webSub := fixtureAssetsFS(t)
	proxyAuth, err := NewAuthenticator(AuthConfig{Mode: AuthModeProxy})
	if err != nil {
		t.Fatal(err)
	}

	// Malformed wildcard restrict list fails server initialization immediately.
	if _, badErr := NewWithWorkspaces(
		rootFS,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverAdapter(defaultMockAdapter()),
		WithVCSConfig(VCSConfig{
			RestrictGitHostsCSV: "*",
			MasterKeyRaw:        "test-master-key",
		}),
	); badErr == nil {
		t.Fatalf("expected malformed RestrictGitHostsCSV='*' to fail server startup")
	}

	srv, err := NewWithWorkspaces(
		rootFS,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverAdapter(defaultMockAdapter()),
		WithVCSConfig(VCSConfig{
			RestrictGitHostsCSV: "github.com,gitlab.lab.ac.jp",
			MasterKeyRaw:        "test-master-key",
		}),
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces: %v", err)
	}
	srv.AddAllowedHosts("proof.example.edu")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	// Disallowed host rejected on credential upsert (`403`)
	recDeniedCred := httptest.NewRecorder()
	mux.ServeHTTP(recDeniedCred, newProxyReq(t, http.MethodPut, "/api/git/credentials", "alice@example.edu", map[string]any{
		"host":   "bitbucket.org",
		"kind":   "pat",
		"secret": "secret-token-1234",
	}))
	if recDeniedCred.Code != http.StatusForbidden {
		t.Fatalf("expected 403 for disallowed Git credential host, got %d: %s", recDeniedCred.Code, recDeniedCred.Body.String())
	}

	// Disallowed host rejected on clone (`403`)
	recDeniedClone := httptest.NewRecorder()
	mux.ServeHTTP(recDeniedClone, newProxyReq(t, http.MethodPost, "/api/workspaces/clone", "alice@example.edu", map[string]any{
		"remoteUrl": "https://bitbucket.org/org/repo.git",
	}))
	if recDeniedClone.Code != http.StatusForbidden {
		t.Fatalf("expected 403 for disallowed Git clone host, got %d: %s", recDeniedClone.Code, recDeniedClone.Body.String())
	}

	// Allowed host succeeds on credential upsert (`200`)
	recAllowedCred := httptest.NewRecorder()
	mux.ServeHTTP(recAllowedCred, newProxyReq(t, http.MethodPut, "/api/git/credentials", "alice@example.edu", map[string]any{
		"host":   "gitlab.lab.ac.jp",
		"kind":   "pat",
		"secret": "glpat-lab-token-1234",
	}))
	if recAllowedCred.Code != http.StatusOK {
		t.Fatalf("expected 200 for allowed Git credential host, got %d: %s", recAllowedCred.Code, recAllowedCred.Body.String())
	}
}

func TestGuestPlaygroundStatusExposesGitDetectedWithoutAmbientLeak(t *testing.T) {
	if !vcs.DetectGit() {
		t.Skip("git binary not installed")
	}

	rootFS, webSub := fixtureAssetsFS(t)
	openProxyAuth, err := NewAuthenticator(AuthConfig{
		Mode:                  AuthModeProxy,
		AllowPublicPlayground: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	srv, err := NewWithWorkspaces(
		rootFS,
		t.TempDir(),
		WithAuthenticator(openProxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverAdapter(defaultMockAdapter()),
		WithVCSConfig(VCSConfig{MasterKeyRaw: "test-master-key"}),
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces: %v", err)
	}
	srv.AddAllowedHosts("proof.example.edu")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	recGuest := httptest.NewRecorder()
	mux.ServeHTTP(recGuest, newProxyReq(t, http.MethodGet, "/api/status", "", nil))
	if recGuest.Code != http.StatusOK {
		t.Fatalf("guest /api/status: %d %s", recGuest.Code, recGuest.Body.String())
	}
	var st StatusResponse
	if err := json.Unmarshal(recGuest.Body.Bytes(), &st); err != nil {
		t.Fatalf("decode guest status: %v", err)
	}
	if !st.CanExecute || st.CanPersist {
		t.Fatalf("expected guest playground canExecute=true canPersist=false, got %+v", st)
	}
	if !st.GitDetected || st.GitAmbientEnabled {
		t.Fatalf("expected guest playground gitDetected=true gitAmbientEnabled=false, got %+v", st)
	}
}

type mockCustomVault struct {
	mu          sync.Mutex
	creds       map[string]vcs.StoredUserCredential
	deployKeys  map[string]vcs.StoredDeployKey
	seenCtxKeys int
	nextErr     error
}

type testTraceCtxKey struct{}

func (v *mockCustomVault) observe(ctx context.Context) error {
	v.mu.Lock()
	defer v.mu.Unlock()
	if ctx != nil && ctx.Value(testTraceCtxKey{}) == "traced-req" {
		v.seenCtxKeys++
	}
	if v.nextErr != nil {
		err := v.nextErr
		v.nextErr = nil
		return err
	}
	return nil
}

func (v *mockCustomVault) ListUserCredentials(ctx context.Context, ownerID string) ([]vcs.CredentialSummary, error) {
	if err := v.observe(ctx); err != nil {
		return nil, err
	}
	v.mu.Lock()
	defer v.mu.Unlock()
	var out []vcs.CredentialSummary
	for _, c := range v.creds {
		if c.OwnerID == ownerID {
			out = append(out, c.CredentialSummary)
		}
	}
	return out, nil
}

func (v *mockCustomVault) ResolveUserCredential(ctx context.Context, ownerID, host string, kind vcs.AuthKind) (*vcs.StoredUserCredential, error) {
	if err := v.observe(ctx); err != nil {
		return nil, err
	}
	v.mu.Lock()
	defer v.mu.Unlock()
	for _, c := range v.creds {
		if c.OwnerID == ownerID && c.Host == host && c.Kind == kind {
			cp := c
			return &cp, nil
		}
	}
	return nil, nil
}

func (v *mockCustomVault) UpsertUserCredential(ctx context.Context, rec vcs.StoredUserCredential) (vcs.CredentialSummary, error) {
	if err := v.observe(ctx); err != nil {
		return vcs.CredentialSummary{}, err
	}
	v.mu.Lock()
	defer v.mu.Unlock()
	if v.creds == nil {
		v.creds = make(map[string]vcs.StoredUserCredential)
	}
	key := rec.OwnerID + ":" + rec.Host + ":" + string(rec.Kind)
	if prev, ok := v.creds[key]; ok {
		rec.ID = prev.ID
	}
	v.creds[key] = rec
	return rec.CredentialSummary, nil
}

func (v *mockCustomVault) DeleteUserCredential(ctx context.Context, ownerID, credID string) error {
	if err := v.observe(ctx); err != nil {
		return err
	}
	v.mu.Lock()
	defer v.mu.Unlock()
	for k, c := range v.creds {
		if c.OwnerID == ownerID && c.ID == credID {
			delete(v.creds, k)
			return nil
		}
	}
	return vcs.ErrCredentialNotFound
}

func (v *mockCustomVault) GetDeployKey(ctx context.Context, wsID string) (*vcs.StoredDeployKey, error) {
	if err := v.observe(ctx); err != nil {
		return nil, err
	}
	v.mu.Lock()
	defer v.mu.Unlock()
	if dk, ok := v.deployKeys[wsID]; ok {
		cp := dk
		return &cp, nil
	}
	return nil, nil
}

func (v *mockCustomVault) PutDeployKey(ctx context.Context, key vcs.StoredDeployKey, overwrite bool) (*vcs.StoredDeployKey, error) {
	if err := v.observe(ctx); err != nil {
		return nil, err
	}
	v.mu.Lock()
	defer v.mu.Unlock()
	if v.deployKeys == nil {
		v.deployKeys = make(map[string]vcs.StoredDeployKey)
	}
	if prev, ok := v.deployKeys[key.WorkspaceID]; ok && !overwrite {
		cp := prev
		return &cp, nil
	}
	v.deployKeys[key.WorkspaceID] = key
	cp := key
	return &cp, nil
}

func (v *mockCustomVault) DeleteDeployKey(ctx context.Context, wsID string) error {
	if err := v.observe(ctx); err != nil {
		return err
	}
	v.mu.Lock()
	defer v.mu.Unlock()
	delete(v.deployKeys, wsID)
	return nil
}

type faultInjectingStore struct {
	Store
	mu          sync.Mutex
	seenCtxKeys int
	createErr   error
	saveErr     error
	metaErr     error
}

func (s *faultInjectingStore) recordCtx(ctx context.Context) {
	if ctx != nil && ctx.Value(testTraceCtxKey{}) == "traced-req" {
		s.mu.Lock()
		s.seenCtxKeys++
		s.mu.Unlock()
	}
}

func (s *faultInjectingStore) GetWorkspaceMeta(ctx context.Context, wsID string) (WorkspaceMeta, bool, error) {
	s.recordCtx(ctx)
	s.mu.Lock()
	err := s.metaErr
	s.mu.Unlock()
	if err != nil {
		return WorkspaceMeta{}, false, err
	}
	return s.Store.GetWorkspaceMeta(ctx, wsID)
}

func (s *faultInjectingStore) CreateWorkspaceWithEnvironment(ctx context.Context, ownerID, title, envID, starterPath, starterSource string) (*WorkspaceSnapshot, error) {
	s.recordCtx(ctx)
	s.mu.Lock()
	err := s.createErr
	s.mu.Unlock()
	if err != nil {
		return nil, err
	}
	return s.Store.CreateWorkspaceWithEnvironment(ctx, ownerID, title, envID, starterPath, starterSource)
}

func (s *faultInjectingStore) SaveFiles(ctx context.Context, wsID string, updates []BatchFileUpdate, activeFile string, setActive bool) (*WorkspaceSnapshot, []string, error) {
	s.recordCtx(ctx)
	s.mu.Lock()
	err := s.saveErr
	s.mu.Unlock()
	if err != nil {
		return nil, nil, err
	}
	return s.Store.SaveFiles(ctx, wsID, updates, activeFile, setActive)
}

func TestCustomVaultAndStoreErrorContextContracts(t *testing.T) {
	rootFS, webSub := fixtureAssetsFS(t)
	proxyAuth, err := NewAuthenticator(AuthConfig{Mode: AuthModeProxy})
	if err != nil {
		t.Fatal(err)
	}
	baseStore, err := NewWorkspaceStore(rootFS, t.TempDir(), StoreConfig{SharedMode: true})
	if err != nil {
		t.Fatal(err)
	}
	customStore := &faultInjectingStore{Store: baseStore}
	customVault := &mockCustomVault{}

	srv, err := NewWithWorkspaces(
		rootFS,
		"",
		WithAuthenticator(proxyAuth),
		WithStore(customStore),
		WithVCSVault(customVault),
		WithProverAdapter(defaultMockAdapter()),
		WithStatusDecorator(func(_ *http.Request, p Principal, st *StatusResponse) {
			if p.Authenticated {
				st.SessionBadge = "Pro"
				disallowManual := false
				st.Policy = &UIPolicy{AllowManualGitCredentials: &disallowManual}
			}
		}),
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces with custom Store & Vault: %v", err)
	}
	srv.AddAllowedHosts("proof.example.edu")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	withTrace := func(r *http.Request) *http.Request {
		return r.WithContext(context.WithValue(r.Context(), testTraceCtxKey{}, "traced-req"))
	}

	// 1. WithStatusDecorator injects declarative policy & badge into /api/status
	recSt := httptest.NewRecorder()
	mux.ServeHTTP(recSt, newProxyReq(t, http.MethodGet, "/api/status", "alice", nil))
	var st StatusResponse
	_ = json.Unmarshal(recSt.Body.Bytes(), &st)
	if st.SessionBadge != "Pro" || st.Policy == nil || st.Policy.AllowManualGitCredentials == nil || *st.Policy.AllowManualGitCredentials {
		t.Fatalf("expected StatusDecorator to inject SessionBadge='Pro' and AllowManualGitCredentials=false, got %+v", st)
	}

	// 2. Actionable APIError from Store propagates status, code, actionLabel, actionUrl (and strips unsafe schemes)
	customStore.createErr = fmt.Errorf("quota check: %w", &APIError{
		Status:      http.StatusForbidden,
		Message:     "Free plan workspace limit reached",
		Code:        "plan_quota_exceeded",
		ActionLabel: "Upgrade Plan",
		ActionURL:   "/billing/upgrade",
		Cause:       ErrWorkspaceQuotaExceeded,
	})
	recQuota := httptest.NewRecorder()
	mux.ServeHTTP(recQuota, withTrace(newProxyReq(t, http.MethodPost, "/api/workspaces", "alice", map[string]string{"title": "Blocked"})))
	if recQuota.Code != http.StatusForbidden {
		t.Fatalf("expected 403 for actionable quota error, got %d: %s", recQuota.Code, recQuota.Body.String())
	}
	var errResp APIErrorResponse
	_ = json.Unmarshal(recQuota.Body.Bytes(), &errResp)
	if errResp.Code != "plan_quota_exceeded" || errResp.ActionLabel != "Upgrade Plan" || errResp.ActionURL != "/billing/upgrade" {
		t.Fatalf("unexpected actionable APIErrorResponse: %+v", errResp)
	}

	// Unsafe javascript: ActionURL is stripped server-side before serialization
	customStore.createErr = &APIError{
		Status:      http.StatusPaymentRequired,
		Message:     "Upgrade required",
		Code:        "payment_required",
		ActionLabel: "Click",
		ActionURL:   "javascript:alert(1)",
	}
	recUnsafe := httptest.NewRecorder()
	mux.ServeHTTP(recUnsafe, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice", map[string]string{"title": "UnsafeURL"}))
	var unsafeResp APIErrorResponse
	_ = json.Unmarshal(recUnsafe.Body.Bytes(), &unsafeResp)
	if recUnsafe.Code != http.StatusPaymentRequired || unsafeResp.ActionURL != "" || unsafeResp.ActionLabel != "" {
		t.Fatalf("expected javascript: ActionURL stripped, got status=%d resp=%+v", recUnsafe.Code, unsafeResp)
	}
	customStore.createErr = nil

	// 3. Normal workspace creation + 409 Conflict & 503 Unavailable propagation (never falsely 404!)
	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, withTrace(newProxyReq(t, http.MethodPost, "/api/workspaces", "alice", map[string]string{"title": "Cloud WS"})))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("create workspace: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var wsSnap WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &wsSnap)

	customStore.saveErr = fmt.Errorf("%w: etag mismatch", ErrWorkspaceConflict)
	recConflict := httptest.NewRecorder()
	mux.ServeHTTP(recConflict, withTrace(newProxyReq(t, http.MethodPut, "/api/workspaces/"+wsSnap.ID+"/files", "alice", map[string]any{
		"files":     []map[string]any{{"path": "Main.lean", "source": "theorem c : True := trivial\n"}},
		"elaborate": false,
	})))
	if recConflict.Code != http.StatusConflict {
		t.Fatalf("expected 409 Conflict for ErrWorkspaceConflict, got %d: %s", recConflict.Code, recConflict.Body.String())
	}
	customStore.saveErr = nil

	customStore.metaErr = fmt.Errorf("%w: database connection pool exhausted", ErrStoreUnavailable)
	recOutage := httptest.NewRecorder()
	mux.ServeHTTP(recOutage, withTrace(newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsSnap.ID, "alice", nil)))
	if recOutage.Code != http.StatusServiceUnavailable {
		t.Fatalf("expected 503 Service Unavailable (NOT 404) when GetWorkspaceMeta returns ErrStoreUnavailable, got %d", recOutage.Code)
	}
	customStore.metaErr = nil

	// 4. Custom vcs.Vault handles credentials, deploy keys, context propagation, and workspace deletion cleanup
	recUpsertCred := httptest.NewRecorder()
	mux.ServeHTTP(recUpsertCred, withTrace(newProxyReq(t, http.MethodPut, "/api/git/credentials", "alice", map[string]any{
		"host":   "github.com",
		"kind":   "pat",
		"secret": "ghp_custom_vault_secret_9999",
	})))
	if recUpsertCred.Code != http.StatusOK {
		t.Fatalf("custom vault upsert cred: %d %s", recUpsertCred.Code, recUpsertCred.Body.String())
	}

	recDK := httptest.NewRecorder()
	mux.ServeHTTP(recDK, withTrace(newProxyReq(t, http.MethodPost, "/api/workspaces/"+wsSnap.ID+"/git/deploy-key", "alice", map[string]any{})))
	if recDK.Code != http.StatusOK {
		t.Fatalf("custom vault deploy key: %d %s", recDK.Code, recDK.Body.String())
	}
	if dk, _ := customVault.GetDeployKey(context.Background(), wsSnap.ID); dk == nil || dk.PublicKey == "" || len(dk.PrivateKey) == 0 {
		t.Fatalf("expected deploy key persisted in customVault, got %+v", dk)
	}

	customVault.nextErr = &APIError{
		Status:     http.StatusServiceUnavailable,
		Message:    "KMS backend temporarily unavailable",
		Code:       "kms_unavailable",
		RetryAfter: 5,
	}
	recVaultOutage := httptest.NewRecorder()
	mux.ServeHTTP(recVaultOutage, newProxyReq(t, http.MethodGet, "/api/git/credentials", "alice", nil))
	if recVaultOutage.Code != http.StatusServiceUnavailable || recVaultOutage.Header().Get("Retry-After") != "5" {
		t.Fatalf("expected 503 with Retry-After=5 on customVault outage, got %d hdr=%q", recVaultOutage.Code, recVaultOutage.Header().Get("Retry-After"))
	}

	recDelWs := httptest.NewRecorder()
	mux.ServeHTTP(recDelWs, withTrace(newProxyReq(t, http.MethodDelete, "/api/workspaces/"+wsSnap.ID, "alice", nil)))
	if recDelWs.Code != http.StatusOK {
		t.Fatalf("delete workspace: %d %s", recDelWs.Code, recDelWs.Body.String())
	}
	if dk, _ := customVault.GetDeployKey(context.Background(), wsSnap.ID); dk != nil {
		t.Fatalf("expected customVault deploy key purged on workspace delete")
	}

	if customStore.seenCtxKeys < 4 || customVault.seenCtxKeys < 3 {
		t.Fatalf("expected request context.Context propagated into custom Store (%d) and Vault (%d)",
			customStore.seenCtxKeys, customVault.seenCtxKeys)
	}
}

func TestGitHeadFileEndpointOwnerIsolationAndTraversalGuard(t *testing.T) {
	if !vcs.DetectGit() {
		t.Skip("git binary not installed")
	}

	rootFS, webSub := fixtureAssetsFS(t)
	proxyAuth, err := NewAuthenticator(AuthConfig{Mode: AuthModeProxy})
	if err != nil {
		t.Fatal(err)
	}

	srv, err := NewWithWorkspaces(
		rootFS,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithProverAdapter(defaultMockAdapter()),
		WithVCSConfig(VCSConfig{
			AllowFileProtocol: true,
			MasterKeyRaw:      "test-master-key",
		}),
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces: %v", err)
	}
	srv.AddAllowedHosts("proof.example.edu")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice@example.edu", map[string]string{
		"title": "Alice Diff Workspace",
	}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("create workspace: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var snap WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &snap)

	committedSrc := "theorem head_base : True := trivial\n"
	mux.ServeHTTP(httptest.NewRecorder(), newProxyReq(t, http.MethodPut, "/api/workspaces/"+snap.ID+"/files", "alice@example.edu", map[string]any{
		"files": []map[string]any{
			{"path": "Main.lean", "source": committedSrc},
		},
	}))

	// Before git init: initialized=false, exists=false
	recPreInit := httptest.NewRecorder()
	mux.ServeHTTP(recPreInit, newProxyReq(t, http.MethodGet, "/api/workspaces/"+snap.ID+"/git/head-file?path=Main.lean", "alice@example.edu", nil))
	if recPreInit.Code != http.StatusOK {
		t.Fatalf("pre-init head-file: %d %s", recPreInit.Code, recPreInit.Body.String())
	}
	var preRes vcs.HeadFileResult
	_ = json.Unmarshal(recPreInit.Body.Bytes(), &preRes)
	if preRes.Initialized || preRes.Exists {
		t.Fatalf("expected uninitialized result before git init, got %+v", preRes)
	}

	// Init Git (unborn HEAD -> initialized=true, exists=false)
	mux.ServeHTTP(httptest.NewRecorder(), newProxyReq(t, http.MethodPost, "/api/workspaces/"+snap.ID+"/git/init", "alice@example.edu", map[string]any{}))
	recUnborn := httptest.NewRecorder()
	mux.ServeHTTP(recUnborn, newProxyReq(t, http.MethodGet, "/api/workspaces/"+snap.ID+"/git/head-file?path=Main.lean", "alice@example.edu", nil))
	var unbornRes vcs.HeadFileResult
	_ = json.Unmarshal(recUnborn.Body.Bytes(), &unbornRes)
	if !unbornRes.Initialized || unbornRes.Exists {
		t.Fatalf("expected unborn HEAD result (initialized=true, exists=false), got %+v", unbornRes)
	}

	// Commit baseline, then modify Main.lean and create untracked Extra.lean
	mux.ServeHTTP(httptest.NewRecorder(), newProxyReq(t, http.MethodPost, "/api/workspaces/"+snap.ID+"/git/commit", "alice@example.edu", map[string]any{
		"message": "Commit baseline",
	}))
	mux.ServeHTTP(httptest.NewRecorder(), newProxyReq(t, http.MethodPut, "/api/workspaces/"+snap.ID+"/files", "alice@example.edu", map[string]any{
		"files": []map[string]any{
			{"path": "Main.lean", "source": "theorem head_base : True := by trivial\n"},
			{"path": "Extra.lean", "source": "theorem untracked_new : True := trivial\n"},
		},
	}))

	recHead := httptest.NewRecorder()
	mux.ServeHTTP(recHead, newProxyReq(t, http.MethodGet, "/api/workspaces/"+snap.ID+"/git/head-file?path=Main.lean", "alice@example.edu", nil))
	if recHead.Code != http.StatusOK {
		t.Fatalf("head-file Main.lean: %d %s", recHead.Code, recHead.Body.String())
	}
	var headRes vcs.HeadFileResult
	_ = json.Unmarshal(recHead.Body.Bytes(), &headRes)
	if !headRes.Initialized || !headRes.Exists || headRes.HeadCommit == "" || headRes.Content != committedSrc {
		t.Fatalf("expected original committed HEAD content %q, got %+v", committedSrc, headRes)
	}

	recUntracked := httptest.NewRecorder()
	mux.ServeHTTP(recUntracked, newProxyReq(t, http.MethodGet, "/api/workspaces/"+snap.ID+"/git/head-file?path=Extra.lean", "alice@example.edu", nil))
	var untrackedRes vcs.HeadFileResult
	_ = json.Unmarshal(recUntracked.Body.Bytes(), &untrackedRes)
	if !untrackedRes.Initialized || untrackedRes.Exists || untrackedRes.HeadCommit == "" {
		t.Fatalf("expected exists=false for untracked file with headCommit set, got %+v", untrackedRes)
	}

	// Reject traversal, .git, and non-proof metadata files with 400 Bad Request
	for _, badPath := range []string{"", "../Main.lean", ".git/config", ".proof-forest-project.json"} {
		recBad := httptest.NewRecorder()
		mux.ServeHTTP(recBad, newProxyReq(t, http.MethodGet, "/api/workspaces/"+snap.ID+"/git/head-file?path="+badPath, "alice@example.edu", nil))
		if recBad.Code != http.StatusBadRequest {
			t.Fatalf("expected 400 for path=%q, got %d (%s)", badPath, recBad.Code, recBad.Body.String())
		}
	}

	// Non-owner cannot inspect owner Git HEAD worktree blobs even when workspace is shared (`members`/`public`)
	mux.ServeHTTP(httptest.NewRecorder(), newProxyReq(t, http.MethodPatch, "/api/workspaces/"+snap.ID, "alice@example.edu", map[string]string{
		"visibility": VisibilityPublic,
	}))
	recBob := httptest.NewRecorder()
	mux.ServeHTTP(recBob, newProxyReq(t, http.MethodGet, "/api/workspaces/"+snap.ID+"/git/head-file?path=Main.lean", "bob@example.edu", nil))
	if recBob.Code != http.StatusForbidden {
		t.Fatalf("expected 403 for non-owner head-file read, got %d (%s)", recBob.Code, recBob.Body.String())
	}
}
