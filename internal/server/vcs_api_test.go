package server

import (
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os/exec"
	"path/filepath"
	"testing"

	"proof-forest/internal/vcs"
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
	if out, gErr := exec.Command("git", "init", "--bare", bareUpstream).CombinedOutput(); gErr != nil {
		t.Fatalf("git init --bare: %v (%s)", gErr, string(out))
	}
	remoteURL := "file://" + bareUpstream

	srv, err := NewWithWorkspaces(
		rootFS,
		t.TempDir(),
		WithAuthenticator(proxyAuth),
		WithStoreConfig(StoreConfig{SharedMode: true}),
		WithWorkerDispatcher(defaultMockDispatcher()),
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
