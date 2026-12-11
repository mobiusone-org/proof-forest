package vcs

import (
	"context"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

func TestNetGuardBlocksUnsafeRemotesAndRefs(t *testing.T) {
	ctx := context.Background()
	guard := DefaultNetGuard("gitlab.internal.ac.jp")
	guard.AddBlockedHosts("lean-worker")
	guard.LookupIP = func(_ context.Context, host string) ([]net.IP, error) {
		if host == "rebind.example" {
			return []net.IP{net.ParseIP("169.254.169.254")}, nil
		}
		return []net.IP{net.ParseIP("93.184.216.34")}, nil
	}

	for _, unsafeURL := range []string{
		"-u./evil",
		"file:///etc/passwd",
		"http://github.com/org/repo.git",
		"https://127.0.0.1/org/repo.git",
		"https://lean-worker:8421/internal.git",
		"https://rebind.example/org/repo.git",
	} {
		if _, err := guard.ValidateRemote(ctx, unsafeURL); err == nil {
			t.Fatalf("expected unsafe remote %q to be rejected", unsafeURL)
		}
	}

	for _, validURL := range []string{
		"https://github.com/leanprover/lean4.git",
		"git@gitlab.internal.ac.jp:lab/proofs.git",
	} {
		if _, err := guard.ValidateRemote(ctx, validURL); err != nil {
			t.Fatalf("expected remote %q to be allowed, got %v", validURL, err)
		}
	}

	for _, unsafeBranch := range []string{"", "-f", "--orphan", "a..b"} {
		if _, err := ValidateBranchName(unsafeBranch); err == nil {
			t.Fatalf("expected invalid branch %q to be rejected", unsafeBranch)
		}
	}
}

func TestCredentialBrokerTenantIsolation(t *testing.T) {
	broker, err := NewCredentialBroker(BrokerConfig{
		VaultDir:     t.TempDir(),
		MasterKeyRaw: "test-secret",
	})
	if err != nil {
		t.Fatalf("NewCredentialBroker: %v", err)
	}

	created, err := broker.UpsertUserCredential("alice", UpsertCredentialInput{
		Host:   "github.com",
		Kind:   AuthPAT,
		Secret: "ghp_secret_alice_token_1234",
	})
	if err != nil {
		t.Fatalf("UpsertUserCredential: %v", err)
	}

	if got := broker.ListUserCredentials("bob"); len(got) != 0 {
		t.Fatalf("expected tenant isolation for bob, got %+v", got)
	}
	if err := broker.DeleteUserCredential("bob", created.ID); err == nil {
		t.Fatalf("expected bob delete on alice credential to fail")
	}
	if res := broker.Resolve("bob", "", "https://github.com/org/repo.git"); res.Token != "" {
		t.Fatalf("expected bob not to resolve alice token")
	}
}

func TestGitBasicCloneCommitAndSyncSmoke(t *testing.T) {
	if !DetectGit() {
		t.Skip("git binary not installed")
	}
	ctx := context.Background()
	engine := NewEngine(&NetGuard{AllowFileProtocol: true}, false, []string{".lean"})

	bareDir := filepath.Join(t.TempDir(), "upstream.git")
	if out, err := exec.Command("git", "init", "--bare", bareDir).CombinedOutput(); err != nil {
		t.Fatalf("git init --bare: %v (%s)", err, string(out))
	}
	remoteURL := "file://" + bareDir

	wsA := filepath.Join(t.TempDir(), "ws-a")
	_ = os.MkdirAll(wsA, 0o755)
	if err := engine.Init(ctx, wsA, InitOptions{DefaultBranch: "main", RemoteURL: remoteURL, SidecarTracked: true}); err != nil {
		t.Fatalf("Init: %v", err)
	}
	if err := os.WriteFile(filepath.Join(wsA, "Basic.lean"), []byte("theorem t1 : True := trivial\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := engine.Commit(ctx, wsA, CommitOptions{Message: "initial", ActorID: "alice"}); err != nil {
		t.Fatalf("Commit: %v", err)
	}
	if _, err := engine.Sync(ctx, wsA, SyncOptions{Mode: SyncPush}); err != nil {
		t.Fatalf("Push: %v", err)
	}

	wsB := filepath.Join(t.TempDir(), "ws-b")
	if _, err := engine.Clone(ctx, wsB, CloneOptions{RemoteURL: remoteURL, SidecarTracked: true}); err != nil {
		t.Fatalf("Clone: %v", err)
	}
	if _, err := os.Stat(filepath.Join(wsB, "Basic.lean")); err != nil {
		t.Fatalf("expected Basic.lean in cloned worktree: %v", err)
	}
}
