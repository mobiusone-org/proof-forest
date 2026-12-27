// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package vcs

import (
	"context"
	"errors"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"sync/atomic"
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
		"ssh://-oProxyCommand=evil@github.com/org/repo.git",
		"ssh://%2doProxyCommand=evil@github.com/org/repo.git",
		"ssh://git@-evil.internal/org/repo.git",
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
	ctx := context.Background()
	vaultDir := t.TempDir()
	broker, err := NewCredentialBroker(BrokerConfig{
		VaultDir:     vaultDir,
		MasterKeyRaw: "test-secret",
	})
	if err != nil {
		t.Fatalf("NewCredentialBroker: %v", err)
	}

	created, err := broker.UpsertUserCredential(ctx, "alice", UpsertCredentialInput{
		Host:   "github.com",
		Kind:   AuthPAT,
		Secret: "ghp_secret_alice_token_1234",
	})
	if err != nil {
		t.Fatalf("UpsertUserCredential: %v", err)
	}

	if got, lErr := broker.ListUserCredentials(ctx, "bob"); lErr != nil || len(got) != 0 {
		t.Fatalf("expected tenant isolation for bob, got %+v (err=%v)", got, lErr)
	}
	if err := broker.DeleteUserCredential(ctx, "bob", created.ID); err == nil {
		t.Fatalf("expected bob delete on alice credential to fail")
	}
	if res, rErr := broker.Resolve(ctx, "bob", "", "https://github.com/org/repo.git"); rErr != nil || res.Token != "" {
		t.Fatalf("expected bob not to resolve alice token (res=%+v err=%v)", res, rErr)
	}

	pubKey, err := broker.EnsureWorkspaceDeployKey(ctx, "ws_alice_1", false)
	if err != nil || pubKey == "" {
		t.Fatalf("EnsureWorkspaceDeployKey: pub=%q err=%v", pubKey, err)
	}

	// Reloading FileVault from disk preserves both encrypted PATs and deploy keys compatibly.
	reloaded, err := NewCredentialBroker(BrokerConfig{
		VaultDir:     vaultDir,
		MasterKeyRaw: "test-secret",
	})
	if err != nil {
		t.Fatalf("reload NewCredentialBroker: %v", err)
	}
	aliceRes, err := reloaded.Resolve(ctx, "alice", "", "https://github.com/org/repo.git")
	if err != nil || aliceRes.Token != "ghp_secret_alice_token_1234" {
		t.Fatalf("expected reloaded FileVault PAT for alice, got res=%+v err=%v", aliceRes, err)
	}
	dkRes, err := reloaded.Resolve(ctx, "alice", "ws_alice_1", "git@github.com:org/repo.git")
	if err != nil || dkRes.Source != AuthSourceDeployKey || len(dkRes.SSHPrivateKey) == 0 {
		t.Fatalf("expected reloaded FileVault deploy key for ws_alice_1, got res=%+v err=%v", dkRes, err)
	}
}

func TestGitBasicCloneCommitAndSyncSmoke(t *testing.T) {
	if !DetectGit() {
		t.Skip("git binary not installed")
	}
	ctx := context.Background()
	engine := NewEngine(&NetGuard{AllowFileProtocol: true}, false, []string{".lean"})

	bareDir := filepath.Join(t.TempDir(), "upstream.git")
	if out, err := exec.Command("git", "init", "--bare", "--initial-branch=main", bareDir).CombinedOutput(); err != nil {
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

	// Verify Sync RemoteURL override updates existing origin and blocks cross-host credential mismatch,
	// and Discard removes staged newly-added files cleanly.
	bareDir2 := filepath.Join(t.TempDir(), "upstream2.git")
	if out, err := exec.Command("git", "init", "--bare", "--initial-branch=main", bareDir2).CombinedOutput(); err != nil {
		t.Fatalf("git init --bare 2: %v (%s)", err, string(out))
	}
	remoteURL2 := "file://" + bareDir2
	if _, err := engine.Sync(ctx, wsA, SyncOptions{Mode: SyncPush, RemoteURL: remoteURL2}); err != nil {
		t.Fatalf("Push with RemoteURL override: %v", err)
	}
	if gotOrigin := engine.RemoteURL(ctx, wsA); gotOrigin != remoteURL2 {
		t.Fatalf("expected origin updated to %q, got %q", remoteURL2, gotOrigin)
	}

	stagedNew := filepath.Join(wsA, "StagedNew.lean")
	if err := os.WriteFile(stagedNew, []byte("theorem staged : True := trivial\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command("git", "-C", wsA, "add", "StagedNew.lean").CombinedOutput(); err != nil {
		t.Fatalf("git add: %v (%s)", err, string(out))
	}
	stAfterDiscard, err := engine.Discard(ctx, wsA, []string{"StagedNew.lean"})
	if err != nil {
		t.Fatalf("Discard staged new file: %v", err)
	}
	if !stAfterDiscard.Clean {
		t.Fatalf("expected clean worktree after discarding staged new file, got %+v", stAfterDiscard)
	}
	if _, err := os.Stat(stagedNew); !os.IsNotExist(err) {
		t.Fatalf("expected StagedNew.lean to be deleted on discard, err=%v", err)
	}
}

func TestNetGuardRestrictHostsAndDNSRebindingPinning(t *testing.T) {
	ctx := context.Background()

	// 1. Fail-closed parsing on wildcard / malformed restrict lists
	for _, badCSV := range []string{"*", "0.0.0.0", "::", ",,,", "github.com,*"} {
		g := DefaultNetGuard("")
		if err := g.SetRestrictHostsCSV(badCSV); err == nil {
			t.Fatalf("expected SetRestrictHostsCSV(%q) to fail closed", badCSV)
		}
	}

	// 2. RestrictHosts enforces exact hosts and .domain suffixes while still enforcing BlockedHosts and SSRF
	guard := DefaultNetGuard("gitlab.intra.ac.jp")
	if err := guard.SetRestrictHostsCSV("github.com, gitlab.intra.ac.jp, .trusted.edu"); err != nil {
		t.Fatalf("SetRestrictHostsCSV: %v", err)
	}
	guard.AddBlockedHosts("blocked.trusted.edu")
	guard.LookupIP = func(_ context.Context, host string) ([]net.IP, error) {
		if host == "rebind.trusted.edu" {
			return []net.IP{net.ParseIP("192.168.1.50")}, nil
		}
		return []net.IP{net.ParseIP("93.184.216.34")}, nil
	}

	for _, allowedURL := range []string{
		"https://github.com/org/repo.git",
		"git@gitlab.intra.ac.jp:lab/proofs.git",
		"https://git.cs.trusted.edu/course/hw1.git",
	} {
		if _, err := guard.ValidateRemote(ctx, allowedURL); err != nil {
			t.Fatalf("expected %q to pass RestrictHosts, got %v", allowedURL, err)
		}
	}

	for _, deniedURL := range []string{
		"https://gitlab.com/org/repo.git",
		"https://trusted.edu/org/repo.git",         // .trusted.edu requires subdomain
		"https://blocked.trusted.edu/org/repo.git", // BlockedHosts wins over RestrictHosts
		"https://rebind.trusted.edu/org/repo.git",  // SSRF check still applies unless in AllowedHosts
	} {
		_, err := guard.ValidateRemote(ctx, deniedURL)
		if !errors.Is(err, ErrDisallowedRemote) {
			t.Fatalf("expected ErrDisallowedRemote for %q, got %v", deniedURL, err)
		}
	}

	// 3. PAT verification pins validated literal IP (single DNS lookup, immune to TOCTOU DNS rebinding)
	//    and permits `github.com` -> `api.github.com` while rejecting non-allowlisted forges.
	var lookupCount atomic.Int32
	var dialedAddr string
	pinGuard := DefaultNetGuard("")
	if err := pinGuard.SetRestrictHostsCSV("github.com,gitlab.trusted.edu"); err != nil {
		t.Fatal(err)
	}
	pinGuard.LookupIP = func(_ context.Context, host string) ([]net.IP, error) {
		n := lookupCount.Add(1)
		if n > 1 {
			// Simulate TOCTOU DNS rebinding returning loopback on any second lookup
			return []net.IP{net.ParseIP("127.0.0.1")}, nil
		}
		if host == "api.github.com" {
			return []net.IP{net.ParseIP("140.82.112.6")}, nil
		}
		return []net.IP{net.ParseIP("93.184.216.34")}, nil
	}
	pinGuard.DialContext = func(_ context.Context, _, addr string) (net.Conn, error) {
		dialedAddr = addr
		return nil, errors.New("synthetic dial stop")
	}

	// Non-allowlisted GitLab host rejected before any DNS lookup or TCP dial
	if _, err := gitlabForge.FetchUserIdentity(ctx, "gitlab.com", "glpat-test", pinGuard); !errors.Is(err, ErrDisallowedRemote) {
		t.Fatalf("expected gitlab.com PAT check to fail RestrictHosts, got %v", err)
	}
	if lookupCount.Load() != 0 {
		t.Fatalf("expected 0 DNS lookups for rejected host, got %d", lookupCount.Load())
	}

	// Allowlisted `github.com` resolves `api.github.com` exactly once and dials literal IP `140.82.112.6:443`
	_, _ = githubForge.FetchUserIdentity(ctx, "github.com", "ghp_test", pinGuard)
	if lookupCount.Load() != 1 {
		t.Fatalf("expected exactly 1 DNS lookup (no TOCTOU re-resolution), got %d", lookupCount.Load())
	}
	if dialedAddr != "140.82.112.6:443" {
		t.Fatalf("expected dialer to pin literal IP 140.82.112.6:443, got %q", dialedAddr)
	}

	// If `api.github.com` itself resolves to a private IP, SSRF check still blocks before dialing
	dialedAddr = ""
	pinGuard.LookupIP = func(_ context.Context, _ string) ([]net.IP, error) {
		return []net.IP{net.ParseIP("10.0.0.5")}, nil
	}
	if _, err := githubForge.FetchUserIdentity(ctx, "github.com", "ghp_test", pinGuard); !errors.Is(err, ErrDisallowedRemote) {
		t.Fatalf("expected private IP on api.github.com to be blocked with ErrDisallowedRemote, got %v", err)
	}
	if dialedAddr != "" {
		t.Fatalf("expected no TCP dial when SSRF IP detected, dialed %q", dialedAddr)
	}
}

func TestReadHeadFileSubdirAndTrackedSymlinkGuard(t *testing.T) {
	if !DetectGit() {
		t.Skip("git binary not installed")
	}

	ctx := context.Background()
	wsDir := t.TempDir()
	eng := &Engine{AllowAmbientAuth: false}
	if err := eng.Init(ctx, wsDir, InitOptions{SidecarTracked: true}); err != nil {
		t.Fatalf("Init: %v", err)
	}

	// Unborn HEAD returns Initialized=true, Exists=false
	unborn, err := eng.ReadHeadFile(ctx, wsDir, "Sub/Lemma.lean", 0)
	if err != nil || !unborn.Initialized || unborn.Exists {
		t.Fatalf("expected unborn HEAD Exists=false, got res=%+v err=%v", unborn, err)
	}

	if err := os.MkdirAll(filepath.Join(wsDir, "Sub"), 0o755); err != nil {
		t.Fatal(err)
	}
	wantSrc := "theorem sub_ok : True := trivial\n"
	if err := os.WriteFile(filepath.Join(wsDir, "Sub", "Lemma.lean"), []byte(wantSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	// Commit a regular nested file AND a 120000 symlink directly via git plumbing/CLI
	if err := os.Symlink("Sub/Lemma.lean", filepath.Join(wsDir, "Link.lean")); err != nil {
		t.Skipf("symlink creation unsupported: %v", err)
	}
	for _, cmdArgs := range [][]string{
		{"add", "Sub/Lemma.lean", "Link.lean"},
		{"-c", "user.name=Test", "-c", "user.email=test@example.edu", "commit", "-m", "init"},
	} {
		if _, gErr := eng.runGit(ctx, wsDir, ResolvedCredential{}, nil, cmdArgs...); gErr != nil {
			t.Fatalf("git %v: %v", cmdArgs, gErr)
		}
	}
	_ = os.Remove(filepath.Join(wsDir, "Link.lean"))

	subRes, err := eng.ReadHeadFile(ctx, wsDir, "Sub/Lemma.lean", 0)
	if err != nil || !subRes.Exists || subRes.Content != wantSrc || subRes.HeadCommit == "" {
		t.Fatalf("expected Sub/Lemma.lean content=%q, got res=%+v err=%v", wantSrc, subRes, err)
	}

	linkRes, err := eng.ReadHeadFile(ctx, wsDir, "Link.lean", 0)
	if err != nil || linkRes.Exists {
		t.Fatalf("expected tracked 120000 symlink at HEAD to return Exists=false, got res=%+v err=%v", linkRes, err)
	}
}
