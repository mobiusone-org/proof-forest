// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"archive/zip"
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

func TestStartupConfigModeGuards(t *testing.T) {
	// 1. `--lean-mode=full` is restricted to single-user loopback (`AUTH_MODE=none` + loopback bind & allowed-hosts).
	if mode, _, err := ValidateStartupConfig("full", "127.0.0.1:8420", "localhost,[::1]", AuthConfig{Mode: AuthModeNone}); err != nil || mode != "full" {
		t.Fatalf("expected full mode on loopback binding to pass, got mode=%q err=%v", mode, err)
	}
	for _, mode := range []string{AuthModePublic, AuthModeProxy} {
		if _, _, err := ValidateStartupConfig("full", "127.0.0.1:8420", "", AuthConfig{Mode: mode}); err == nil {
			t.Fatalf("expected full Lean mode with AUTH_MODE=%q to fail startup validation", mode)
		}
	}
	if _, _, err := ValidateStartupConfig("full", "0.0.0.0:8420", "", AuthConfig{Mode: AuthModeNone}); err == nil {
		t.Fatalf("expected full mode on 0.0.0.0:8420 to fail")
	}
	if _, _, err := ValidateStartupConfig("full", "127.0.0.1:8420", "192.168.1.10", AuthConfig{Mode: AuthModeNone}); err == nil {
		t.Fatalf("expected full mode with non-loopback allowed-hosts to fail")
	}
	if _, _, err := ValidateStartupConfig("full", "127.0.0.1:8420", ".local", AuthConfig{Mode: AuthModeNone}); err == nil {
		t.Fatalf("expected full mode with wildcard suffix allowed-hosts to fail")
	}

	// 2. `AUTH_MODE=none` exposed to non-loopback `allowed-hosts` or non-loopback `effectiveBindAddr`
	//    fails without explicit opt-in — even when `LEAN_WORKER_URL` is configured.
	if _, _, err := ValidateStartupConfig("proof-only", "127.0.0.1:8420", "proof.example.edu", AuthConfig{Mode: AuthModeNone}); err == nil {
		t.Fatalf("expected AUTH_MODE=none with non-loopback allowed-hosts to fail without AllowInsecureNone")
	}
	if _, _, err := ValidateStartupConfig("proof-only", "0.0.0.0:8420", "", AuthConfig{Mode: AuthModeNone}); err == nil {
		t.Fatalf("expected AUTH_MODE=none on 0.0.0.0:8420 to fail without AllowInsecureNone")
	}
	if _, _, err := ValidateStartupConfig("proof-only", ":8420", "", AuthConfig{Mode: AuthModeNone}); err == nil {
		t.Fatalf("expected AUTH_MODE=none on wildcard :8420 to fail without AllowInsecureNone")
	}
	if _, _, err := ValidateStartupConfig("proof-only", "0.0.0.0", "", AuthConfig{Mode: AuthModeNone}); err == nil {
		t.Fatalf("expected AUTH_MODE=none with PROOF_FOREST_BIND_ADDR=0.0.0.0 to fail")
	}
	if _, _, err := ValidateStartupConfig("full", "0.0.0.0", "", AuthConfig{Mode: AuthModeNone}); err == nil {
		t.Fatalf("expected --lean-mode=full with PROOF_FOREST_BIND_ADDR=0.0.0.0 to fail")
	}

	// 3. Default `docker compose up` (`PROOF_FOREST_BIND_ADDR=127.0.0.1`) works out-of-the-box.
	if _, _, err := ValidateStartupConfig("proof-only", "127.0.0.1", "", AuthConfig{Mode: AuthModeNone}); err != nil {
		t.Fatalf("expected default local docker compose configuration (127.0.0.1) to pass, got: %v", err)
	}

	// 3b. Self-hosted `AllowUnrestrictedWorkers` opt-in succeeds on `AUTH_MODE=proxy` and loopback `none`,
	//     but fails closed on unauthenticated `AUTH_MODE=public` or non-loopback `AUTH_MODE=none`.
	if _, _, err := ValidateStartupConfig("proof-only", "0.0.0.0:8420", "proof.example.edu", AuthConfig{
		Mode:                     AuthModeProxy,
		AllowUnrestrictedWorkers: true,
	}); err != nil {
		t.Fatalf("expected AllowUnrestrictedWorkers on AUTH_MODE=proxy to succeed, got: %v", err)
	}
	if _, _, err := ValidateStartupConfig("proof-only", "0.0.0.0:8420", "proof.example.edu", AuthConfig{
		Mode:                     AuthModePublic,
		AllowUnrestrictedWorkers: true,
	}); err == nil {
		t.Fatalf("expected AllowUnrestrictedWorkers on unauthenticated AUTH_MODE=public to fail")
	}
	if _, _, err := ValidateStartupConfig("proof-only", "0.0.0.0:8420", "proof.example.edu", AuthConfig{
		Mode:                     AuthModeNone,
		AllowInsecureNone:        true,
		AllowUnrestrictedWorkers: true,
	}); err == nil {
		t.Fatalf("expected AllowUnrestrictedWorkers on non-loopback AUTH_MODE=none to fail")
	}

	if _, _, err := ValidateStartupConfig("proof-only", "0.0.0.0:8420", "proof.example.edu", AuthConfig{
		Mode:              AuthModeNone,
		AllowInsecureNone: true,
	}); err != nil {
		t.Fatalf("expected explicit AllowInsecureNone opt-in in proof-only mode to succeed, got: %v", err)
	}

	// 4. `public` and `proxy` succeed on non-loopback hosts; invalid CIDRs or unknown modes fail fast.
	if _, _, err := ValidateStartupConfig("proof-only", "0.0.0.0:8420", "proof.example.edu", AuthConfig{Mode: AuthModePublic}); err != nil {
		t.Fatalf("expected AUTH_MODE=public on non-loopback host to succeed, got: %v", err)
	}
	if _, _, err := ValidateStartupConfig("proof-only", "0.0.0.0:8420", "proof.example.edu", AuthConfig{
		Mode:              AuthModeProxy,
		TrustedProxyCIDRs: "not-a-cidr",
	}); err == nil {
		t.Fatalf("expected invalid TRUSTED_PROXY_CIDRS to fail startup validation")
	}
	if _, _, err := ValidateStartupConfig("proof-only", "127.0.0.1:8420", "", AuthConfig{Mode: "oidc"}); err == nil {
		t.Fatalf("expected unsupported AUTH_MODE to fail startup validation")
	}
}

func TestProxyAuthTrustBoundariesAndActorResolution(t *testing.T) {
	authCfg := AuthConfig{
		Mode:                  AuthModeProxy,
		TrustedProxyCIDRs:     "127.0.0.0/8,10.10.0.0/16",
		ProxyUserHeader:       "X-Forwarded-User",
		AllowPublicPlayground: true,
	}
	_, mux := buildAuthTestStack(t, t.TempDir(), authCfg, StoreConfig{SharedMode: true}, nil)
	auth, err := NewAuthenticator(authCfg)
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}

	// 1. Untrusted peer spoofing `X-Forwarded-User` is rejected `403` even on `/api/status`.
	spoofReq := httptest.NewRequest(http.MethodGet, "/api/status", nil)
	spoofReq.Host = "proof.example.edu"
	spoofReq.RemoteAddr = "198.51.100.42:51000"
	spoofReq.Header.Set("X-Forwarded-Proto", "https")
	spoofReq.Header.Set("X-Forwarded-User", "alice@example.edu")
	recSpoof := httptest.NewRecorder()
	mux.ServeHTTP(recSpoof, spoofReq)
	if recSpoof.Code != http.StatusForbidden {
		t.Fatalf("expected 403 for spoofed proxy header from untrusted peer, got %d: %s", recSpoof.Code, recSpoof.Body.String())
	}

	// 2. Non-loopback proxy request over plain HTTP (no TLS, no trusted `X-Forwarded-Proto: https`) is rejected `403`.
	plainReq := httptest.NewRequest(http.MethodGet, "/api/status", nil)
	plainReq.Host = "proof.example.edu"
	plainReq.RemoteAddr = "10.10.1.5:40000"
	plainReq.Header.Set("X-Forwarded-User", "alice@example.edu")
	recPlain := httptest.NewRecorder()
	mux.ServeHTTP(recPlain, plainReq)
	if recPlain.Code != http.StatusForbidden {
		t.Fatalf("expected 403 for plain HTTP on non-loopback proxy host, got %d: %s", recPlain.Code, recPlain.Body.String())
	}

	// 3. Reserved principal IDs (`system`, `local`) and whitespace/control characters are rejected `403`.
	for _, badUser := range []string{"system", "SYSTEM", "local", "alice bob", "alice\nbob"} {
		recBad := httptest.NewRecorder()
		mux.ServeHTTP(recBad, newProxyReq(t, http.MethodGet, "/api/status", badUser, nil))
		if recBad.Code != http.StatusForbidden {
			t.Fatalf("expected 403 for invalid principal %q, got %d", badUser, recBad.Code)
		}
	}

	// 4. Valid trusted proxy HTTPS request resolves `userId` and `ActorKey = "user:<id>"`.
	validReq := newProxyReq(t, http.MethodGet, "/api/status", "alice@example.edu", nil)
	recOK := httptest.NewRecorder()
	mux.ServeHTTP(recOK, validReq)
	if recOK.Code != http.StatusOK {
		t.Fatalf("expected 200 on valid trusted proxy status, got %d: %s", recOK.Code, recOK.Body.String())
	}
	if cc := recOK.Header().Get("Cache-Control"); cc != "no-store" {
		t.Fatalf("expected Cache-Control: no-store on API responses, got %q", cc)
	}
	var st StatusResponse
	if err := json.Unmarshal(recOK.Body.Bytes(), &st); err != nil {
		t.Fatalf("unmarshal status: %v", err)
	}
	if st.AuthMode != AuthModeProxy || !st.Authenticated || !st.CanPersist || st.UserID != "alice@example.edu" {
		t.Fatalf("unexpected status payload: %+v", st)
	}
	if gotActor := auth.ResolveActor(validReq).Key; gotActor != "user:alice@example.edu" {
		t.Fatalf("expected actor key user:alice@example.edu, got %q", gotActor)
	}

	// 5. Guest behind trusted proxy resolves rightmost untrusted `X-Forwarded-For` IP; untrusted peer's `X-Forwarded-For` is ignored.
	guestTrusted := newProxyReq(t, http.MethodGet, "/api/status", "", nil)
	guestTrusted.RemoteAddr = "10.10.0.2:41000"
	guestTrusted.Header.Set("X-Forwarded-For", "1.1.1.1, 203.0.113.9, 10.10.0.5")
	if got := auth.ResolveActor(guestTrusted).Key; got != "ip:203.0.113.9" {
		t.Fatalf("expected rightmost untrusted XFF ip:203.0.113.9, got %q", got)
	}

	guestDirect := httptest.NewRequest(http.MethodGet, "/api/status", nil)
	guestDirect.RemoteAddr = "198.51.100.77:52000"
	guestDirect.Header.Set("X-Forwarded-For", "203.0.113.9")
	if got := auth.ResolveActor(guestDirect).Key; got != "ip:198.51.100.77" {
		t.Fatalf("expected untrusted peer XFF to be ignored (got %q)", got)
	}
}

func extractAPIRoutesFromSource(t *testing.T) map[string]bool {
	t.Helper()
	fset := token.NewFileSet()
	node, err := parser.ParseFile(fset, "api.go", nil, 0)
	if err != nil {
		t.Fatalf("ParseFile api.go: %v", err)
	}
	found := map[string]bool{}
	ast.Inspect(node, func(n ast.Node) bool {
		lit, ok := n.(*ast.BasicLit)
		if !ok || lit.Kind != token.STRING {
			return true
		}
		val := strings.Trim(lit.Value, `"`)
		for _, method := range []string{"GET ", "POST ", "PUT ", "PATCH ", "DELETE "} {
			if strings.HasPrefix(val, method+"/api/") {
				found[val] = true
			}
		}
		return true
	})
	return found
}

func TestExhaustiveAPIRouteAuthorizationMatrix(t *testing.T) {
	var workerCalls atomic.Int64
	disp := funcAdapter(func(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
		workerCalls.Add(1)
		f := syntheticForest(in.Filename, in.Source)
		f.Source = in.Source
		return f, nil
	})

	// Part A: Closed `proxy` server (`AllowPublicPlayground: false`) — every route except `/api/status` requires login (`401`).
	closedSrv, closedMux := buildAuthTestStack(t, t.TempDir(), AuthConfig{
		Mode:                  AuthModeProxy,
		AllowPublicPlayground: false,
	}, StoreConfig{SharedMode: true}, disp)

	expectedPolicies := map[string]RouteAuthPolicy{
		"GET /api/status":                          PolicyPublicStatus,
		"POST /api/elaborate":                      PolicyExecute,
		"POST /api/mutate":                         PolicyExecute,
		"POST /api/export":                         PolicyExecute,
		"GET /api/github/snapshot":                 PolicyExecute,
		"GET /api/workspaces":                      PolicyExecute,
		"POST /api/workspaces":                     PolicyPersist,
		"POST /api/workspaces/import":              PolicyPersist,
		"POST /api/workspaces/clone":               PolicyPersist,
		"GET /api/user/workspace-prefs":            PolicyPersist,
		"PUT /api/user/workspace-prefs":            PolicyPersist,
		"GET /api/workspaces/{ws}":                 PolicyWorkspaceRead,
		"POST /api/workspaces/{ws}/fork":           PolicyWorkspaceFork,
		"PATCH /api/workspaces/{ws}":               PolicyWorkspaceOwner,
		"DELETE /api/workspaces/{ws}":              PolicyWorkspaceOwner,
		"PUT /api/workspaces/{ws}/files":           PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/rename":         PolicyWorkspaceOwner,
		"DELETE /api/workspaces/{ws}/file":         PolicyWorkspaceOwner,
		"GET /api/workspaces/{ws}/export-zip":      PolicyWorkspaceRead,
		"GET /api/workspaces/{ws}/git/status":      PolicyWorkspaceExecuteRead,
		"GET /api/workspaces/{ws}/git/head-file":   PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/init":       PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/config":     PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/deploy-key": PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/branch":     PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/commit":     PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/sync":       PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/discard":    PolicyWorkspaceOwner,
		"GET /api/git/credentials":                 PolicyPersist,
		"PUT /api/git/credentials":                 PolicyPersist,
		"DELETE /api/git/credentials":              PolicyPersist,
	}

	registered := closedSrv.registeredRoutes
	if len(registered) != len(expectedPolicies) {
		t.Fatalf("route count mismatch: registered=%d expected=%d (%+v)", len(registered), len(expectedPolicies), registered)
	}
	for _, spec := range registered {
		wantPol, ok := expectedPolicies[spec.Pattern]
		if !ok {
			t.Fatalf("untested /api/ route registered without authorization matrix entry: %q (policy=%q)", spec.Pattern, spec.Policy)
		}
		if spec.Policy != wantPol {
			t.Fatalf("route %q policy=%q, want %q", spec.Pattern, spec.Policy, wantPol)
		}
	}
	astRoutes := extractAPIRoutesFromSource(t)
	for srcPattern := range astRoutes {
		if _, ok := expectedPolicies[srcPattern]; !ok {
			t.Fatalf("found `/api/` route pattern %q in api.go missing from authorization matrix test", srcPattern)
		}
	}

	for _, spec := range registered {
		parts := strings.SplitN(spec.Pattern, " ", 2)
		method, pat := parts[0], strings.ReplaceAll(parts[1], "{ws}", "01-logic")
		rec := httptest.NewRecorder()
		closedMux.ServeHTTP(rec, newProxyReq(t, method, pat, "", nil))
		if spec.Policy == PolicyPublicStatus {
			if rec.Code != http.StatusOK {
				t.Fatalf("closed proxy unauthenticated %s: got %d, want 200", spec.Pattern, rec.Code)
			}
		} else if rec.Code != http.StatusUnauthorized {
			t.Fatalf("closed proxy unauthenticated %s: got %d (%s), want 401", spec.Pattern, rec.Code, rec.Body.String())
		}
	}

	// Part B: Hybrid `proxy` server (`AllowPublicPlayground: true`) — multi-user isolation (`alice`, `bob`, and unauthenticated `guest`).
	wsRoot := t.TempDir()
	_, mux := buildAuthTestStack(t, wsRoot, AuthConfig{
		Mode:                  AuthModeProxy,
		AllowPublicPlayground: true,
	}, StoreConfig{SharedMode: true}, disp)

	// Alice creates two workspaces: `wsPriv` (`private` default) and `wsUnlisted` (`unlisted`).
	createForAlice := func(title string) WorkspaceSnapshot {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice@example.edu", map[string]string{
			"title": title,
		}))
		if rec.Code != http.StatusCreated {
			t.Fatalf("Alice create workspace %q failed: %d %s", title, rec.Code, rec.Body.String())
		}
		var snap WorkspaceSnapshot
		if err := json.Unmarshal(rec.Body.Bytes(), &snap); err != nil {
			t.Fatalf("decode created snapshot: %v", err)
		}
		if !randomWsIDRe.MatchString(snap.ID) {
			t.Fatalf("expected non-guessable ws_<32hex> ID in shared mode, got %q", snap.ID)
		}
		if !snap.CanWrite || snap.Visibility != VisibilityPrivate || snap.OwnerID != "alice@example.edu" {
			t.Fatalf("unexpected Alice workspace meta: %+v", snap.WorkspaceMeta)
		}
		return snap
	}

	wsPriv := createForAlice("Alice Secret Proof")
	wsMembers := createForAlice("Alice Members Exercise")
	wsPublic := createForAlice("Alice Public Exercise")

	// Legacy `"unlisted"` payload transparently migrates to `VisibilityMembers` (`"members"`).
	recVis := httptest.NewRecorder()
	mux.ServeHTTP(recVis, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsMembers.ID, "alice@example.edu", map[string]string{
		"visibility": "unlisted",
	}))
	if recVis.Code != http.StatusOK {
		t.Fatalf("Alice toggle members (via legacy unlisted) failed: %d %s", recVis.Code, recVis.Body.String())
	}
	var migratedSnap WorkspaceSnapshot
	_ = json.Unmarshal(recVis.Body.Bytes(), &migratedSnap)
	if migratedSnap.Visibility != VisibilityMembers {
		t.Fatalf("expected legacy 'unlisted' to normalize to %q, got %q", VisibilityMembers, migratedSnap.Visibility)
	}

	recPubVis := httptest.NewRecorder()
	mux.ServeHTTP(recPubVis, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsPublic.ID, "alice@example.edu", map[string]string{
		"visibility": VisibilityPublic,
	}))
	if recPubVis.Code != http.StatusOK {
		t.Fatalf("Alice toggle public failed: %d %s", recPubVis.Code, recPubVis.Body.String())
	}

	// 1. `GET /api/workspaces` (Quick Switcher) isolation:
	//    - Bob and Guest see ONLY the 5 system samples (none of Alice's unpinned workspaces flood others' Quick Switcher).
	for _, caller := range []string{"bob@example.edu", ""} {
		recList := httptest.NewRecorder()
		mux.ServeHTTP(recList, newProxyReq(t, http.MethodGet, "/api/workspaces", caller, nil))
		if recList.Code != http.StatusOK {
			t.Fatalf("GET /api/workspaces for %q failed: %d", caller, recList.Code)
		}
		var payload struct {
			Workspaces []WorkspaceMeta `json:"workspaces"`
		}
		if err := json.Unmarshal(recList.Body.Bytes(), &payload); err != nil {
			t.Fatalf("decode workspaces list: %v", err)
		}
		if len(payload.Workspaces) != 5 {
			t.Fatalf("caller %q expected 5 system samples only, got %d: %+v", caller, len(payload.Workspaces), payload.Workspaces)
		}
		for _, w := range payload.Workspaces {
			if w.ID == wsPriv.ID || w.ID == wsMembers.ID || w.ID == wsPublic.ID {
				t.Fatalf("caller %q leaked Alice workspace %q in quick list", caller, w.ID)
			}
			if w.CanWrite || w.OwnerID != OwnerSystem {
				t.Fatalf("expected read-only system sample for %q, got %+v", caller, w)
			}
		}
	}

	// Guest cannot read Alice's `members` workspace (`404` in playground mode), whereas Bob can (`200`).
	recGuestMembers := httptest.NewRecorder()
	mux.ServeHTTP(recGuestMembers, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsMembers.ID, "", nil))
	if recGuestMembers.Code != http.StatusNotFound {
		t.Fatalf("expected guest GET on members workspace to return 404, got %d", recGuestMembers.Code)
	}
	recBobMembers := httptest.NewRecorder()
	mux.ServeHTTP(recBobMembers, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsMembers.ID, "bob@example.edu", nil))
	if recBobMembers.Code != http.StatusOK {
		t.Fatalf("expected signed-in Bob GET on members workspace to return 200, got %d", recBobMembers.Code)
	}

	// 2. Every route touching Alice's `private` workspace returns `404` for Bob and Guest (zero existence oracle, zero worker dispatch).
	beforeCalls := workerCalls.Load()
	for _, caller := range []string{"bob@example.edu", ""} {
		privateProbes := []struct {
			method string
			path   string
			body   any
		}{
			{http.MethodGet, "/api/workspaces/" + wsPriv.ID, nil},
			{http.MethodGet, "/api/workspaces/" + wsPriv.ID + "/export-zip", nil},
			{http.MethodPatch, "/api/workspaces/" + wsPriv.ID, map[string]string{"title": "Hijack"}},
			{http.MethodPut, "/api/workspaces/" + wsPriv.ID + "/files", map[string]any{"files": []map[string]any{{"path": "Main.lean", "source": "-- pwn"}}}},
			{http.MethodPost, "/api/workspaces/" + wsPriv.ID + "/rename", map[string]string{"oldPath": "Main.lean", "newPath": "Moved.lean"}},
			{http.MethodDelete, "/api/workspaces/" + wsPriv.ID + "/file?path=Main.lean", nil},
			{http.MethodDelete, "/api/workspaces/" + wsPriv.ID, nil},
			{http.MethodPost, "/api/elaborate", map[string]string{"workspaceId": wsPriv.ID, "filename": "Main.lean", "source": "theorem t : True := trivial"}},
			{http.MethodPost, "/api/mutate", map[string]string{"workspaceId": wsPriv.ID, "filename": "Main.lean", "source": "theorem t : True := by sorry", "operation": "apply_tactic", "tactic": "trivial"}},
		}
		for _, pr := range privateProbes {
			rec := httptest.NewRecorder()
			mux.ServeHTTP(rec, newProxyReq(t, pr.method, pr.path, caller, pr.body))
			if rec.Code != http.StatusNotFound {
				t.Fatalf("caller %q %s %s on private workspace got %d (%s), want 404", caller, pr.method, pr.path, rec.Code, rec.Body.String())
			}
		}
	}
	// Bob attempting to fork or import-overwrite Alice's `private` workspace also receives `404` (Guest receives `401` before workspace lookup).
	for _, pr := range []struct {
		path string
		body any
	}{
		{"/api/workspaces/" + wsPriv.ID + "/fork", map[string]any{}},
		{"/api/workspaces/import?targetWs=" + wsPriv.ID, map[string]any{"files": []map[string]string{{"path": "Main.lean", "content": "-- pwn"}}}},
	} {
		recBob := httptest.NewRecorder()
		mux.ServeHTTP(recBob, newProxyReq(t, http.MethodPost, pr.path, "bob@example.edu", pr.body))
		if recBob.Code != http.StatusNotFound {
			t.Fatalf("Bob POST %s on Alice private workspace got %d (%s), want 404", pr.path, recBob.Code, recBob.Body.String())
		}
		recGuest := httptest.NewRecorder()
		mux.ServeHTTP(recGuest, newProxyReq(t, http.MethodPost, pr.path, "", pr.body))
		if recGuest.Code != http.StatusUnauthorized {
			t.Fatalf("Guest POST %s got %d, want 401", pr.path, recGuest.Code)
		}
	}
	if gotCalls := workerCalls.Load() - beforeCalls; gotCalls != 0 {
		t.Fatalf("expected 0 worker dispatches on rejected private workspace probes, got %d", gotCalls)
	}

	// 3. System sample (`01-logic`) and Alice's `public` workspace (`wsPublic`) for Bob & Guest:
	//    - Readable (`200`), `canWrite == false`, raw `ownerId` redacted on `wsPublic`.
	//    - Stateless `mutate` succeeds (`200`, `persisted == false`) without touching Alice's disk file.
	//    - Write endpoints return `403 Forbidden`.
	origPublicDisk, err := os.ReadFile(filepath.Join(wsRoot, wsPublic.ID, "Main.lean"))
	if err != nil {
		t.Fatalf("read Alice public Main.lean: %v", err)
	}
	for _, readableID := range []string{"01-logic", wsPublic.ID} {
		for _, caller := range []string{"bob@example.edu", ""} {
			recGet := httptest.NewRecorder()
			mux.ServeHTTP(recGet, newProxyReq(t, http.MethodGet, "/api/workspaces/"+readableID, caller, nil))
			if recGet.Code != http.StatusOK {
				t.Fatalf("caller %q GET %s got %d: %s", caller, readableID, recGet.Code, recGet.Body.String())
			}
			var snap WorkspaceSnapshot
			if err := json.Unmarshal(recGet.Body.Bytes(), &snap); err != nil {
				t.Fatalf("decode %s: %v", readableID, err)
			}
			if snap.CanWrite {
				t.Fatalf("caller %q expected canWrite=false on %s", caller, readableID)
			}
			if readableID == wsPublic.ID && snap.OwnerID != "" {
				t.Fatalf("expected Alice ownerId PII to be redacted for %q on public workspace, got %q", caller, snap.OwnerID)
			}

			// Stateless `POST /api/mutate` (`add_theorem`) works in memory (`persisted: false`) without modifying disk.
			recMut := httptest.NewRecorder()
			mux.ServeHTTP(recMut, newProxyReq(t, http.MethodPost, "/api/mutate", caller, prover.MutateRequest{
				WorkspaceID: readableID,
				Filename:    snap.ActiveFile,
				Source:      snap.Files[0].Source,
				Operation:   "add_theorem",
				DeclKind:    "theorem",
				DeclName:    "ephemeral_try",
				Goal:        "True",
			}))
			if recMut.Code != http.StatusOK {
				t.Fatalf("caller %q stateless mutate on %s failed: %d %s", caller, readableID, recMut.Code, recMut.Body.String())
			}
			var mutRes prover.MutateResponse
			if err := json.Unmarshal(recMut.Body.Bytes(), &mutRes); err != nil {
				t.Fatalf("decode mutate response: %v", err)
			}
			if mutRes.Persisted {
				t.Fatalf("expected persisted=false for non-owner %q on %s", caller, readableID)
			}

			// Direct writes (`PATCH`, `PUT .../files`, `POST .../rename`, `DELETE .../file`, `DELETE`) return `403`.
			for _, wr := range []struct {
				method string
				path   string
				body   any
			}{
				{http.MethodPatch, "/api/workspaces/" + readableID, map[string]string{"title": "Nope"}},
				{http.MethodPut, "/api/workspaces/" + readableID + "/files", map[string]any{"files": []map[string]any{{"path": "Main.lean", "source": "-- nope"}}}},
				{http.MethodPost, "/api/workspaces/" + readableID + "/rename", map[string]string{"oldPath": "Main.lean", "newPath": "Other.lean"}},
				{http.MethodDelete, "/api/workspaces/" + readableID + "/file?path=Main.lean", nil},
				{http.MethodDelete, "/api/workspaces/" + readableID, nil},
			} {
				recW := httptest.NewRecorder()
				mux.ServeHTTP(recW, newProxyReq(t, wr.method, wr.path, caller, wr.body))
				if recW.Code != http.StatusForbidden {
					t.Fatalf("caller %q %s %s got %d (%s), want 403", caller, wr.method, wr.path, recW.Code, recW.Body.String())
				}
			}
			// Bob attempting `POST /api/workspaces/import` targeting `01-logic` or Alice's `wsPublic` returns `403`.
			if caller == "bob@example.edu" {
				recImpZip := httptest.NewRecorder()
				mux.ServeHTTP(recImpZip, newProxyReq(t, http.MethodPost, "/api/workspaces/import?targetWs="+readableID, caller, []byte("not-even-a-zip")))
				if recImpZip.Code != http.StatusForbidden {
					t.Fatalf("Bob ZIP import into %s got %d (%s), want 403 before archive parse", readableID, recImpZip.Code, recImpZip.Body.String())
				}
				recImpJSON := httptest.NewRecorder()
				mux.ServeHTTP(recImpJSON, newProxyReq(t, http.MethodPost, "/api/workspaces/import", caller, map[string]any{
					"targetWorkspaceId": readableID,
					"files":             []map[string]string{{"path": "Main.lean", "content": "theorem x : True := trivial\n"}},
				}))
				if recImpJSON.Code != http.StatusForbidden {
					t.Fatalf("Bob JSON import into %s got %d (%s), want 403", readableID, recImpJSON.Code, recImpJSON.Body.String())
				}
			}
		}
	}
	afterPublicDisk, err := os.ReadFile(filepath.Join(wsRoot, wsPublic.ID, "Main.lean"))
	if err != nil {
		t.Fatalf("re-read Alice public Main.lean: %v", err)
	}
	if !bytes.Equal(origPublicDisk, afterPublicDisk) {
		t.Fatalf("Alice public Main.lean was mutated on disk by non-owner")
	}

	// 3b. Owner file mutations (`PUT .../files`, `POST .../rename`, `DELETE .../file`) on `wsMembers`
	//     preserve `Visibility == "members"` and `OwnerID == "alice@example.edu"`.
	recAliceBatch := httptest.NewRecorder()
	mux.ServeHTTP(recAliceBatch, newProxyReq(t, http.MethodPut, "/api/workspaces/"+wsMembers.ID+"/files", "alice@example.edu", map[string]any{
		"files": []map[string]any{
			{"path": "Main.lean", "source": "theorem main_ok : True := trivial\n"},
			{"path": "Extra.lean", "source": "theorem extra_ok : True := trivial\n"},
		},
	}))
	if recAliceBatch.Code != http.StatusOK {
		t.Fatalf("Alice batch save failed: %d %s", recAliceBatch.Code, recAliceBatch.Body.String())
	}
	recAliceRen := httptest.NewRecorder()
	mux.ServeHTTP(recAliceRen, newProxyReq(t, http.MethodPost, "/api/workspaces/"+wsMembers.ID+"/rename", "alice@example.edu", map[string]string{
		"oldPath": "Extra.lean",
		"newPath": "RenamedExtra.lean",
	}))
	if recAliceRen.Code != http.StatusOK {
		t.Fatalf("Alice rename failed: %d %s", recAliceRen.Code, recAliceRen.Body.String())
	}
	recAliceDel := httptest.NewRecorder()
	mux.ServeHTTP(recAliceDel, newProxyReq(t, http.MethodDelete, "/api/workspaces/"+wsMembers.ID+"/file?path=RenamedExtra.lean", "alice@example.edu", nil))
	if recAliceDel.Code != http.StatusOK {
		t.Fatalf("Alice delete file failed: %d %s", recAliceDel.Code, recAliceDel.Body.String())
	}
	var afterLifeSnap WorkspaceSnapshot
	if err := json.Unmarshal(recAliceDel.Body.Bytes(), &afterLifeSnap); err != nil {
		t.Fatalf("decode Alice snapshot after lifecycle: %v", err)
	}
	if afterLifeSnap.Visibility != VisibilityMembers || afterLifeSnap.OwnerID != "alice@example.edu" || !afterLifeSnap.CanWrite {
		t.Fatalf("expected members visibility & Alice ownership preserved across save/rename/delete, got %+v", afterLifeSnap.WorkspaceMeta)
	}
	recBobStillReads := httptest.NewRecorder()
	mux.ServeHTTP(recBobStillReads, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsMembers.ID, "bob@example.edu", nil))
	if recBobStillReads.Code != http.StatusOK {
		t.Fatalf("expected wsMembers to remain readable for Bob after owner file ops, got %d", recBobStillReads.Code)
	}

	// 4. Bob forks `01-logic` with unsaved playground edits -> creates a `private`, `canWrite=true`, `ws_<32hex>` workspace owned by Bob.
	editedSrc := "-- Bob forked from playground\ntheorem bob_thm : True := trivial\n"
	recFork := httptest.NewRecorder()
	mux.ServeHTTP(recFork, newProxyReq(t, http.MethodPost, "/api/workspaces/01-logic/fork", "bob@example.edu", map[string]any{
		"title":      "Bob Logic Notes",
		"activeFile": "IntuitionisticLogic.lean",
		"files": []map[string]any{
			{"path": "IntuitionisticLogic.lean", "source": editedSrc},
		},
	}))
	if recFork.Code != http.StatusCreated {
		t.Fatalf("Bob fork 01-logic failed: %d %s", recFork.Code, recFork.Body.String())
	}
	var bobFork WorkspaceSnapshot
	if err := json.Unmarshal(recFork.Body.Bytes(), &bobFork); err != nil {
		t.Fatalf("decode Bob fork: %v", err)
	}
	if !randomWsIDRe.MatchString(bobFork.ID) || !bobFork.CanWrite || bobFork.Visibility != VisibilityPrivate {
		t.Fatalf("unexpected Bob fork metadata: %+v", bobFork.WorkspaceMeta)
	}
	if len(bobFork.Files) != 1 || bobFork.Files[0].Source != editedSrc {
		t.Fatalf("expected Bob playground overrides preserved in fork, got: %+v", bobFork.Files)
	}
	recAliceProbe := httptest.NewRecorder()
	mux.ServeHTTP(recAliceProbe, newProxyReq(t, http.MethodGet, "/api/workspaces/"+bobFork.ID, "alice@example.edu", nil))
	if recAliceProbe.Code != http.StatusNotFound {
		t.Fatalf("Alice GET Bob private fork got %d, want 404", recAliceProbe.Code)
	}
}

func TestPublicModeStatelessPlaygroundZeroDiskWrites(t *testing.T) {
	nonExistentRoot := filepath.Join(t.TempDir(), "should-not-be-created")
	_, mux := buildAuthTestStack(t, nonExistentRoot, AuthConfig{
		Mode: AuthModePublic,
	}, StoreConfig{
		SharedMode:   true,
		ReadOnlyDisk: true,
	}, nil)

	// 1. Multi-file embedded sample `04-type-safety` opens, elaborates, mutates in memory, and exports without disk writes.
	recOpen := httptest.NewRecorder()
	reqOpen := httptest.NewRequest(http.MethodGet, "/api/workspaces/04-type-safety", nil)
	reqOpen.Host = "proof.example.edu"
	mux.ServeHTTP(recOpen, reqOpen)
	if recOpen.Code != http.StatusOK {
		t.Fatalf("public GET 04-type-safety failed: %d %s", recOpen.Code, recOpen.Body.String())
	}
	var snap WorkspaceSnapshot
	if err := json.Unmarshal(recOpen.Body.Bytes(), &snap); err != nil {
		t.Fatalf("decode 04-type-safety: %v", err)
	}
	if snap.CanWrite || len(snap.Files) != 3 {
		t.Fatalf("expected 3 read-only files in 04-type-safety, got canWrite=%v len=%d", snap.CanWrite, len(snap.Files))
	}

	// 2. Persistence endpoints (`POST /api/workspaces`, `POST .../fork`, `POST .../import`) return `403` in `public` mode.
	for _, p := range []string{"/api/workspaces", "/api/workspaces/04-type-safety/fork", "/api/workspaces/import"} {
		rec := httptest.NewRecorder()
		req := httptest.NewRequest(http.MethodPost, p, strings.NewReader(`{"title":"x"}`))
		req.Host = "proof.example.edu"
		req.Header.Set("Content-Type", "application/json")
		mux.ServeHTTP(rec, req)
		if rec.Code != http.StatusForbidden {
			t.Fatalf("public mode POST %s got %d (%s), want 403", p, rec.Code, rec.Body.String())
		}
	}

	if _, err := os.Stat(nonExistentRoot); !os.IsNotExist(err) {
		t.Fatalf("expected AUTH_MODE=public not to create workspaces directory %q (stat err=%v)", nonExistentRoot, err)
	}
}

func TestUnownedWorkspaceClaimSkipAndPerUserQuota(t *testing.T) {
	wsRoot := t.TempDir()
	legacyDir := filepath.Join(wsRoot, "legacy-seminar-notes")
	if err := os.MkdirAll(legacyDir, 0o755); err != nil {
		t.Fatalf("mkdir unowned dir: %v", err)
	}
	if err := os.WriteFile(filepath.Join(legacyDir, "Notes.lean"), []byte("theorem old_note : True := trivial\n"), 0o644); err != nil {
		t.Fatalf("write lean file: %v", err)
	}

	// 1. Without `LegacyOwner`, unowned folder is safely skipped in shared mode (neither deleted nor exposed).
	_, muxSkipped := buildAuthTestStack(t, wsRoot, AuthConfig{Mode: AuthModeProxy}, StoreConfig{
		SharedMode: true,
	}, nil)
	recProbe := httptest.NewRecorder()
	muxSkipped.ServeHTTP(recProbe, newProxyReq(t, http.MethodGet, "/api/workspaces/legacy-seminar-notes", "alice", nil))
	if recProbe.Code != http.StatusNotFound {
		t.Fatalf("expected unowned workspace to be hidden (404) without LegacyOwner, got %d", recProbe.Code)
	}

	// 2. With `LegacyOwner: "alice"` and `MaxWorkspacesPerOwner: 2`, `legacy-seminar-notes` is claimed in-place for `alice` (count = 1).
	_, muxClaimed := buildAuthTestStack(t, wsRoot, AuthConfig{Mode: AuthModeProxy}, StoreConfig{
		SharedMode:            true,
		LegacyOwner:           "alice",
		MaxWorkspacesPerOwner: 2,
	}, nil)
	recAliceLegacy := httptest.NewRecorder()
	muxClaimed.ServeHTTP(recAliceLegacy, newProxyReq(t, http.MethodGet, "/api/workspaces/legacy-seminar-notes", "alice", nil))
	if recAliceLegacy.Code != http.StatusOK {
		t.Fatalf("expected claimed workspace to open for alice, got %d: %s", recAliceLegacy.Code, recAliceLegacy.Body.String())
	}
	recBobLegacy := httptest.NewRecorder()
	muxClaimed.ServeHTTP(recBobLegacy, newProxyReq(t, http.MethodGet, "/api/workspaces/legacy-seminar-notes", "bob", nil))
	if recBobLegacy.Code != http.StatusNotFound {
		t.Fatalf("expected claimed workspace to stay private from bob (404), got %d", recBobLegacy.Code)
	}

	// Alice creates workspace #2 (hits quota = 2) -> succeeds; workspace #3 -> rejected `403` (`ErrWorkspaceQuotaExceeded`).
	recCreate2 := httptest.NewRecorder()
	muxClaimed.ServeHTTP(recCreate2, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice", map[string]string{"title": "Second"}))
	if recCreate2.Code != http.StatusCreated {
		t.Fatalf("Alice 2nd workspace failed: %d %s", recCreate2.Code, recCreate2.Body.String())
	}
	recCreate3 := httptest.NewRecorder()
	muxClaimed.ServeHTTP(recCreate3, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice", map[string]string{"title": "Over Quota"}))
	if recCreate3.Code != http.StatusForbidden {
		t.Fatalf("Alice 3rd workspace expected 403 quota error, got %d: %s", recCreate3.Code, recCreate3.Body.String())
	}

	// Bob's quota is independent — Bob can create his own workspace cleanly.
	recBobCreate := httptest.NewRecorder()
	muxClaimed.ServeHTTP(recBobCreate, newProxyReq(t, http.MethodPost, "/api/workspaces", "bob", map[string]string{"title": "Bob First"}))
	if recBobCreate.Code != http.StatusCreated {
		t.Fatalf("Bob workspace creation should be unaffected by Alice quota, got %d: %s", recBobCreate.Code, recBobCreate.Body.String())
	}
}

func TestXForwardedForMultiHeaderPortStrippingMalformedStopAndLoopbackPeerGuard(t *testing.T) {
	authCfg := AuthConfig{
		Mode:                  AuthModeProxy,
		TrustedProxyCIDRs:     "127.0.0.0/8,10.10.0.0/16",
		ProxyUserHeader:       "X-Forwarded-User",
		AllowPublicPlayground: true,
	}
	_, mux := buildAuthTestStack(t, t.TempDir(), authCfg, StoreConfig{SharedMode: true}, nil)
	auth, err := NewAuthenticator(authCfg)
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}

	// 1. Multi-header `X-Forwarded-For`: client spoofs first header line, trusted proxy appends second header line.
	multiXFF := newProxyReq(t, http.MethodGet, "/api/status", "", nil)
	multiXFF.RemoteAddr = "10.10.0.2:41000"
	multiXFF.Header.Del("X-Forwarded-For")
	multiXFF.Header.Add("X-Forwarded-For", "1.2.3.4")
	multiXFF.Header.Add("X-Forwarded-For", "203.0.113.55, 10.10.0.8")
	if got := auth.ResolveActor(multiXFF).Key; got != "ip:203.0.113.55" {
		t.Fatalf("expected multi-header XFF to resolve rightmost untrusted ip:203.0.113.55, got %q", got)
	}

	// 2. `ip:port` entries (both IPv4 and bracketed IPv6) strip ports cleanly.
	v4PortReq := newProxyReq(t, http.MethodGet, "/api/status", "", nil)
	v4PortReq.RemoteAddr = "10.10.0.2:41000"
	v4PortReq.Header.Set("X-Forwarded-For", "198.51.100.88:54321, 10.10.0.5:8080")
	if got := auth.ResolveActor(v4PortReq).Key; got != "ip:198.51.100.88" {
		t.Fatalf("expected IPv4:port XFF to resolve ip:198.51.100.88, got %q", got)
	}

	v6PortReq := newProxyReq(t, http.MethodGet, "/api/status", "", nil)
	v6PortReq.RemoteAddr = "10.10.0.2:41000"
	v6PortReq.Header.Set("X-Forwarded-For", "[2001:db8::9]:8443, 10.10.0.5")
	if got := auth.ResolveActor(v6PortReq).Key; got != "ip:2001:db8::9" {
		t.Fatalf("expected [IPv6]:port XFF to resolve ip:2001:db8::9, got %q", got)
	}

	// 3. Malformed XFF token stops the right-to-left walk (`break`) rather than continuing into client-spoofed prefix.
	malformedXFF := newProxyReq(t, http.MethodGet, "/api/status", "", nil)
	malformedXFF.RemoteAddr = "10.10.0.2:41000"
	malformedXFF.Header.Set("X-Forwarded-For", "1.2.3.4, not_an_ip_token, 10.10.0.5")
	if got := auth.ResolveActor(malformedXFF).Key; got != "ip:10.10.0.2" {
		t.Fatalf("expected malformed XFF hop to stop leftward walk and fall back to peer ip:10.10.0.2, got %q", got)
	}

	// 4. Multiple / conflicting `X-Forwarded-User` header lines are rejected with 403 (`ErrUntrustedProxy`).
	for _, headers := range [][]string{
		{"alice@example.edu", "bob@example.edu"},
		{"alice@example.edu", ""},
		{"", "alice@example.edu"},
		{"alice@example.edu", "alice@example.edu"},
	} {
		dupReq := newProxyReq(t, http.MethodGet, "/api/status", "", nil)
		dupReq.Header.Del("X-Forwarded-User")
		for _, h := range headers {
			dupReq.Header.Add("X-Forwarded-User", h)
		}
		recDup := httptest.NewRecorder()
		mux.ServeHTTP(recDup, dupReq)
		if recDup.Code != http.StatusForbidden {
			t.Fatalf("expected 403 for multi-header X-Forwarded-User %v, got %d", headers, recDup.Code)
		}
	}

	// 5. Non-loopback peer sending `Host: 127.0.0.1:8420` over plain HTTP is rejected with 403 (`ErrHTTPSRequired`),
	//    while actual loopback peer (`127.0.0.1`) + loopback Host (`127.0.0.2:8420`) over plain HTTP is exempted.
	remotePlainLoopHost := httptest.NewRequest(http.MethodGet, "/api/status", nil)
	remotePlainLoopHost.Host = "127.0.0.1:8420"
	remotePlainLoopHost.RemoteAddr = "10.10.0.5:41000"
	remotePlainLoopHost.Header.Set("X-Forwarded-User", "alice@example.edu")
	recRemotePlain := httptest.NewRecorder()
	mux.ServeHTTP(recRemotePlain, remotePlainLoopHost)
	if recRemotePlain.Code != http.StatusForbidden {
		t.Fatalf("expected 403 ErrHTTPSRequired when non-loopback proxy sends Host: 127.0.0.1 over plain HTTP, got %d", recRemotePlain.Code)
	}

	localPlainLoopHost := httptest.NewRequest(http.MethodGet, "/api/status", nil)
	localPlainLoopHost.Host = "127.0.0.2:8420"
	localPlainLoopHost.RemoteAddr = "127.0.0.1:41000"
	localPlainLoopHost.Header.Set("X-Forwarded-User", "alice@example.edu")
	recLocalPlain := httptest.NewRecorder()
	mux.ServeHTTP(recLocalPlain, localPlainLoopHost)
	if recLocalPlain.Code != http.StatusOK {
		t.Fatalf("expected 200 OK when loopback proxy sends Host: 127.0.0.2:8420 over plain HTTP, got %d: %s", recLocalPlain.Code, recLocalPlain.Body.String())
	}
}

func TestProxyAuthNavigationURLsAndPublicVisibility(t *testing.T) {
	// 1. ValidateAuthNavigationURL blocks open-redirect, backslash, non-loopback plain HTTP, and script schemes.
	for _, bad := range []string{
		"//evil.example.com/login",
		"/\\evil.example.com/login",
		"javascript:alert(1)",
		"data:text/html,<h1>hi</h1>",
		"http://sso.example.edu/login",
		"https://user:secret@sso.example.edu/login",
		"/oauth2/sign_in\r\nX-Injected: 1",
	} {
		if _, err := ValidateAuthNavigationURL(bad, false); err == nil {
			t.Fatalf("expected unsafe auth navigation URL %q to be rejected", bad)
		}
	}
	for _, good := range []string{
		"",
		"/oauth2/sign_in",
		"/oauth2/sign_out?rd=%2F",
		"https://sso.example.edu/oidc/logout",
		"http://127.0.0.1:4180/oauth2/sign_in",
	} {
		if _, err := ValidateAuthNavigationURL(good, false); err != nil {
			t.Fatalf("expected auth navigation URL %q to be accepted, got %v", good, err)
		}
	}

	wsRoot := t.TempDir()
	authCfg := AuthConfig{
		Mode:                  AuthModeProxy,
		AllowPublicPlayground: true,
		LoginURL:              "/oauth2/sign_in",
		LogoutURL:             "https://sso.example.edu/logout",
	}
	_, mux := buildAuthTestStack(t, wsRoot, authCfg, StoreConfig{SharedMode: true}, nil)

	// 2. `/api/status` exposes `authLoginUrl` and `authLogoutUrl` in proxy mode for both guest and signed-in users.
	recGuestStatus := httptest.NewRecorder()
	mux.ServeHTTP(recGuestStatus, newProxyReq(t, http.MethodGet, "/api/status", "", nil))
	if recGuestStatus.Code != http.StatusOK {
		t.Fatalf("guest /api/status: %d %s", recGuestStatus.Code, recGuestStatus.Body.String())
	}
	var guestSt StatusResponse
	_ = json.Unmarshal(recGuestStatus.Body.Bytes(), &guestSt)
	if guestSt.AuthLoginURL != "/oauth2/sign_in" || guestSt.AuthLogoutURL != "https://sso.example.edu/logout" || guestSt.Authenticated {
		t.Fatalf("unexpected guest status: %+v", guestSt)
	}

	// 3. Alice creates 3 workspaces (`private` by default), switches one to `unlisted` and one to `public`.
	createFor := func(user, title string) WorkspaceSnapshot {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newProxyReq(t, http.MethodPost, "/api/workspaces", user, map[string]string{"title": title}))
		if rec.Code != http.StatusCreated {
			t.Fatalf("create %q for %s: %d %s", title, user, rec.Code, rec.Body.String())
		}
		var snap WorkspaceSnapshot
		_ = json.Unmarshal(rec.Body.Bytes(), &snap)
		if snap.Visibility != VisibilityPrivate {
			t.Fatalf("expected secure default visibility 'private', got %q", snap.Visibility)
		}
		return snap
	}

	wsPriv := createFor("alice@example.edu", "Alice Secret Research")
	wsMembers := createFor("alice@example.edu", "Alice Members Draft")
	wsPub := createFor("alice@example.edu", "Course Exercise 01")

	recSetMembers := httptest.NewRecorder()
	mux.ServeHTTP(recSetMembers, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsMembers.ID, "alice@example.edu", map[string]string{
		"visibility": "members",
	}))
	if recSetMembers.Code != http.StatusOK {
		t.Fatalf("set members: %d %s", recSetMembers.Code, recSetMembers.Body.String())
	}

	recSetPub := httptest.NewRecorder()
	mux.ServeHTTP(recSetPub, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsPub.ID, "alice@example.edu", map[string]string{
		"visibility": "public",
	}))
	if recSetPub.Code != http.StatusOK {
		t.Fatalf("set public: %d %s", recSetPub.Code, recSetPub.Body.String())
	}

	// 4. Bob's Quick Switcher (`GET /api/workspaces`) contains zero unpinned workspaces from Alice,
	//    while `GET /api/workspaces?scope=portal` lists BOTH `wsMembers` and `wsPub` (with `ownerLabel == "alice"` and raw email redacted),
	//    and omits `wsPriv`.
	recBobQuick := httptest.NewRecorder()
	mux.ServeHTTP(recBobQuick, newProxyReq(t, http.MethodGet, "/api/workspaces", "bob@example.edu", nil))
	if recBobQuick.Code != http.StatusOK {
		t.Fatalf("Bob quick list workspaces: %d %s", recBobQuick.Code, recBobQuick.Body.String())
	}
	var bobQuick WorkspaceQueryResult
	_ = json.Unmarshal(recBobQuick.Body.Bytes(), &bobQuick)
	for _, w := range bobQuick.Workspaces {
		if w.ID == wsPriv.ID || w.ID == wsMembers.ID || w.ID == wsPub.ID {
			t.Fatalf("Bob quick switcher leaked unpinned Alice workspace %q", w.ID)
		}
	}
	if bobQuick.PortalTotal != 2 {
		t.Fatalf("expected Bob portalTotal=2 (wsMembers + wsPub), got %d", bobQuick.PortalTotal)
	}

	recBobPortal := httptest.NewRecorder()
	mux.ServeHTTP(recBobPortal, newProxyReq(t, http.MethodGet, "/api/workspaces?scope=portal", "bob@example.edu", nil))
	if recBobPortal.Code != http.StatusOK {
		t.Fatalf("Bob portal list workspaces: %d %s", recBobPortal.Code, recBobPortal.Body.String())
	}
	var bobPortal WorkspaceQueryResult
	_ = json.Unmarshal(recBobPortal.Body.Bytes(), &bobPortal)

	var sawMembers, sawPub *WorkspaceMeta
	for i := range bobPortal.Workspaces {
		w := &bobPortal.Workspaces[i]
		if w.ID == wsPriv.ID {
			t.Fatalf("Bob portal leaked private workspace %q", w.ID)
		}
		if w.ID == wsMembers.ID {
			sawMembers = w
		}
		if w.ID == wsPub.ID {
			sawPub = w
		}
	}
	if sawMembers == nil || sawPub == nil {
		t.Fatalf("expected Bob portal to discover both wsMembers and wsPub, got %+v", bobPortal.Workspaces)
	}
	if sawMembers.CanWrite || sawMembers.OwnerID != "" || sawMembers.OwnerLabel != "alice" || sawMembers.Visibility != VisibilityMembers {
		t.Fatalf("unexpected members workspace metadata for Bob: %+v", *sawMembers)
	}
	if sawPub.CanWrite || sawPub.OwnerID != "" || sawPub.OwnerLabel != "alice" || sawPub.Visibility != VisibilityPublic {
		t.Fatalf("unexpected public workspace metadata for Bob: %+v", *sawPub)
	}

	// Unauthenticated Guest NEVER receives user workspaces in `GET /api/workspaces` or `scope=portal` (only Built-in Samples).
	for _, guestURL := range []string{"/api/workspaces", "/api/workspaces?scope=portal"} {
		recGuestList := httptest.NewRecorder()
		mux.ServeHTTP(recGuestList, newProxyReq(t, http.MethodGet, guestURL, "", nil))
		var guestList WorkspaceQueryResult
		_ = json.Unmarshal(recGuestList.Body.Bytes(), &guestList)
		for _, w := range guestList.Workspaces {
			if w.OwnerID != OwnerSystem {
				t.Fatalf("expected anonymous guest %s to omit all user workspaces, leaked %+v", guestURL, w)
			}
		}
	}
	// Guest direct-link `GET /api/workspaces/{wsPub}` succeeds with both `OwnerID` and `OwnerLabel` redacted.
	recGuestPub := httptest.NewRecorder()
	mux.ServeHTTP(recGuestPub, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsPub.ID, "", nil))
	if recGuestPub.Code != http.StatusOK {
		t.Fatalf("expected guest direct link to public workspace to succeed, got %d", recGuestPub.Code)
	}
	var guestPubSnap WorkspaceSnapshot
	_ = json.Unmarshal(recGuestPub.Body.Bytes(), &guestPubSnap)
	if guestPubSnap.OwnerID != "" || guestPubSnap.OwnerLabel != "" || guestPubSnap.CanWrite {
		t.Fatalf("expected guest direct link to redact ownerId and ownerLabel, got %+v", guestPubSnap.WorkspaceMeta)
	}

	// Bob cannot write or change visibility on Alice's public workspace (`403`), and his fork defaults to `private`.
	recBobPatch := httptest.NewRecorder()
	mux.ServeHTTP(recBobPatch, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsPub.ID, "bob@example.edu", map[string]string{
		"title": "Hijacked",
	}))
	if recBobPatch.Code != http.StatusForbidden {
		t.Fatalf("expected 403 when Bob patches Alice public workspace, got %d", recBobPatch.Code)
	}

	recBobFork := httptest.NewRecorder()
	mux.ServeHTTP(recBobFork, newProxyReq(t, http.MethodPost, "/api/workspaces/"+wsPub.ID+"/fork", "bob@example.edu", nil))
	if recBobFork.Code != http.StatusCreated {
		t.Fatalf("Bob fork public workspace: %d %s", recBobFork.Code, recBobFork.Body.String())
	}
	var bobForkSnap WorkspaceSnapshot
	_ = json.Unmarshal(recBobFork.Body.Bytes(), &bobForkSnap)
	if bobForkSnap.Visibility != VisibilityPrivate || !bobForkSnap.CanWrite || bobForkSnap.OwnerID != "bob@example.edu" {
		t.Fatalf("expected forked copy of public workspace to default to private owned by Bob, got %+v", bobForkSnap.WorkspaceMeta)
	}

	// Rebooting store from `wsRoot` preserves `VisibilityPublic` on disk.
	_, muxReboot := buildAuthTestStack(t, wsRoot, authCfg, StoreConfig{SharedMode: true}, nil)
	recBobOpenAfterReboot := httptest.NewRecorder()
	muxReboot.ServeHTTP(recBobOpenAfterReboot, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsPub.ID, "bob@example.edu", nil))
	if recBobOpenAfterReboot.Code != http.StatusOK {
		t.Fatalf("expected public workspace to survive store reboot, got %d", recBobOpenAfterReboot.Code)
	}
}

func TestPublicListingGovernanceAndCap(t *testing.T) {
	authCfg := AuthConfig{
		Mode:                  AuthModeProxy,
		AllowPublicPlayground: true,
	}

	// Part A: `AllowPublicListing: false` rejects promoting workspaces to `public`, suppresses any
	// pre-existing `public` workspace from `GET /api/workspaces`, and exposes `allowPublicListing: false` in `/api/status`.
	wsRoot := t.TempDir()
	_, muxOpen := buildAuthTestStack(t, wsRoot, authCfg, StoreConfig{SharedMode: true}, nil)

	createPublicFor := func(mux *http.ServeMux, user, title string) WorkspaceSnapshot {
		t.Helper()
		recCreate := httptest.NewRecorder()
		mux.ServeHTTP(recCreate, newProxyReq(t, http.MethodPost, "/api/workspaces", user, map[string]string{"title": title}))
		if recCreate.Code != http.StatusCreated {
			t.Fatalf("create %s: %d %s", title, recCreate.Code, recCreate.Body.String())
		}
		var snap WorkspaceSnapshot
		_ = json.Unmarshal(recCreate.Body.Bytes(), &snap)

		recPatch := httptest.NewRecorder()
		mux.ServeHTTP(recPatch, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+snap.ID, user, map[string]string{
			"visibility": VisibilityPublic,
		}))
		if recPatch.Code != http.StatusOK {
			t.Fatalf("publish %s: %d %s", title, recPatch.Code, recPatch.Body.String())
		}
		_ = json.Unmarshal(recPatch.Body.Bytes(), &snap)
		return snap
	}

	preExistingPub := createPublicFor(muxOpen, "alice@example.edu", "Pre-Exam Public Demo")

	allowFalse := false
	_, muxExam := buildAuthTestStack(t, wsRoot, authCfg, StoreConfig{
		SharedMode:         true,
		AllowPublicListing: &allowFalse,
	}, nil)

	recSt := httptest.NewRecorder()
	muxExam.ServeHTTP(recSt, newProxyReq(t, http.MethodGet, "/api/status", "alice@example.edu", nil))
	if recSt.Code != http.StatusOK {
		t.Fatalf("/api/status: %d", recSt.Code)
	}
	var st StatusResponse
	_ = json.Unmarshal(recSt.Body.Bytes(), &st)
	if st.AllowPublicListing {
		t.Fatalf("expected allowPublicListing=false in /api/status, got %+v", st)
	}

	// Creating a new workspace and trying to promote it to `public` or `members` is rejected `403` when `AllowPublicListing: false`.
	recNew := httptest.NewRecorder()
	muxExam.ServeHTTP(recNew, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice@example.edu", map[string]string{"title": "Exam Submission"}))
	var examWs WorkspaceSnapshot
	_ = json.Unmarshal(recNew.Body.Bytes(), &examWs)

	for _, deniedVis := range []string{VisibilityPublic, VisibilityMembers} {
		recDenied := httptest.NewRecorder()
		muxExam.ServeHTTP(recDenied, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+examWs.ID, "alice@example.edu", map[string]string{
			"visibility": deniedVis,
		}))
		if recDenied.Code != http.StatusForbidden {
			t.Fatalf("expected 403 when promoting to %s with AllowPublicListing=false, got %d: %s", deniedVis, recDenied.Code, recDenied.Body.String())
		}
	}

	// Pre-existing `public` workspace on disk is omitted from Bob's and Guest's `GET /api/workspaces` and `scope=portal`,
	// AND direct link reads by peers (`Bob`) are also blocked (`404`) during exam lockdown,
	// while owner Alice can still read and demote it back to `private`.
	for _, actor := range []string{"bob@example.edu", ""} {
		for _, urlPath := range []string{"/api/workspaces", "/api/workspaces?scope=portal"} {
			recList := httptest.NewRecorder()
			muxExam.ServeHTTP(recList, newProxyReq(t, http.MethodGet, urlPath, actor, nil))
			var listResp WorkspaceQueryResult
			_ = json.Unmarshal(recList.Body.Bytes(), &listResp)
			for _, w := range listResp.Workspaces {
				if w.ID == preExistingPub.ID {
					t.Fatalf("expected pre-existing public workspace %q to be suppressed from %s for actor %q", preExistingPub.ID, urlPath, actor)
				}
			}
		}
	}
	recBobDirectExam := httptest.NewRecorder()
	muxExam.ServeHTTP(recBobDirectExam, newProxyReq(t, http.MethodGet, "/api/workspaces/"+preExistingPub.ID, "bob@example.edu", nil))
	if recBobDirectExam.Code != http.StatusNotFound {
		t.Fatalf("expected Bob direct GET on pre-existing public workspace with AllowPublicListing=false to return 404, got %d", recBobDirectExam.Code)
	}

	recDemote := httptest.NewRecorder()
	muxExam.ServeHTTP(recDemote, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+preExistingPub.ID, "alice@example.edu", map[string]string{
		"visibility": VisibilityPrivate,
	}))
	if recDemote.Code != http.StatusOK {
		t.Fatalf("expected owner to be able to demote pre-existing public workspace to private, got %d: %s", recDemote.Code, recDemote.Body.String())
	}

	// Part B: `MaxPublicListed` caps the number of shared portal workspaces returned in `GET /api/workspaces?scope=portal`,
	// while Quick Switcher (`GET /api/workspaces`) remains isolated from unpinned peer activity.
	capRoot := t.TempDir()
	_, muxCapped := buildAuthTestStack(t, capRoot, authCfg, StoreConfig{
		SharedMode:      true,
		MaxPublicListed: 3,
	}, nil)

	for i := 1; i <= 5; i++ {
		createPublicFor(muxCapped, fmt.Sprintf("student%d@example.edu", i), fmt.Sprintf("Public Proof %d", i))
	}
	createPublicFor(muxCapped, "viewer@example.edu", "Viewer Own Public")

	recViewerQuick := httptest.NewRecorder()
	muxCapped.ServeHTTP(recViewerQuick, newProxyReq(t, http.MethodGet, "/api/workspaces", "viewer@example.edu", nil))
	var quickRes WorkspaceQueryResult
	_ = json.Unmarshal(recViewerQuick.Body.Bytes(), &quickRes)
	for _, w := range quickRes.Workspaces {
		if !w.CanWrite && w.OwnerID != OwnerSystem {
			t.Fatalf("expected viewer quick switcher to contain 0 unpinned student workspaces, got %+v", w)
		}
	}
	if quickRes.OwnedTotal != 1 || quickRes.PortalTotal != 3 {
		t.Fatalf("expected ownedTotal=1 portalTotal=3, got owned=%d portal=%d", quickRes.OwnedTotal, quickRes.PortalTotal)
	}

	recViewerPortal := httptest.NewRecorder()
	muxCapped.ServeHTTP(recViewerPortal, newProxyReq(t, http.MethodGet, "/api/workspaces?scope=portal", "viewer@example.edu", nil))
	var portalRes WorkspaceQueryResult
	_ = json.Unmarshal(recViewerPortal.Body.Bytes(), &portalRes)
	if len(portalRes.Workspaces) != 3 || portalRes.Total != 3 {
		t.Fatalf("expected 3 capped portal workspaces, got len=%d total=%d", len(portalRes.Workspaces), portalRes.Total)
	}
}

func newCountingKernelFuncAdapter(calls *atomic.Int64, forceNoKern *atomic.Bool) funcAdapter {
	return funcAdapter(func(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
		calls.Add(1)
		if forceNoKern != nil && forceNoKern.Load() {
			return nil, prover.ErrWorkerUnavailable
		}
		return &prover.ProofForest{
			EnvironmentID: "lean4-proof-only",
			Language:      "lean4",
			FileExt:       ".lean",
			Filename:      in.Filename,
			Source:        in.Source,
			SourceHash:    prover.ComputeSourceHash(in.Source),
			EngineMode:    "lean4-proof-only",
			EngineVersion: "Lean 4.36.0",
			Trees: []prover.DerivationTree{{
				ID:        "tree_" + strings.TrimSuffix(filepath.Base(in.Filename), ".lean"),
				Name:      "verified_" + filepath.Base(in.Filename),
				DeclKind:  "theorem",
				Statement: "True",
				Verdict:   "verified",
				RootID:    "n0",
				Nodes: []*prover.DerivationNode{{
					ID:     "n0",
					TreeID: "tree_" + strings.TrimSuffix(filepath.Base(in.Filename), ".lean"),
					Goal:   "True",
					Status: "closed",
				}},
			}},
			Stats: prover.ForestStats{TotalTrees: 1, TotalNodes: 1},
		}, nil
	})
}

func TestZeroComputePublicLinkForestCacheAndPinnedPortal(t *testing.T) {
	wsRoot := t.TempDir()
	closedAuth := AuthConfig{
		Mode:                  AuthModeProxy,
		AllowPublicPlayground: false,
	}
	var elabCalls1, elabCallsReboot atomic.Int64
	var forceNoKern atomic.Bool
	_, mux := buildAuthTestStack(t, wsRoot, closedAuth, StoreConfig{SharedMode: true}, newCountingKernelFuncAdapter(&elabCalls1, &forceNoKern))

	createWs := func(user, title string) WorkspaceSnapshot {
		t.Helper()
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newProxyReq(t, http.MethodPost, "/api/workspaces", user, map[string]string{"title": title}))
		if rec.Code != http.StatusCreated {
			t.Fatalf("create %s: %d %s", title, rec.Code, rec.Body.String())
		}
		var snap WorkspaceSnapshot
		_ = json.Unmarshal(rec.Body.Bytes(), &snap)
		return snap
	}

	wsPriv := createWs("alice@example.edu", "Alice Private Lab Notes")
	wsMembers := createWs("alice@example.edu", "Alice Lab Seminar Algebra")
	wsPub := createWs("alice@example.edu", "Alice Conference Artifact")

	// Alice populates 2 files in `wsPub`, promotes `wsMembers` to `members`, and `wsPub` to `public` (warming both files into `.forest-cache`).
	recSave := httptest.NewRecorder()
	mux.ServeHTTP(recSave, newProxyReq(t, http.MethodPut, "/api/workspaces/"+wsPub.ID+"/files", "alice@example.edu", map[string]any{
		"files": []map[string]any{
			{"path": "Main.lean", "source": "import Lemma\ntheorem main_thm : True := lemma_thm\n"},
			{"path": "Lemma.lean", "source": "theorem lemma_thm : True := trivial\n"},
		},
		"activeFile": "Main.lean",
		"elaborate":  true,
		"setActive":  true,
	}))
	if recSave.Code != http.StatusOK {
		t.Fatalf("save multi-file wsPub: %d %s", recSave.Code, recSave.Body.String())
	}

	recSetMembers := httptest.NewRecorder()
	mux.ServeHTTP(recSetMembers, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsMembers.ID, "alice@example.edu", map[string]string{
		"visibility": VisibilityMembers,
	}))
	if recSetMembers.Code != http.StatusOK {
		t.Fatalf("promote wsMembers: %d %s", recSetMembers.Code, recSetMembers.Body.String())
	}

	recSetPub := httptest.NewRecorder()
	mux.ServeHTTP(recSetPub, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsPub.ID, "alice@example.edu", map[string]string{
		"visibility": VisibilityPublic,
	}))
	if recSetPub.Code != http.StatusOK {
		t.Fatalf("promote wsPub: %d %s", recSetPub.Code, recSetPub.Body.String())
	}

	// Non-owner Bob running `POST /api/elaborate` with unsaved overlays and bogus filenames MUST NOT poison or bloat `.forest-cache`.
	cacheDir := filepath.Join(wsRoot, ".forest-cache", wsPub.ID)
	entriesBeforeBob, err := os.ReadDir(cacheDir)
	if err != nil || len(entriesBeforeBob) != 2 {
		t.Fatalf("expected exactly 2 pre-warmed forest cache files on disk, got len=%d err=%v", len(entriesBeforeBob), err)
	}
	recBobOverlay := httptest.NewRecorder()
	mux.ServeHTTP(recBobOverlay, newProxyReq(t, http.MethodPost, "/api/elaborate", "bob@example.edu", map[string]any{
		"workspaceId": wsPub.ID,
		"filename":    "InjectedFake.lean",
		"source":      "theorem injected : True := trivial\n",
	}))
	if recBobOverlay.Code != http.StatusOK {
		t.Fatalf("Bob ephemeral elaborate: %d %s", recBobOverlay.Code, recBobOverlay.Body.String())
	}
	entriesAfterBob, _ := os.ReadDir(cacheDir)
	if len(entriesAfterBob) != 2 {
		t.Fatalf("non-owner elaborate bloated .forest-cache: got %d files, want 2", len(entriesAfterBob))
	}

	// Transient worker failure (`EngineMode: "no-kernel"`) when Alice opens `wsPub` MUST NOT overwrite valid `.forest-cache`.
	forceNoKern.Store(true)
	recOutageOpen := httptest.NewRecorder()
	mux.ServeHTTP(recOutageOpen, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsPub.ID, "alice@example.edu", nil))
	if recOutageOpen.Code != http.StatusOK {
		t.Fatalf("Alice open during worker outage: %d", recOutageOpen.Code)
	}
	forceNoKern.Store(false)

	// Reboot a fresh server stack (empty in-memory LRU cache) and reset kernel adapter counter to 0.
	_, muxReboot := buildAuthTestStack(t, wsRoot, closedAuth, StoreConfig{SharedMode: true}, newCountingKernelFuncAdapter(&elabCallsReboot, nil))

	// 1. Unauthenticated external visitor:
	//    - `GET /api/workspaces`, `POST /api/elaborate`, `POST /api/mutate`, `GET .../git/status` -> `401`
	//    - `GET /api/workspaces/{wsPriv}` and `GET /api/workspaces/{wsMembers}` -> `401` (zero existence oracle)
	//    - `GET /api/workspaces/{wsPub}` and `?file=Lemma.lean` and `export-zip` -> `200` with ZERO worker `Elaborate` calls!
	for _, deniedReq := range []struct {
		method string
		path   string
		body   any
	}{
		{http.MethodGet, "/api/workspaces", nil},
		{http.MethodGet, "/api/workspaces?scope=portal", nil},
		{http.MethodPost, "/api/elaborate", map[string]string{"filename": "Main.lean", "source": "theorem x : True := trivial"}},
		{http.MethodPost, "/api/mutate", map[string]string{"filename": "Main.lean", "source": "theorem x : True := trivial"}},
		{http.MethodGet, "/api/workspaces/" + wsPriv.ID, nil},
		{http.MethodGet, "/api/workspaces/" + wsMembers.ID, nil},
		{http.MethodGet, "/api/workspaces/" + wsMembers.ID + "/export-zip", nil},
		{http.MethodGet, "/api/workspaces/" + wsPub.ID + "/git/status", nil},
	} {
		rec := httptest.NewRecorder()
		muxReboot.ServeHTTP(rec, newProxyReq(t, deniedReq.method, deniedReq.path, "", deniedReq.body))
		if rec.Code != http.StatusUnauthorized {
			t.Fatalf("unauthenticated %s %s: got %d (%s), want 401", deniedReq.method, deniedReq.path, rec.Code, rec.Body.String())
		}
	}

	for _, filePath := range []string{"Main.lean", "Lemma.lean"} {
		recStatic := httptest.NewRecorder()
		muxReboot.ServeHTTP(recStatic, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsPub.ID+"?file="+filePath, "", nil))
		if recStatic.Code != http.StatusOK {
			t.Fatalf("unauthenticated static GET %s: %d %s", filePath, recStatic.Code, recStatic.Body.String())
		}
		var staticSnap WorkspaceSnapshot
		if err := json.Unmarshal(recStatic.Body.Bytes(), &staticSnap); err != nil {
			t.Fatalf("decode static snapshot: %v", err)
		}
		if staticSnap.Forest == nil || len(staticSnap.Forest.Trees) != 1 || staticSnap.Forest.Filename != filePath {
			t.Fatalf("expected pre-baked ProofForest for %s without worker execution, got %+v", filePath, staticSnap.Forest)
		}
	}

	recZip := httptest.NewRecorder()
	muxReboot.ServeHTTP(recZip, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsPub.ID+"/export-zip", "", nil))
	if recZip.Code != http.StatusOK {
		t.Fatalf("unauthenticated export-zip on public workspace: %d", recZip.Code)
	}
	zr, zErr := zip.NewReader(bytes.NewReader(recZip.Body.Bytes()), int64(recZip.Body.Len()))
	if zErr != nil || len(zr.File) < 2 {
		t.Fatalf("expected valid zip archive with >=2 files, err=%v files=%d", zErr, len(zr.File))
	}

	if gotCalls := elabCallsReboot.Load(); gotCalls != 0 {
		t.Fatalf("expected ZERO prover Elaborate calls from unauthenticated external requests, got %d", gotCalls)
	}

	// 2. Alice edits helper `Lemma.lean` on `public` workspace -> `Main.lean` cache is automatically re-warmed
	//    so unauthenticated readers still receive a fresh verified forest for `Main.lean` without invoking workers!
	recEditLemma := httptest.NewRecorder()
	muxReboot.ServeHTTP(recEditLemma, newProxyReq(t, http.MethodPut, "/api/workspaces/"+wsPub.ID+"/files", "alice@example.edu", map[string]any{
		"files":      []map[string]any{{"path": "Lemma.lean", "source": "-- updated helper\ntheorem lemma_thm : True := trivial\n"}},
		"activeFile": "Lemma.lean",
		"elaborate":  true,
		"setActive":  true,
	}))
	if recEditLemma.Code != http.StatusOK {
		t.Fatalf("Alice update Lemma.lean: %d %s", recEditLemma.Code, recEditLemma.Body.String())
	}
	beforeGuestAfterEdit := elabCallsReboot.Load()
	recStaticMainAfterHelperEdit := httptest.NewRecorder()
	muxReboot.ServeHTTP(recStaticMainAfterHelperEdit, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsPub.ID+"?file=Main.lean", "", nil))
	var mainAfterHelperSnap WorkspaceSnapshot
	_ = json.Unmarshal(recStaticMainAfterHelperEdit.Body.Bytes(), &mainAfterHelperSnap)
	if mainAfterHelperSnap.Forest == nil || len(mainAfterHelperSnap.Forest.Trees) != 1 {
		t.Fatalf("expected Main.lean cache to remain warm after sibling Lemma.lean edit, got %+v (skipped=%q)", mainAfterHelperSnap.Forest, mainAfterHelperSnap.ElaborationSkipped)
	}
	if elabCallsReboot.Load() != beforeGuestAfterEdit {
		t.Fatalf("expected 0 guest worker calls after sibling edit")
	}

	// 3. Deterministic Pinned order & Portal search for signed-in Bob:
	recSearch := httptest.NewRecorder()
	muxReboot.ServeHTTP(recSearch, newProxyReq(t, http.MethodGet, "/api/workspaces?scope=portal&q=algebra", "bob@example.edu", nil))
	var searchRes WorkspaceQueryResult
	_ = json.Unmarshal(recSearch.Body.Bytes(), &searchRes)
	if len(searchRes.Workspaces) != 1 || searchRes.Workspaces[0].ID != wsMembers.ID {
		t.Fatalf("expected portal search 'algebra' to match wsMembers only, got %+v", searchRes.Workspaces)
	}

	for _, pinID := range []string{wsMembers.ID, wsPub.ID} {
		recPin := httptest.NewRecorder()
		muxReboot.ServeHTTP(recPin, newProxyReq(t, http.MethodPut, "/api/user/workspace-prefs", "bob@example.edu", map[string]any{
			"pinId": pinID,
		}))
		if recPin.Code != http.StatusOK {
			t.Fatalf("Bob pin %s: %d %s", pinID, recPin.Code, recPin.Body.String())
		}
	}

	// Alice updates `wsPub` and publishes a brand-new `wsExtra` -> Bob's Quick Switcher `Pinned` order `[wsMembers, wsPub]`
	// and `Recent` list MUST NOT shift or acquire `wsExtra`!
	wsExtra := func() WorkspaceSnapshot {
		recC := httptest.NewRecorder()
		muxReboot.ServeHTTP(recC, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice@example.edu", map[string]string{"title": "Alice Extra Noise"}))
		var s WorkspaceSnapshot
		_ = json.Unmarshal(recC.Body.Bytes(), &s)
		muxReboot.ServeHTTP(httptest.NewRecorder(), newProxyReq(t, http.MethodPatch, "/api/workspaces/"+s.ID, "alice@example.edu", map[string]string{"visibility": VisibilityMembers}))
		return s
	}()
	muxReboot.ServeHTTP(httptest.NewRecorder(), newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsPub.ID, "alice@example.edu", map[string]string{"title": "Alice Conference Artifact v2"}))

	recBobQuick := httptest.NewRecorder()
	muxReboot.ServeHTTP(recBobQuick, newProxyReq(t, http.MethodGet, "/api/workspaces?scope=quick", "bob@example.edu", nil))
	var bobQuick WorkspaceQueryResult
	_ = json.Unmarshal(recBobQuick.Body.Bytes(), &bobQuick)
	if len(bobQuick.Pinned) != 2 || bobQuick.Pinned[0].ID != wsMembers.ID || bobQuick.Pinned[1].ID != wsPub.ID {
		t.Fatalf("expected Bob pinned order [%s, %s] to remain invariant across Alice edits, got %+v", wsMembers.ID, wsPub.ID, bobQuick.Pinned)
	}
	for _, rItem := range bobQuick.Recent {
		if rItem.ID == wsExtra.ID {
			t.Fatalf("expected Alice's newly published workspace %s NOT to inject into Bob's Recent", wsExtra.ID)
		}
	}

	// Bob explicitly reorders pins to `[wsPub, wsMembers]` and receives updated `quick` slice in a single round-trip.
	recReorder := httptest.NewRecorder()
	muxReboot.ServeHTTP(recReorder, newProxyReq(t, http.MethodPut, "/api/user/workspace-prefs", "bob@example.edu", map[string]any{
		"pinnedIds": []string{wsPub.ID, wsMembers.ID},
	}))
	if recReorder.Code != http.StatusOK {
		t.Fatalf("Bob reorder pins: %d %s", recReorder.Code, recReorder.Body.String())
	}
	var reorderResp struct {
		Quick *WorkspaceQueryResult `json:"quick"`
	}
	_ = json.Unmarshal(recReorder.Body.Bytes(), &reorderResp)
	if reorderResp.Quick == nil || len(reorderResp.Quick.Pinned) != 2 || reorderResp.Quick.Pinned[0].ID != wsPub.ID || reorderResp.Quick.Pinned[1].ID != wsMembers.ID {
		t.Fatalf("expected single-roundtrip PUT workspace-prefs quick payload [%s, %s], got %+v", wsPub.ID, wsMembers.ID, reorderResp.Quick)
	}

	// Alice demotes `wsMembers` back to `private` -> immediately disappears from Bob's `Pinned` and `Portal`.
	muxReboot.ServeHTTP(httptest.NewRecorder(), newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsMembers.ID, "alice@example.edu", map[string]string{
		"visibility": VisibilityPrivate,
	}))
	recBobAfterDemote := httptest.NewRecorder()
	muxReboot.ServeHTTP(recBobAfterDemote, newProxyReq(t, http.MethodGet, "/api/workspaces?scope=quick", "bob@example.edu", nil))
	_ = json.Unmarshal(recBobAfterDemote.Body.Bytes(), &bobQuick)
	if len(bobQuick.Pinned) != 1 || bobQuick.Pinned[0].ID != wsPub.ID {
		t.Fatalf("expected demoted private workspace to disappear from Bob's Pinned list, got %+v", bobQuick.Pinned)
	}

	// Deleting `wsPub` cleans up `.forest-cache/<wsPub.ID>` completely.
	recDelPub := httptest.NewRecorder()
	muxReboot.ServeHTTP(recDelPub, newProxyReq(t, http.MethodDelete, "/api/workspaces/"+wsPub.ID, "alice@example.edu", nil))
	if recDelPub.Code != http.StatusOK {
		t.Fatalf("Alice delete wsPub: %d %s", recDelPub.Code, recDelPub.Body.String())
	}
	if _, statErr := os.Stat(cacheDir); !os.IsNotExist(statErr) {
		t.Fatalf("expected .forest-cache/%s to be removed on workspace deletion, statErr=%v", wsPub.ID, statErr)
	}
}

func TestProxyDisplayHeaderSeparationAndOwnerLabelUpdates(t *testing.T) {
	// 1. Invalid header token in ProxyDisplayHeader fails closed on startup.
	if _, err := NewAuthenticator(AuthConfig{
		Mode:               AuthModeProxy,
		ProxyDisplayHeader: "Bad Header:Name",
	}); err == nil {
		t.Fatalf("expected invalid PROOF_FOREST_PROXY_DISPLAY_HEADER token to fail startup validation")
	}

	wsDir := t.TempDir()
	auth, err := NewAuthenticator(AuthConfig{
		Mode:                  AuthModeProxy,
		TrustedProxyCIDRs:     "127.0.0.1/32",
		ProxyUserHeader:       "X-Forwarded-User",
		ProxyDisplayHeader:    "X-Forwarded-Preferred-Username",
		AllowPublicPlayground: false,
	})
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}
	srv, mux := newTestServer(t, wsDir, WithAuthenticator(auth), WithStoreConfig(StoreConfig{SharedMode: true}))
	srv.AddAllowedHosts("127.0.0.1:8420,proof.example.edu")

	const aliceUUID = "f47ac10b-58cc-4372-a567-0e02b2c3d479"
	const bobUUID = "9b1deb4d-3b7d-4bad-9bdd-2b0d7b3dcb6d"

	withDisplay := func(req *http.Request, display string) *http.Request {
		if display != "" {
			req.Header.Set("X-Forwarded-Preferred-Username", display)
		}
		return req
	}

	// 2. `/api/status` preserves immutable `userId` while exposing sanitized `displayLabel`.
	recStatus := httptest.NewRecorder()
	mux.ServeHTTP(recStatus, withDisplay(newProxyReq(t, http.MethodGet, "/api/status", aliceUUID, nil), "@alice.lab@example.edu"))
	if recStatus.Code != http.StatusOK {
		t.Fatalf("GET /api/status: %d %s", recStatus.Code, recStatus.Body.String())
	}
	var st StatusResponse
	if err := json.Unmarshal(recStatus.Body.Bytes(), &st); err != nil {
		t.Fatalf("unmarshal status: %v", err)
	}
	if st.UserID != aliceUUID || st.DisplayLabel != "alice.lab" {
		t.Fatalf("expected immutable userId=%q and domain-stripped displayLabel=\"alice.lab\", got %+v", aliceUUID, st)
	}

	// 3. Alice creates and publishes a workspace under her immutable UUID + display handle.
	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, withDisplay(newProxyReq(t, http.MethodPost, "/api/workspaces", aliceUUID, map[string]string{
		"title": "OIDC Shared Lecture",
	}), "alice.lab"))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("Alice create workspace: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var created WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &created)

	recPub := httptest.NewRecorder()
	mux.ServeHTTP(recPub, withDisplay(newProxyReq(t, http.MethodPatch, "/api/workspaces/"+created.ID, aliceUUID, map[string]string{
		"visibility": VisibilityPublic,
	}), "alice.lab"))
	if recPub.Code != http.StatusOK {
		t.Fatalf("Alice publish workspace: %d %s", recPub.Code, recPub.Body.String())
	}

	// Owner's own JSON response also omits internal persistence field `ownerDisplay`.
	var pubFields map[string]any
	_ = json.Unmarshal(recPub.Body.Bytes(), &pubFields)
	if _, leaked := pubFields["ownerDisplay"]; leaked {
		t.Fatalf("expected internal ownerDisplay field to be omitted from external HTTP JSON, got %v", pubFields["ownerDisplay"])
	}

	// Stored internal OwnerID remains the immutable UUID while OwnerDisplay holds the sanitized handle.
	storedMeta, ok, mErr := srv.store.GetWorkspaceMeta(context.Background(), created.ID)
	if mErr != nil || !ok || storedMeta.OwnerID != aliceUUID || storedMeta.OwnerDisplay != "alice.lab" {
		t.Fatalf("expected stored OwnerID=%q and OwnerDisplay=\"alice.lab\", got %+v (err=%v)", aliceUUID, storedMeta, mErr)
	}

	// 4. Signed-in peer Bob sees `ownerLabel: "alice.lab"` (never raw UUID) and can filter by `@alice.lab`.
	recBobPortal := httptest.NewRecorder()
	mux.ServeHTTP(recBobPortal, withDisplay(newProxyReq(t, http.MethodGet, "/api/workspaces?scope=portal&q=@alice.lab", bobUUID, nil), "bob"))
	if recBobPortal.Code != http.StatusOK {
		t.Fatalf("Bob portal query: %d %s", recBobPortal.Code, recBobPortal.Body.String())
	}
	var portalRes WorkspaceQueryResult
	_ = json.Unmarshal(recBobPortal.Body.Bytes(), &portalRes)
	if len(portalRes.Workspaces) != 1 || portalRes.Workspaces[0].OwnerLabel != "alice.lab" || portalRes.Workspaces[0].OwnerID != "" || portalRes.Workspaces[0].OwnerDisplay != "" {
		t.Fatalf("expected Bob to see redacted ownerId/ownerDisplay and ownerLabel=\"alice.lab\", got %+v", portalRes.Workspaces)
	}

	// 5. Unauthenticated static reader receives NO ownerId, ownerDisplay, or ownerLabel (PII protection preserved).
	recAnon := httptest.NewRecorder()
	anonReq := newProxyReq(t, http.MethodGet, "/api/workspaces/"+created.ID, "", nil)
	mux.ServeHTTP(recAnon, anonReq)
	if recAnon.Code != http.StatusOK {
		t.Fatalf("anonymous public read: %d %s", recAnon.Code, recAnon.Body.String())
	}
	var anonFields map[string]any
	_ = json.Unmarshal(recAnon.Body.Bytes(), &anonFields)
	for _, redactedKey := range []string{"ownerId", "ownerDisplay", "ownerLabel"} {
		if v, exists := anonFields[redactedKey]; exists && v != "" {
			t.Fatalf("expected %s to be redacted for anonymous reader, got %v", redactedKey, v)
		}
	}

	// 6. Handle rename in IdP (`alice.lab` -> `prof-alice`) with same UUID retains ownership and updates `ownerLabel`.
	recRenameHandle := httptest.NewRecorder()
	mux.ServeHTTP(recRenameHandle, withDisplay(newProxyReq(t, http.MethodPatch, "/api/workspaces/"+created.ID, aliceUUID, map[string]string{
		"title": "OIDC Shared Lecture Updated",
	}), "prof-alice"))
	if recRenameHandle.Code != http.StatusOK {
		t.Fatalf("Alice update after handle rename: %d %s", recRenameHandle.Code, recRenameHandle.Body.String())
	}
	recBobGet := httptest.NewRecorder()
	mux.ServeHTTP(recBobGet, withDisplay(newProxyReq(t, http.MethodGet, "/api/workspaces/"+created.ID+"?elaborate=false", bobUUID, nil), "bob"))
	var bobSnap WorkspaceSnapshot
	_ = json.Unmarshal(recBobGet.Body.Bytes(), &bobSnap)
	if bobSnap.OwnerLabel != "prof-alice" {
		t.Fatalf("expected updated ownerLabel=\"prof-alice\", got %q", bobSnap.OwnerLabel)
	}

	// 7. Reserved or malformed display header values do not break authentication and fall back safely to OwnerID prefix.
	recReserved := httptest.NewRecorder()
	mux.ServeHTTP(recReserved, withDisplay(newProxyReq(t, http.MethodPost, "/api/workspaces", bobUUID, map[string]string{
		"title": "Bob Fallback Check",
	}), "system"))
	if recReserved.Code != http.StatusCreated {
		t.Fatalf("expected reserved display header not to reject auth, got %d %s", recReserved.Code, recReserved.Body.String())
	}
	var bobCreated WorkspaceSnapshot
	_ = json.Unmarshal(recReserved.Body.Bytes(), &bobCreated)

	recBobPub := httptest.NewRecorder()
	mux.ServeHTTP(recBobPub, withDisplay(newProxyReq(t, http.MethodPatch, "/api/workspaces/"+bobCreated.ID, bobUUID, map[string]string{
		"visibility": VisibilityPublic,
	}), "system"))
	if recBobPub.Code != http.StatusOK {
		t.Fatalf("Bob publish workspace: %d %s", recBobPub.Code, recBobPub.Body.String())
	}

	// 8. Reloading WorkspaceStore from disk preserves Alice's `OwnerDisplay` ("prof-alice") and Bob's UUID fallback.
	srvReloaded, muxReloaded := newTestServer(t, wsDir, WithAuthenticator(auth), WithStoreConfig(StoreConfig{SharedMode: true}))
	srvReloaded.AddAllowedHosts("127.0.0.1:8420,proof.example.edu")
	recAliceCheck := httptest.NewRecorder()
	muxReloaded.ServeHTTP(recAliceCheck, withDisplay(newProxyReq(t, http.MethodGet, "/api/workspaces?scope=portal", aliceUUID, nil), "prof-alice"))
	if recAliceCheck.Code != http.StatusOK {
		t.Fatalf("reloaded portal check: %d %s", recAliceCheck.Code, recAliceCheck.Body.String())
	}
	var reloadedPortal WorkspaceQueryResult
	_ = json.Unmarshal(recAliceCheck.Body.Bytes(), &reloadedPortal)
	labelsByID := map[string]string{}
	for _, item := range reloadedPortal.Workspaces {
		labelsByID[item.ID] = item.OwnerLabel
	}
	if labelsByID[bobCreated.ID] != derivePublicOwnerLabel(bobUUID) {
		t.Fatalf("expected reserved display header to fall back to %q, got %q", derivePublicOwnerLabel(bobUUID), labelsByID[bobCreated.ID])
	}

	recBobCheck := httptest.NewRecorder()
	muxReloaded.ServeHTTP(recBobCheck, withDisplay(newProxyReq(t, http.MethodGet, "/api/workspaces/"+created.ID+"?elaborate=false", bobUUID, nil), "bob"))
	var reloadedAliceSnap WorkspaceSnapshot
	_ = json.Unmarshal(recBobCheck.Body.Bytes(), &reloadedAliceSnap)
	if reloadedAliceSnap.OwnerLabel != "prof-alice" {
		t.Fatalf("expected persisted ownerLabel=\"prof-alice\" after store reload, got %q", reloadedAliceSnap.OwnerLabel)
	}
}

func TestUIExtensionURLAndStatusExtensibilityContracts(t *testing.T) {
	// 1. ValidateUIExtensionURL strictly permits only same-origin relative paths (`^/(?!/)`).
	for _, valid := range []string{"", "   ", "/ext/portal.js", "/ext/v1/integration.js?rev=2026"} {
		got, err := ValidateUIExtensionURL(valid)
		if err != nil {
			t.Fatalf("expected ValidateUIExtensionURL(%q) to succeed, got err=%v", valid, err)
		}
		if got != strings.TrimSpace(valid) {
			t.Fatalf("expected normalized %q, got %q", strings.TrimSpace(valid), got)
		}
	}

	for _, invalid := range []string{
		"//evil.example/ext.js",
		"https://evil.example/ext.js",
		"http://127.0.0.1:8080/ext.js",
		"javascript:alert(1)",
		"data:text/javascript,export%20function%20register(){}",
		"ext/relative-without-slash.js",
		"/\\evil.example/ext.js",
		"/ext/%5cevil.js",
		"/ext/../secret.js",
		"/ext/%2e%2e/secret.js",
		"/ext/has space.js",
		"/ext/ctrl\nchar.js",
	} {
		if got, err := ValidateUIExtensionURL(invalid); err == nil {
			t.Fatalf("expected ValidateUIExtensionURL(%q) to fail, but got %q", invalid, got)
		}
	}

	// 2. Server initialization rejects invalid `WithUIExtensionURL` values fail-closed.
	memFS, _ := fixtureAssetsFS(t)
	if _, err := NewWithWorkspaces(memFS, t.TempDir(), WithUIExtensionURL("//evil.example/x.js")); err == nil {
		t.Fatalf("expected NewWithWorkspaces to reject protocol-relative UIExtensionURL")
	}

	// 3. Unconfigured server omits all optional extension/policy fields from `/api/status`.
	_, defaultMux := newTestServer(t, t.TempDir())
	recDefault := httptest.NewRecorder()
	defaultMux.ServeHTTP(recDefault, httptest.NewRequest(http.MethodGet, "http://127.0.0.1:8420/api/status", nil))
	if recDefault.Code != http.StatusOK {
		t.Fatalf("default /api/status HTTP %d", recDefault.Code)
	}
	var rawDefault map[string]any
	if err := json.Unmarshal(recDefault.Body.Bytes(), &rawDefault); err != nil {
		t.Fatalf("unmarshal default status: %v", err)
	}
	for _, omittedKey := range []string{"uiExtensionUrl", "policy", "sessionBadge", "sessionNote"} {
		if _, exists := rawDefault[omittedKey]; exists {
			t.Fatalf("expected default /api/status to omit %q, got %v", omittedKey, rawDefault[omittedKey])
		}
	}

	// 4. Configured `WithUIExtensionURL` surfaces cleanly in `/api/status`.
	_, extMux := newTestServer(t, t.TempDir(), WithUIExtensionURL("/ext/portal-integration.js"))
	recExt := httptest.NewRecorder()
	extMux.ServeHTTP(recExt, httptest.NewRequest(http.MethodGet, "http://127.0.0.1:8420/api/status", nil))
	var extSt StatusResponse
	if err := json.Unmarshal(recExt.Body.Bytes(), &extSt); err != nil {
		t.Fatalf("unmarshal ext status: %v", err)
	}
	if extSt.UIExtensionURL != "/ext/portal-integration.js" {
		t.Fatalf("expected uiExtensionUrl=/ext/portal-integration.js, got %q", extSt.UIExtensionURL)
	}

	// 5. `UIPolicy` pointer fields serialize explicit `false` booleans accurately without `omitempty` loss,
	//    and `EnvironmentInfo` restriction fields round-trip cleanly.
	bTrue, bFalse := true, false
	sample := StatusResponse{
		AuthMode:       AuthModeProxy,
		Authenticated:  true,
		UserID:         "alice@example.edu",
		SessionBadge:   "FACULTY",
		SessionNote:    "Managed by Example University CS Dept.",
		UIExtensionURL: "/ext/portal.js",
		Policy: &UIPolicy{
			AllowPrivateVisibility:    &bTrue,
			AllowMembersVisibility:    &bTrue,
			AllowPublicVisibility:     &bFalse,
			AllowManualGitCredentials: &bFalse,
		},
		Environments: []prover.EnvironmentInfo{
			{
				ID:                 "lean4-mathlib",
				Language:           "lean4",
				DisplayName:        "Lean 4.37.1",
				EngineMode:         "lean4-kernel",
				Extensions:         []string{".lean"},
				ExecutionPolicy:    prover.PolicyUnrestricted,
				Available:          true,
				Restricted:         true,
				RestrictionBadge:   "RESTRICTED",
				RestrictionMessage: "Requires research group entitlement.",
			},
		},
	}
	encoded, err := json.Marshal(sample)
	if err != nil {
		t.Fatalf("marshal sample StatusResponse: %v", err)
	}
	var rawMap map[string]any
	if err := json.Unmarshal(encoded, &rawMap); err != nil {
		t.Fatalf("unmarshal rawMap: %v", err)
	}
	polMap, ok := rawMap["policy"].(map[string]any)
	if !ok {
		t.Fatalf("expected policy object in JSON, got %T", rawMap["policy"])
	}
	if polMap["allowPublicVisibility"] != false || polMap["allowManualGitCredentials"] != false {
		t.Fatalf("expected explicit false values preserved in policy JSON, got %+v", polMap)
	}

	// 6. `APIErrorResponse` omits optional fields on standard `writeError` and serializes actionable fields cleanly.
	recStdErr := httptest.NewRecorder()
	writeError(recStdErr, http.StatusForbidden, "forbidden")
	var rawStdErr map[string]any
	if err := json.Unmarshal(recStdErr.Body.Bytes(), &rawStdErr); err != nil {
		t.Fatalf("unmarshal standard error: %v", err)
	}
	if len(rawStdErr) != 1 || rawStdErr["error"] != "forbidden" {
		t.Fatalf("expected standard writeError to emit only {\"error\":...}, got %+v", rawStdErr)
	}

	recActErr := httptest.NewRecorder()
	writeJSON(recActErr, http.StatusForbidden, APIErrorResponse{
		Error:       "Repository access denied.",
		Code:        "git_remote_access_denied",
		ActionLabel: "Configure Repository Access",
		ActionURL:   "/auth/git-access",
	})
	var parsedAct APIErrorResponse
	if err := json.Unmarshal(recActErr.Body.Bytes(), &parsedAct); err != nil {
		t.Fatalf("unmarshal actionable error: %v", err)
	}
	if parsedAct.Code != "git_remote_access_denied" || parsedAct.ActionURL != "/auth/git-access" || parsedAct.ActionLabel != "Configure Repository Access" {
		t.Fatalf("unexpected actionable error payload: %+v", parsedAct)
	}
}
