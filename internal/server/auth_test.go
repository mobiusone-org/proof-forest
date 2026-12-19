package server

import (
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

	"proof-forest/internal/prover"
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
		"GET /api/status":                            PolicyPublicStatus,
		"POST /api/elaborate":                        PolicyExecute,
		"POST /api/mutate":                           PolicyExecute,
		"POST /api/export":                           PolicyExecute,
		"GET /api/workspaces":                        PolicyExecute,
		"POST /api/workspaces":                       PolicyPersist,
		"POST /api/workspaces/import":                PolicyPersist,
		"POST /api/workspaces/clone":                 PolicyPersist,
		"GET /api/workspaces/{ws}":                   PolicyWorkspaceRead,
		"POST /api/workspaces/{ws}/fork":             PolicyWorkspaceFork,
		"PATCH /api/workspaces/{ws}":                 PolicyWorkspaceOwner,
		"DELETE /api/workspaces/{ws}":                PolicyWorkspaceOwner,
		"PUT /api/workspaces/{ws}/files":             PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/rename":           PolicyWorkspaceOwner,
		"DELETE /api/workspaces/{ws}/file":           PolicyWorkspaceOwner,
		"GET /api/workspaces/{ws}/export-zip":        PolicyWorkspaceRead,
		"GET /api/workspaces/{ws}/git/status":        PolicyWorkspaceRead,
		"POST /api/workspaces/{ws}/git/init":         PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/config":       PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/deploy-key":   PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/branch":       PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/commit":       PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/sync":         PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/git/discard":      PolicyWorkspaceOwner,
		"GET /api/git/credentials":                   PolicyPersist,
		"PUT /api/git/credentials":                   PolicyPersist,
		"DELETE /api/git/credentials":                PolicyPersist,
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
	wsUnlisted := createForAlice("Alice Shared Exercise")

	recVis := httptest.NewRecorder()
	mux.ServeHTTP(recVis, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsUnlisted.ID, "alice@example.edu", map[string]string{
		"visibility": "unlisted",
	}))
	if recVis.Code != http.StatusOK {
		t.Fatalf("Alice toggle unlisted failed: %d %s", recVis.Code, recVis.Body.String())
	}

	// 1. `GET /api/workspaces` visibility isolation:
	//    - Alice sees her 2 workspaces + 5 system samples.
	//    - Bob and Guest see ONLY the 5 system samples (neither `wsPriv` nor `wsUnlisted` leaks into others' lists).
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
			if w.ID == wsPriv.ID || w.ID == wsUnlisted.ID {
				t.Fatalf("caller %q leaked Alice workspace %q in list", caller, w.ID)
			}
			if w.CanWrite || w.OwnerID != OwnerSystem {
				t.Fatalf("expected read-only system sample for %q, got %+v", caller, w)
			}
		}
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

	// 3. System sample (`01-logic`) and Alice's `unlisted` workspace (`wsUnlisted`) for Bob & Guest:
	//    - Readable (`200`), `canWrite == false`, raw `ownerId` redacted on `wsUnlisted`.
	//    - Stateless `mutate` succeeds (`200`, `persisted == false`) without touching Alice's disk file.
	//    - Write endpoints return `403 Forbidden`.
	origUnlistedDisk, err := os.ReadFile(filepath.Join(wsRoot, wsUnlisted.ID, "Main.lean"))
	if err != nil {
		t.Fatalf("read Alice unlisted Main.lean: %v", err)
	}
	for _, readableID := range []string{"01-logic", wsUnlisted.ID} {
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
			if readableID == wsUnlisted.ID && snap.OwnerID != "" {
				t.Fatalf("expected Alice ownerId PII to be redacted for %q on unlisted workspace, got %q", caller, snap.OwnerID)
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
			// Bob attempting `POST /api/workspaces/import` targeting `01-logic` or Alice's `wsUnlisted` returns `403`.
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
	afterUnlistedDisk, err := os.ReadFile(filepath.Join(wsRoot, wsUnlisted.ID, "Main.lean"))
	if err != nil {
		t.Fatalf("re-read Alice unlisted Main.lean: %v", err)
	}
	if !bytes.Equal(origUnlistedDisk, afterUnlistedDisk) {
		t.Fatalf("Alice unlisted Main.lean was mutated on disk by non-owner")
	}

	// 3b. Owner file mutations (`PUT .../files`, `POST .../rename`, `DELETE .../file`) on `wsUnlisted`
	//     preserve `Visibility == "unlisted"` and `OwnerID == "alice@example.edu"`.
	recAliceBatch := httptest.NewRecorder()
	mux.ServeHTTP(recAliceBatch, newProxyReq(t, http.MethodPut, "/api/workspaces/"+wsUnlisted.ID+"/files", "alice@example.edu", map[string]any{
		"files": []map[string]any{
			{"path": "Main.lean", "source": "theorem main_ok : True := trivial\n"},
			{"path": "Extra.lean", "source": "theorem extra_ok : True := trivial\n"},
		},
	}))
	if recAliceBatch.Code != http.StatusOK {
		t.Fatalf("Alice batch save failed: %d %s", recAliceBatch.Code, recAliceBatch.Body.String())
	}
	recAliceRen := httptest.NewRecorder()
	mux.ServeHTTP(recAliceRen, newProxyReq(t, http.MethodPost, "/api/workspaces/"+wsUnlisted.ID+"/rename", "alice@example.edu", map[string]string{
		"oldPath": "Extra.lean",
		"newPath": "RenamedExtra.lean",
	}))
	if recAliceRen.Code != http.StatusOK {
		t.Fatalf("Alice rename failed: %d %s", recAliceRen.Code, recAliceRen.Body.String())
	}
	recAliceDel := httptest.NewRecorder()
	mux.ServeHTTP(recAliceDel, newProxyReq(t, http.MethodDelete, "/api/workspaces/"+wsUnlisted.ID+"/file?path=RenamedExtra.lean", "alice@example.edu", nil))
	if recAliceDel.Code != http.StatusOK {
		t.Fatalf("Alice delete file failed: %d %s", recAliceDel.Code, recAliceDel.Body.String())
	}
	var afterLifeSnap WorkspaceSnapshot
	if err := json.Unmarshal(recAliceDel.Body.Bytes(), &afterLifeSnap); err != nil {
		t.Fatalf("decode Alice snapshot after lifecycle: %v", err)
	}
	if afterLifeSnap.Visibility != VisibilityUnlisted || afterLifeSnap.OwnerID != "alice@example.edu" || !afterLifeSnap.CanWrite {
		t.Fatalf("expected unlisted visibility & Alice ownership preserved across save/rename/delete, got %+v", afterLifeSnap.WorkspaceMeta)
	}
	recBobStillReads := httptest.NewRecorder()
	mux.ServeHTTP(recBobStillReads, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsUnlisted.ID, "bob@example.edu", nil))
	if recBobStillReads.Code != http.StatusOK {
		t.Fatalf("expected wsUnlisted to remain link-readable for Bob after owner file ops, got %d", recBobStillReads.Code)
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
	wsUnlisted := createFor("alice@example.edu", "Alice Unlisted Draft")
	wsPub := createFor("alice@example.edu", "Course Exercise 01")

	recSetUnlisted := httptest.NewRecorder()
	mux.ServeHTTP(recSetUnlisted, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsUnlisted.ID, "alice@example.edu", map[string]string{
		"visibility": "unlisted",
	}))
	if recSetUnlisted.Code != http.StatusOK {
		t.Fatalf("set unlisted: %d %s", recSetUnlisted.Code, recSetUnlisted.Body.String())
	}

	recSetPub := httptest.NewRecorder()
	mux.ServeHTTP(recSetPub, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+wsPub.ID, "alice@example.edu", map[string]string{
		"visibility": "public",
	}))
	if recSetPub.Code != http.StatusOK {
		t.Fatalf("set public: %d %s", recSetPub.Code, recSetPub.Body.String())
	}

	// 4. Bob lists workspaces: sees `wsPub` (read-only, raw email redacted, `ownerLabel == "alice"`),
	//    does NOT see `wsPriv` or `wsUnlisted` in list, cannot mutate `wsPub`, and forks `wsPub` into a `private` copy.
	recBobList := httptest.NewRecorder()
	mux.ServeHTTP(recBobList, newProxyReq(t, http.MethodGet, "/api/workspaces", "bob@example.edu", nil))
	if recBobList.Code != http.StatusOK {
		t.Fatalf("Bob list workspaces: %d %s", recBobList.Code, recBobList.Body.String())
	}
	var bobList struct {
		Workspaces []WorkspaceMeta `json:"workspaces"`
	}
	_ = json.Unmarshal(recBobList.Body.Bytes(), &bobList)

	var sawPub *WorkspaceMeta
	for i := range bobList.Workspaces {
		w := &bobList.Workspaces[i]
		if w.ID == wsPriv.ID || w.ID == wsUnlisted.ID {
			t.Fatalf("Bob workspace list leaked non-public workspace %q (%s)", w.ID, w.Visibility)
		}
		if w.ID == wsPub.ID {
			sawPub = w
		}
	}
	if sawPub == nil {
		t.Fatalf("expected Bob to discover Alice's public workspace %q in GET /api/workspaces", wsPub.ID)
	}
	if sawPub.CanWrite || sawPub.OwnerID != "" || sawPub.OwnerLabel != "alice" || sawPub.Visibility != VisibilityPublic {
		t.Fatalf("unexpected public workspace metadata for signed-in peer Bob: %+v", *sawPub)
	}

	// Guest lists workspaces: sees `wsPub` with BOTH `OwnerID` and `OwnerLabel` empty (zero user handle leak to anonymous visitors).
	recGuestList := httptest.NewRecorder()
	mux.ServeHTTP(recGuestList, newProxyReq(t, http.MethodGet, "/api/workspaces", "", nil))
	var guestList struct {
		Workspaces []WorkspaceMeta `json:"workspaces"`
	}
	_ = json.Unmarshal(recGuestList.Body.Bytes(), &guestList)
	foundGuestPub := false
	for _, w := range guestList.Workspaces {
		if w.ID == wsPub.ID {
			foundGuestPub = true
			if w.OwnerID != "" || w.OwnerLabel != "" || w.CanWrite {
				t.Fatalf("expected anonymous guest view of public workspace to redact ownerId and ownerLabel, got %+v", w)
			}
		}
	}
	if !foundGuestPub {
		t.Fatalf("expected anonymous guest in playground mode to discover public workspace")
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

	// Creating a new workspace and trying to promote it to `public` is rejected `403`, whereas `unlisted` succeeds.
	recNew := httptest.NewRecorder()
	muxExam.ServeHTTP(recNew, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice@example.edu", map[string]string{"title": "Exam Submission"}))
	var examWs WorkspaceSnapshot
	_ = json.Unmarshal(recNew.Body.Bytes(), &examWs)

	recPubDenied := httptest.NewRecorder()
	muxExam.ServeHTTP(recPubDenied, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+examWs.ID, "alice@example.edu", map[string]string{
		"visibility": VisibilityPublic,
	}))
	if recPubDenied.Code != http.StatusForbidden {
		t.Fatalf("expected 403 when promoting to public with AllowPublicListing=false, got %d: %s", recPubDenied.Code, recPubDenied.Body.String())
	}

	recUnlistedOK := httptest.NewRecorder()
	muxExam.ServeHTTP(recUnlistedOK, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+examWs.ID, "alice@example.edu", map[string]string{
		"visibility": VisibilityUnlisted,
	}))
	if recUnlistedOK.Code != http.StatusOK {
		t.Fatalf("expected unlisted link sharing to remain permitted, got %d: %s", recUnlistedOK.Code, recUnlistedOK.Body.String())
	}

	// Pre-existing `public` workspace on disk is omitted from Bob's and Guest's `GET /api/workspaces`,
	// while owner Alice can still demote it back to `private`.
	for _, actor := range []string{"bob@example.edu", ""} {
		recList := httptest.NewRecorder()
		muxExam.ServeHTTP(recList, newProxyReq(t, http.MethodGet, "/api/workspaces", actor, nil))
		var listResp struct {
			Workspaces []WorkspaceMeta `json:"workspaces"`
		}
		_ = json.Unmarshal(recList.Body.Bytes(), &listResp)
		for _, w := range listResp.Workspaces {
			if w.ID == preExistingPub.ID {
				t.Fatalf("expected pre-existing public workspace %q to be suppressed from listing for actor %q", preExistingPub.ID, actor)
			}
		}
	}

	recDemote := httptest.NewRecorder()
	muxExam.ServeHTTP(recDemote, newProxyReq(t, http.MethodPatch, "/api/workspaces/"+preExistingPub.ID, "alice@example.edu", map[string]string{
		"visibility": VisibilityPrivate,
	}))
	if recDemote.Code != http.StatusOK {
		t.Fatalf("expected owner to be able to demote pre-existing public workspace to private, got %d: %s", recDemote.Code, recDemote.Body.String())
	}

	// Part B: `MaxPublicListed` caps the number of `sharedPublic` workspaces returned in `GET /api/workspaces`.
	capRoot := t.TempDir()
	_, muxCapped := buildAuthTestStack(t, capRoot, authCfg, StoreConfig{
		SharedMode:      true,
		MaxPublicListed: 3,
	}, nil)

	for i := 1; i <= 5; i++ {
		createPublicFor(muxCapped, fmt.Sprintf("student%d@example.edu", i), fmt.Sprintf("Public Proof %d", i))
	}
	createPublicFor(muxCapped, "viewer@example.edu", "Viewer Own Public")

	recViewerList := httptest.NewRecorder()
	muxCapped.ServeHTTP(recViewerList, newProxyReq(t, http.MethodGet, "/api/workspaces", "viewer@example.edu", nil))
	var cappedList struct {
		Workspaces []WorkspaceMeta `json:"workspaces"`
	}
	_ = json.Unmarshal(recViewerList.Body.Bytes(), &cappedList)

	ownedCount := 0
	sharedPublicCount := 0
	sampleCount := 0
	for _, w := range cappedList.Workspaces {
		switch {
		case w.CanWrite:
			ownedCount++
		case w.OwnerID == OwnerSystem:
			sampleCount++
		default:
			sharedPublicCount++
		}
	}
	if ownedCount != 1 || sharedPublicCount != 3 || sampleCount < 5 {
		t.Fatalf("expected 1 owned, 3 capped sharedPublic, and >=5 samples, got owned=%d shared=%d samples=%d", ownedCount, sharedPublicCount, sampleCount)
	}
}
