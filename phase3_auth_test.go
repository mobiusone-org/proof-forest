package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io"
	"io/fs"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"proof-forest/internal/lean"
	"proof-forest/internal/server"
)

var randomWsIDRe = regexp.MustCompile(`^ws_[0-9a-f]{32}$`)

func buildAuthTestStack(t *testing.T, wsDir string, authCfg server.AuthConfig, storeCfg server.StoreConfig, disp lean.WorkerDispatcher) (*server.Server, *http.ServeMux) {
	t.Helper()
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("fs.Sub web: %v", err)
	}
	auth, err := server.NewAuthenticator(authCfg)
	if err != nil {
		t.Fatalf("NewAuthenticator(%+v): %v", authCfg, err)
	}
	if disp == nil {
		disp = funcDispatcher(func(_ context.Context, _ lean.DispatchContext, filename, cleanSource string, _ lean.WorkspaceResolution) (*lean.ProofForest, error) {
			f := syntheticForest(filename, cleanSource)
			f.Source = cleanSource
			return f, nil
		})
	}
	srv, err := server.NewWithWorkspaces(
		embeddedAssets,
		wsDir,
		server.WithAuthenticator(auth),
		server.WithStoreConfig(storeCfg),
		server.WithWorkerDispatcher(disp),
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces: %v", err)
	}
	srv.AddAllowedHosts("127.0.0.1:8420,proof.example.edu")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)
	return srv, mux
}

func newProxyReq(t *testing.T, method, pathStr, user string, body any) *http.Request {
	t.Helper()
	var rdr io.Reader
	var ct string
	if body != nil {
		switch v := body.(type) {
		case []byte:
			rdr = bytes.NewReader(v)
			ct = "application/zip"
		default:
			b, err := json.Marshal(body)
			if err != nil {
				t.Fatalf("json.Marshal: %v", err)
			}
			rdr = bytes.NewReader(b)
			ct = "application/json"
		}
	} else if method == http.MethodPost || method == http.MethodPut || method == http.MethodPatch {
		rdr = strings.NewReader("{}")
		ct = "application/json"
	}
	req := httptest.NewRequest(method, pathStr, rdr)
	req.Host = "proof.example.edu"
	req.RemoteAddr = "127.0.0.1:44100"
	req.Header.Set("X-Forwarded-Proto", "https")
	if ct != "" {
		req.Header.Set("Content-Type", ct)
	}
	if user != "" {
		req.Header.Set("X-Forwarded-User", user)
	}
	return req
}

func TestStartupConfigModeGuards(t *testing.T) {
	t.Cleanup(func() { lean.SetRemoteWorkerURL("") })

	// 1. `--lean-mode=full` combined with `public` or `proxy` must fail fast.
	for _, mode := range []string{server.AuthModePublic, server.AuthModeProxy} {
		if _, _, err := server.ValidateStartupConfig("full", "127.0.0.1:8420", "", server.AuthConfig{Mode: mode}); err == nil {
			t.Fatalf("expected full Lean mode with AUTH_MODE=%q to fail startup validation", mode)
		}
	}

	// 2. `AUTH_MODE=none` exposed to non-loopback `allowed-hosts` or non-loopback `effectiveBindAddr`
	//    must fail without explicit opt-in — even when `LEAN_WORKER_URL` is configured (Issue #11 Probe A).
	if _, _, err := server.ValidateStartupConfig("proof-only", "127.0.0.1:8420", "proof.example.edu", server.AuthConfig{Mode: server.AuthModeNone}); err == nil {
		t.Fatalf("expected AUTH_MODE=none with non-loopback allowed-hosts to fail without AllowInsecureNone")
	}
	if _, _, err := server.ValidateStartupConfig("proof-only", "0.0.0.0:8420", "", server.AuthConfig{Mode: server.AuthModeNone}); err == nil {
		t.Fatalf("expected AUTH_MODE=none on 0.0.0.0:8420 to fail without AllowInsecureNone")
	}
	if _, _, err := server.ValidateStartupConfig("proof-only", ":8420", "", server.AuthConfig{Mode: server.AuthModeNone}); err == nil {
		t.Fatalf("expected AUTH_MODE=none on wildcard :8420 to fail without AllowInsecureNone")
	}
	lean.SetRemoteWorkerURL("http://lean-worker:8421")
	if _, _, err := server.ValidateStartupConfig("proof-only", "0.0.0.0", "", server.AuthConfig{Mode: server.AuthModeNone}); err == nil {
		t.Fatalf("expected AUTH_MODE=none with PROOF_FOREST_BIND_ADDR=0.0.0.0 to fail even with remote worker configured")
	}
	if _, _, err := server.ValidateStartupConfig("full", "0.0.0.0", "", server.AuthConfig{Mode: server.AuthModeNone}); err == nil {
		t.Fatalf("expected --lean-mode=full with PROOF_FOREST_BIND_ADDR=0.0.0.0 to fail even with remote worker configured")
	}

	// 3. Default `docker compose up` (`PROOF_FOREST_BIND_ADDR=127.0.0.1` + remote worker URL) works out-of-the-box.
	if _, _, err := server.ValidateStartupConfig("proof-only", "127.0.0.1", "", server.AuthConfig{Mode: server.AuthModeNone}); err != nil {
		t.Fatalf("expected default local docker compose configuration (127.0.0.1) to pass, got: %v", err)
	}
	lean.SetRemoteWorkerURL("")

	if _, _, err := server.ValidateStartupConfig("proof-only", "0.0.0.0:8420", "proof.example.edu", server.AuthConfig{
		Mode:              server.AuthModeNone,
		AllowInsecureNone: true,
	}); err != nil {
		t.Fatalf("expected explicit AllowInsecureNone opt-in in proof-only mode to succeed, got: %v", err)
	}

	// 4. `public` and `proxy` succeed on non-loopback hosts; invalid CIDRs or unknown modes fail fast.
	if _, _, err := server.ValidateStartupConfig("proof-only", "0.0.0.0:8420", "proof.example.edu", server.AuthConfig{Mode: server.AuthModePublic}); err != nil {
		t.Fatalf("expected AUTH_MODE=public on non-loopback host to succeed, got: %v", err)
	}
	if _, _, err := server.ValidateStartupConfig("proof-only", "0.0.0.0:8420", "proof.example.edu", server.AuthConfig{
		Mode:              server.AuthModeProxy,
		TrustedProxyCIDRs: "not-a-cidr",
	}); err == nil {
		t.Fatalf("expected invalid TRUSTED_PROXY_CIDRS to fail startup validation")
	}
	if _, _, err := server.ValidateStartupConfig("proof-only", "127.0.0.1:8420", "", server.AuthConfig{Mode: "oidc"}); err == nil {
		t.Fatalf("expected unsupported AUTH_MODE to fail startup validation")
	}
}

func TestProxyAuthTrustBoundariesAndActorResolution(t *testing.T) {
	authCfg := server.AuthConfig{
		Mode:                  server.AuthModeProxy,
		TrustedProxyCIDRs:     "127.0.0.0/8,10.10.0.0/16",
		ProxyUserHeader:       "X-Forwarded-User",
		AllowPublicPlayground: true,
	}
	_, mux := buildAuthTestStack(t, t.TempDir(), authCfg, server.StoreConfig{SharedMode: true}, nil)
	auth, err := server.NewAuthenticator(authCfg)
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}

	// 1. Untrusted peer spoofing `X-Forwarded-User` must be rejected `403` even on `/api/status`.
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

	// 2. Non-loopback proxy request over plain HTTP (no TLS, no trusted `X-Forwarded-Proto: https`) must be rejected `403`.
	plainReq := httptest.NewRequest(http.MethodGet, "/api/status", nil)
	plainReq.Host = "proof.example.edu"
	plainReq.RemoteAddr = "10.10.1.5:40000"
	plainReq.Header.Set("X-Forwarded-User", "alice@example.edu")
	recPlain := httptest.NewRecorder()
	mux.ServeHTTP(recPlain, plainReq)
	if recPlain.Code != http.StatusForbidden {
		t.Fatalf("expected 403 for plain HTTP on non-loopback proxy host, got %d: %s", recPlain.Code, recPlain.Body.String())
	}

	// 3. Reserved principal IDs (`system`, `local`) and whitespace/control characters must be rejected `403`.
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
	var st server.StatusResponse
	if err := json.Unmarshal(recOK.Body.Bytes(), &st); err != nil {
		t.Fatalf("unmarshal status: %v", err)
	}
	if st.AuthMode != server.AuthModeProxy || !st.Authenticated || !st.CanPersist || st.UserID != "alice@example.edu" {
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
	node, err := parser.ParseFile(fset, filepath.Join("internal", "server", "api.go"), nil, 0)
	if err != nil {
		t.Fatalf("ParseFile internal/server/api.go: %v", err)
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
	disp := funcDispatcher(func(_ context.Context, _ lean.DispatchContext, filename, cleanSource string, _ lean.WorkspaceResolution) (*lean.ProofForest, error) {
		workerCalls.Add(1)
		f := syntheticForest(filename, cleanSource)
		f.Source = cleanSource
		return f, nil
	})

	// Part A: Closed `proxy` server (`AllowPublicPlayground: false`) — every route except `/api/status` requires login (`401`).
	closedSrv, closedMux := buildAuthTestStack(t, t.TempDir(), server.AuthConfig{
		Mode:                  server.AuthModeProxy,
		AllowPublicPlayground: false,
	}, server.StoreConfig{SharedMode: true}, disp)

	expectedPolicies := map[string]server.RouteAuthPolicy{
		"GET /api/status":                     server.PolicyPublicStatus,
		"POST /api/elaborate":                 server.PolicyExecute,
		"POST /api/mutate":                    server.PolicyExecute,
		"POST /api/export":                    server.PolicyExecute,
		"GET /api/workspaces":                 server.PolicyExecute,
		"POST /api/workspaces":                server.PolicyPersist,
		"POST /api/workspaces/import":         server.PolicyPersist,
		"GET /api/workspaces/{ws}":            server.PolicyWorkspaceRead,
		"POST /api/workspaces/{ws}/fork":      server.PolicyWorkspaceFork,
		"PATCH /api/workspaces/{ws}":          server.PolicyWorkspaceOwner,
		"DELETE /api/workspaces/{ws}":         server.PolicyWorkspaceOwner,
		"PUT /api/workspaces/{ws}/files":      server.PolicyWorkspaceOwner,
		"POST /api/workspaces/{ws}/rename":    server.PolicyWorkspaceOwner,
		"DELETE /api/workspaces/{ws}/file":    server.PolicyWorkspaceOwner,
		"GET /api/workspaces/{ws}/export-zip": server.PolicyWorkspaceRead,
	}

	registered := closedSrv.RegisteredAPIRoutes()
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
			t.Fatalf("found `/api/` route pattern %q in internal/server/api.go missing from authorization matrix test", srcPattern)
		}
	}

	for _, spec := range registered {
		parts := strings.SplitN(spec.Pattern, " ", 2)
		method, pat := parts[0], strings.ReplaceAll(parts[1], "{ws}", "01-logic")
		rec := httptest.NewRecorder()
		closedMux.ServeHTTP(rec, newProxyReq(t, method, pat, "", nil))
		if spec.Policy == server.PolicyPublicStatus {
			if rec.Code != http.StatusOK {
				t.Fatalf("closed proxy unauthenticated %s: got %d, want 200", spec.Pattern, rec.Code)
			}
		} else if rec.Code != http.StatusUnauthorized {
			t.Fatalf("closed proxy unauthenticated %s: got %d (%s), want 401", spec.Pattern, rec.Code, rec.Body.String())
		}
	}

	// Part B: Hybrid `proxy` server (`AllowPublicPlayground: true`) — multi-user isolation (`alice`, `bob`, and unauthenticated `guest`).
	wsRoot := t.TempDir()
	_, mux := buildAuthTestStack(t, wsRoot, server.AuthConfig{
		Mode:                  server.AuthModeProxy,
		AllowPublicPlayground: true,
	}, server.StoreConfig{SharedMode: true}, disp)

	// Alice creates two workspaces: `wsPriv` (`private` default) and `wsUnlisted` (`unlisted`).
	createForAlice := func(title string) server.WorkspaceSnapshot {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice@example.edu", map[string]string{
			"title": title,
		}))
		if rec.Code != http.StatusCreated {
			t.Fatalf("Alice create workspace %q failed: %d %s", title, rec.Code, rec.Body.String())
		}
		var snap server.WorkspaceSnapshot
		if err := json.Unmarshal(rec.Body.Bytes(), &snap); err != nil {
			t.Fatalf("decode created snapshot: %v", err)
		}
		if !randomWsIDRe.MatchString(snap.ID) {
			t.Fatalf("expected non-guessable ws_<32hex> ID in shared mode, got %q", snap.ID)
		}
		if !snap.CanWrite || snap.Visibility != server.VisibilityPrivate || snap.OwnerID != "alice@example.edu" {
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
			Workspaces []server.WorkspaceMeta `json:"workspaces"`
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
			if w.CanWrite || w.OwnerID != server.OwnerSystem {
				t.Fatalf("expected read-only system sample for %q, got %+v", caller, w)
			}
		}
	}

	// 2. Every single route touching Alice's `private` workspace must return `404` for Bob and Guest (zero existence oracle, zero worker dispatch).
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
	// Bob attempting to fork or import-overwrite Alice's `private` workspace must also receive `404` (Guest receives `401` before workspace lookup).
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
			var snap server.WorkspaceSnapshot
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
			mux.ServeHTTP(recMut, newProxyReq(t, http.MethodPost, "/api/mutate", caller, lean.MutateRequest{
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
			var mutRes lean.MutateResponse
			if err := json.Unmarshal(recMut.Body.Bytes(), &mutRes); err != nil {
				t.Fatalf("decode mutate response: %v", err)
			}
			if mutRes.Persisted {
				t.Fatalf("expected persisted=false for non-owner %q on %s", caller, readableID)
			}

			// Direct writes (`PATCH`, `PUT .../file`, `PUT .../files`, `POST .../rename`, `DELETE .../file`, `DELETE`) must return `403`.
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
			// Bob attempting `POST /api/workspaces/import` targeting `01-logic` or Alice's `wsUnlisted` (both `?targetWs=` ZIP and JSON `targetWorkspaceId`) must return `403`.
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
		t.Fatalf("Alice unlisted Main.lean was mutated on disk by non-owner!")
	}

	// 3b. Owner file mutations (`PUT .../files`, `POST .../rename`, `DELETE .../file`) on `wsUnlisted`
	//     must preserve `Visibility == "unlisted"` and `OwnerID == "alice@example.edu"`.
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
	var afterLifeSnap server.WorkspaceSnapshot
	if err := json.Unmarshal(recAliceDel.Body.Bytes(), &afterLifeSnap); err != nil {
		t.Fatalf("decode Alice snapshot after lifecycle: %v", err)
	}
	if afterLifeSnap.Visibility != server.VisibilityUnlisted || afterLifeSnap.OwnerID != "alice@example.edu" || !afterLifeSnap.CanWrite {
		t.Fatalf("expected unlisted visibility & Alice ownership preserved across save/rename/delete, got %+v", afterLifeSnap.WorkspaceMeta)
	}
	// Bob can still read `wsUnlisted` via link after Alice's edits!
	recBobStillReads := httptest.NewRecorder()
	mux.ServeHTTP(recBobStillReads, newProxyReq(t, http.MethodGet, "/api/workspaces/"+wsUnlisted.ID, "bob@example.edu", nil))
	if recBobStillReads.Code != http.StatusOK {
		t.Fatalf("expected wsUnlisted to remain link-readable for Bob after owner file ops, got %d", recBobStillReads.Code)
	}

	// 4. Bob forks `01-logic` WITH unsaved playground edits -> creates a `private`, `canWrite=true`, `ws_<32hex>` workspace owned by Bob.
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
	var bobFork server.WorkspaceSnapshot
	if err := json.Unmarshal(recFork.Body.Bytes(), &bobFork); err != nil {
		t.Fatalf("decode Bob fork: %v", err)
	}
	if !randomWsIDRe.MatchString(bobFork.ID) || !bobFork.CanWrite || bobFork.Visibility != server.VisibilityPrivate {
		t.Fatalf("unexpected Bob fork metadata: %+v", bobFork.WorkspaceMeta)
	}
	if len(bobFork.Files) != 1 || bobFork.Files[0].Source != editedSrc {
		t.Fatalf("expected Bob playground overrides preserved in fork, got: %+v", bobFork.Files)
	}
	// Alice cannot read Bob's private fork (`404`).
	recAliceProbe := httptest.NewRecorder()
	mux.ServeHTTP(recAliceProbe, newProxyReq(t, http.MethodGet, "/api/workspaces/"+bobFork.ID, "alice@example.edu", nil))
	if recAliceProbe.Code != http.StatusNotFound {
		t.Fatalf("Alice GET Bob private fork got %d, want 404", recAliceProbe.Code)
	}
}

func TestPublicModeStatelessPlaygroundZeroDiskWrites(t *testing.T) {
	nonExistentRoot := filepath.Join(t.TempDir(), "should-not-be-created")
	_, mux := buildAuthTestStack(t, nonExistentRoot, server.AuthConfig{
		Mode: server.AuthModePublic,
	}, server.StoreConfig{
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
	var snap server.WorkspaceSnapshot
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

func TestLegacyWorkspaceClaimSkipAndPerUserQuota(t *testing.T) {
	wsRoot := t.TempDir()
	legacyDir := filepath.Join(wsRoot, "legacy-seminar-notes")
	if err := os.MkdirAll(legacyDir, 0o755); err != nil {
		t.Fatalf("mkdir legacy: %v", err)
	}
	if err := os.WriteFile(filepath.Join(legacyDir, "Notes.lean"), []byte("theorem old_note : True := trivial\n"), 0o644); err != nil {
		t.Fatalf("write legacy lean: %v", err)
	}

	// 1. Without `LegacyOwner`, unowned legacy folder is safely skipped in shared mode (neither deleted nor exposed).
	_, muxSkipped := buildAuthTestStack(t, wsRoot, server.AuthConfig{Mode: server.AuthModeProxy}, server.StoreConfig{
		SharedMode: true,
	}, nil)
	recProbe := httptest.NewRecorder()
	muxSkipped.ServeHTTP(recProbe, newProxyReq(t, http.MethodGet, "/api/workspaces/legacy-seminar-notes", "alice", nil))
	if recProbe.Code != http.StatusNotFound {
		t.Fatalf("expected unowned legacy workspace to be hidden (404) without LegacyOwner, got %d", recProbe.Code)
	}

	// 2. With `LegacyOwner: "alice"` and `MaxWorkspacesPerOwner: 2`, `legacy-seminar-notes` is claimed in-place for `alice` (count = 1).
	_, muxClaimed := buildAuthTestStack(t, wsRoot, server.AuthConfig{Mode: server.AuthModeProxy}, server.StoreConfig{
		SharedMode:            true,
		LegacyOwner:           "alice",
		MaxWorkspacesPerOwner: 2,
	}, nil)
	recAliceLegacy := httptest.NewRecorder()
	muxClaimed.ServeHTTP(recAliceLegacy, newProxyReq(t, http.MethodGet, "/api/workspaces/legacy-seminar-notes", "alice", nil))
	if recAliceLegacy.Code != http.StatusOK {
		t.Fatalf("expected claimed legacy workspace to open for alice, got %d: %s", recAliceLegacy.Code, recAliceLegacy.Body.String())
	}
	recBobLegacy := httptest.NewRecorder()
	muxClaimed.ServeHTTP(recBobLegacy, newProxyReq(t, http.MethodGet, "/api/workspaces/legacy-seminar-notes", "bob", nil))
	if recBobLegacy.Code != http.StatusNotFound {
		t.Fatalf("expected claimed legacy workspace to stay private from bob (404), got %d", recBobLegacy.Code)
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

func TestPhase3QueueActorCooldownIsolation(t *testing.T) {
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("fs.Sub web: %v", err)
	}
	auth, err := server.NewAuthenticator(server.AuthConfig{
		Mode:                  server.AuthModeProxy,
		TrustedProxyCIDRs:     "127.0.0.0/8",
		AllowPublicPlayground: true,
	})
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}
	disp := funcDispatcher(func(_ context.Context, meta lean.DispatchContext, filename, cleanSource string, _ lean.WorkspaceResolution) (*lean.ProofForest, error) {
		if meta.ActorKey == "user:alice@example.edu" && strings.Contains(cleanSource, "boom") {
			return nil, lean.ErrWorkerTimeout
		}
		f := syntheticForest(filename, cleanSource)
		f.Source = cleanSource
		return f, nil
	})
	srv, err := server.NewWithWorkspaces(
		embeddedAssets,
		t.TempDir(),
		server.WithAuthenticator(auth),
		server.WithStoreConfig(server.StoreConfig{SharedMode: true}),
		server.WithWorkerDispatcher(disp),
		server.WithQueueConfig(server.QueueConfig{
			MaxConcurrency:   2,
			CooldownStrikes:  2,
			CooldownWindow:   time.Minute,
			CooldownDuration: 20 * time.Second,
		}),
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces: %v", err)
	}
	srv.AddAllowedHosts("proof.example.edu")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	// Alice triggers 2 timeout strikes -> 3rd request from Alice receives `429` (`Retry-After`),
	// while Bob (`user:bob@example.edu`) and Guest (`ip:203.0.113.55` via trusted XFF) succeed `200`.
	for i := 0; i < 2; i++ {
		rec := httptest.NewRecorder()
		mux.ServeHTTP(rec, newProxyReq(t, http.MethodPost, "/api/elaborate", "alice@example.edu", map[string]string{
			"filename": "Main.lean",
			"source":   "-- boom",
		}))
	}

	recAliceCooled := httptest.NewRecorder()
	mux.ServeHTTP(recAliceCooled, newProxyReq(t, http.MethodPost, "/api/elaborate", "alice@example.edu", map[string]string{
		"filename": "Main.lean",
		"source":   "theorem ok : True := trivial",
	}))
	if recAliceCooled.Code != http.StatusTooManyRequests || recAliceCooled.Header().Get("Retry-After") == "" {
		t.Fatalf("expected Alice to hit 429 cooldown with Retry-After, got %d (hdr=%q)", recAliceCooled.Code, recAliceCooled.Header().Get("Retry-After"))
	}

	recBobOK := httptest.NewRecorder()
	mux.ServeHTTP(recBobOK, newProxyReq(t, http.MethodPost, "/api/elaborate", "bob@example.edu", map[string]string{
		"filename": "Main.lean",
		"source":   "theorem ok : True := trivial",
	}))
	if recBobOK.Code != http.StatusOK {
		t.Fatalf("expected Bob to remain unaffected by Alice cooldown, got %d: %s", recBobOK.Code, recBobOK.Body.String())
	}

	guestReq := newProxyReq(t, http.MethodPost, "/api/elaborate", "", map[string]string{
		"filename": "Main.lean",
		"source":   "theorem ok : True := trivial",
	})
	guestReq.Header.Set("X-Forwarded-For", "203.0.113.55")
	recGuestOK := httptest.NewRecorder()
	mux.ServeHTTP(recGuestOK, guestReq)
	if recGuestOK.Code != http.StatusOK {
		t.Fatalf("expected Guest IP 203.0.113.55 to remain unaffected by Alice cooldown, got %d: %s", recGuestOK.Code, recGuestOK.Body.String())
	}
}

func TestPhase3RealKernelMultiFilePlaygroundAndFork(t *testing.T) {
	st := lean.DetectLeanToolchain()
	if !st.LeanDetected {
		t.Skip("Lean 4 toolchain not available; skipping real-kernel multi-file playground & fork test")
	}

	wsRoot := t.TempDir()
	webSub, err := fs.Sub(embeddedAssets, "web")
	if err != nil {
		t.Fatalf("fs.Sub web: %v", err)
	}
	auth, err := server.NewAuthenticator(server.AuthConfig{
		Mode:                  server.AuthModeProxy,
		AllowPublicPlayground: true,
	})
	if err != nil {
		t.Fatalf("NewAuthenticator: %v", err)
	}
	srv, err := server.NewWithWorkspaces(
		embeddedAssets,
		wsRoot,
		server.WithAuthenticator(auth),
		server.WithStoreConfig(server.StoreConfig{SharedMode: true}),
	)
	if err != nil {
		t.Fatalf("NewWithWorkspaces: %v", err)
	}
	srv.AddAllowedHosts("proof.example.edu")
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)

	// 1. Guest opens virtual `"system"` `04-type-safety`, adds `playground_bridge_lemma` in-memory to `TypeSafety/Syntax.lean`,
	//    and proves a theorem importing `TypeSafety.Syntax` in `TypeSafety/Preservation.lean` via stateless `POST /api/mutate` + `workspaceFiles` overlay!
	recOpen := httptest.NewRecorder()
	mux.ServeHTTP(recOpen, newProxyReq(t, http.MethodGet, "/api/workspaces/04-type-safety?file=TypeSafety/Syntax.lean", "", nil))
	if recOpen.Code != http.StatusOK {
		t.Fatalf("Guest GET 04-type-safety failed: %d %s", recOpen.Code, recOpen.Body.String())
	}
	var sysSnap server.WorkspaceSnapshot
	if err := json.Unmarshal(recOpen.Body.Bytes(), &sysSnap); err != nil {
		t.Fatalf("decode 04-type-safety: %v", err)
	}
	var origSyntaxSrc string
	for _, f := range sysSnap.Files {
		if f.Path == "TypeSafety/Syntax.lean" {
			origSyntaxSrc = f.Source
		}
	}
	editedSyntax := origSyntaxSrc + "\ntheorem playground_bridge_lemma (P : Prop) (hp : P) : P := hp\n"
	presPlaySrc := "import TypeSafety.Syntax\n\ntheorem use_bridge (P : Prop) (hp : P) : P := by\n  sorry\n"

	recElab := httptest.NewRecorder()
	mux.ServeHTTP(recElab, newProxyReq(t, http.MethodPost, "/api/elaborate", "", map[string]any{
		"workspaceId":    "04-type-safety",
		"workspaceFiles": map[string]string{"TypeSafety/Syntax.lean": editedSyntax},
		"filename":       "TypeSafety/Preservation.lean",
		"source":         presPlaySrc,
	}))
	if recElab.Code != http.StatusOK {
		t.Fatalf("Guest multi-file overlay elaborate failed: %d %s", recElab.Code, recElab.Body.String())
	}
	var openForest lean.ProofForest
	if err := json.Unmarshal(recElab.Body.Bytes(), &openForest); err != nil || len(openForest.Trees) != 1 {
		t.Fatalf("unexpected openForest: err=%v trees=%d", err, len(openForest.Trees))
	}
	rootNodeID := openForest.Trees[0].RootID

	recMut := httptest.NewRecorder()
	mux.ServeHTTP(recMut, newProxyReq(t, http.MethodPost, "/api/mutate", "", lean.MutateRequest{
		WorkspaceID:    "04-type-safety",
		WorkspaceFiles: map[string]string{"TypeSafety/Syntax.lean": editedSyntax},
		Filename:       "TypeSafety/Preservation.lean",
		Source:         openForest.Source,
		SourceHash:     openForest.SourceHash,
		Operation:      "apply_tactic",
		NodeID:         rootNodeID,
		ActionID:       "custom_tactic",
		Tactic:         "exact playground_bridge_lemma P hp",
	}))
	if recMut.Code != http.StatusOK {
		t.Fatalf("Guest stateless mutate with cross-file overlay failed: %d %s", recMut.Code, recMut.Body.String())
	}
	var mutRes lean.MutateResponse
	if err := json.Unmarshal(recMut.Body.Bytes(), &mutRes); err != nil {
		t.Fatalf("decode mutate response: %v", err)
	}
	if mutRes.Persisted {
		t.Fatalf("expected persisted=false on guest playground mutation")
	}
	if len(mutRes.Forest.Trees) != 1 || mutRes.Forest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected verified verdict from real Lean kernel using overlay import, got: %+v", mutRes.Forest.Trees)
	}

	// 2. Authenticated user `bob` forks `04-type-safety` carrying both edited files + a sidecar layout -> real kernel verifies forked workspace on disk!
	recFork := httptest.NewRecorder()
	mux.ServeHTTP(recFork, newProxyReq(t, http.MethodPost, "/api/workspaces/04-type-safety/fork", "bob@example.edu", map[string]any{
		"title":      "Bob Soundness Fork",
		"activeFile": "TypeSafety/Preservation.lean",
		"files": []map[string]any{
			{"path": "TypeSafety/Syntax.lean", "source": editedSyntax},
			{
				"path":   "TypeSafety/Preservation.lean",
				"source": mutRes.Forest.Source,
				"layout": map[string]any{
					"version":     1,
					"orientation": "topdown",
					"treeOffsets": map[string]any{"tree_use_bridge": map[string]float64{"x": 120, "y": -40}},
				},
			},
		},
	}))
	if recFork.Code != http.StatusCreated {
		t.Fatalf("Bob fork 04-type-safety failed: %d %s", recFork.Code, recFork.Body.String())
	}
	var forkSnap server.WorkspaceSnapshot
	if err := json.Unmarshal(recFork.Body.Bytes(), &forkSnap); err != nil {
		t.Fatalf("decode forkSnap: %v", err)
	}
	if forkSnap.Forest == nil || len(forkSnap.Forest.Trees) != 1 || forkSnap.Forest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected forked 04-type-safety active file to verify cleanly on disk, got: %+v", forkSnap.Forest)
	}
	if _, stErr := os.Stat(filepath.Join(wsRoot, forkSnap.ID, "TypeSafety", "Preservation.proof-forest.json")); stErr != nil {
		t.Fatalf("expected forked sidecar layout file persisted on disk: %v", stErr)
	}
	if _, sysDirErr := os.Stat(filepath.Join(wsRoot, "04-type-safety")); !os.IsNotExist(sysDirErr) {
		t.Fatalf("expected virtual system sample 04-type-safety never written to disk (err=%v)", sysDirErr)
	}
}

func TestIssue11StatusCachingAndFieldRedaction(t *testing.T) {
	var healthHits atomic.Int32
	workerSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path == "/healthz" {
			healthHits.Add(1)
			w.Header().Set("Content-Type", "application/json")
			_, _ = w.Write([]byte(`{"ok":true,"engineMode":"lean4-proof-only","leanMode":"proof-only","leanDetected":true,"workerActive":true,"workerSlots":4,"busySlots":1,"leanPath":"/opt/lean/bin/lean","leanVersion":"4.29.0","goArch":"arm64"}`))
			return
		}
		http.NotFound(w, r)
	}))
	defer workerSrv.Close()

	lean.SetRemoteWorkerURL(workerSrv.URL)
	t.Cleanup(func() { lean.SetRemoteWorkerURL("") })

	// 1. Unauthenticated visitor on a closed `proxy` server (`canExecute: false`):
	//    must trigger 0 worker `/healthz` calls and leak no URLs, paths, arch, or version strings.
	_, closedMux := buildAuthTestStack(t, t.TempDir(), server.AuthConfig{
		Mode:                  server.AuthModeProxy,
		AllowPublicPlayground: false,
	}, server.StoreConfig{SharedMode: true}, nil)

	recClosed := httptest.NewRecorder()
	closedMux.ServeHTTP(recClosed, newProxyReq(t, http.MethodGet, "/api/status", "", nil))
	if recClosed.Code != http.StatusOK {
		t.Fatalf("closed proxy /api/status got %d", recClosed.Code)
	}
	if got := healthHits.Load(); got != 0 {
		t.Fatalf("expected 0 worker /healthz calls for unauthenticated closed-proxy caller, got %d", got)
	}
	var closedFields map[string]any
	if err := json.Unmarshal(recClosed.Body.Bytes(), &closedFields); err != nil {
		t.Fatalf("decode closed status: %v", err)
	}
	for _, forbidden := range []string{"workerUrl", "leanPath", "goArch", "workerSlots", "busySlots", "workerActive", "leanVersion"} {
		if _, exists := closedFields[forbidden]; exists {
			t.Fatalf("closed proxy /api/status leaked %q: %s", forbidden, recClosed.Body.String())
		}
	}

	// 2. Six consecutive `/api/status` calls with `canExecute: true` must hit worker `/healthz` ONCE
	//    and omit `workerUrl`, `leanPath`, `goArch`, `workerSlots`, `busySlots`, and `workerActive` (Issue #11 Probe B).
	_, openMux := buildAuthTestStack(t, t.TempDir(), server.AuthConfig{
		Mode:                  server.AuthModeProxy,
		AllowPublicPlayground: true,
	}, server.StoreConfig{SharedMode: true}, nil)

	for i := 0; i < 6; i++ {
		rec := httptest.NewRecorder()
		openMux.ServeHTTP(rec, newProxyReq(t, http.MethodGet, "/api/status", "alice@example.edu", nil))
		if rec.Code != http.StatusOK {
			t.Fatalf("call %d /api/status got %d", i+1, rec.Code)
		}
		var fields map[string]any
		if err := json.Unmarshal(rec.Body.Bytes(), &fields); err != nil {
			t.Fatalf("decode status: %v", err)
		}
		for _, forbidden := range []string{"workerUrl", "leanPath", "goArch", "workerSlots", "busySlots", "workerActive"} {
			if _, exists := fields[forbidden]; exists {
				t.Fatalf("/api/status leaked internal field %q: %s", forbidden, rec.Body.String())
			}
		}
		if fields["engineMode"] != "lean4-proof-only" || fields["leanVersion"] != "4.29.0" {
			t.Fatalf("unexpected /api/status payload: %+v", fields)
		}
	}
	if got := healthHits.Load(); got != 1 {
		t.Fatalf("expected 6 /api/status calls to produce 1 worker /healthz request via TTL cache, got %d", got)
	}

	// 3. Concurrent cold-cache `/api/status` burst coalesces onto a single `/healthz` probe (PR #12 follow-up).
	var slowHealthHits atomic.Int32
	slowWorkerSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path == "/healthz" {
			slowHealthHits.Add(1)
			time.Sleep(40 * time.Millisecond)
			w.Header().Set("Content-Type", "application/json")
			_, _ = w.Write([]byte(`{"ok":true,"engineMode":"lean4-proof-only","leanMode":"proof-only","leanDetected":true,"workerActive":true,"workerSlots":4,"busySlots":0,"leanVersion":"4.29.0"}`))
			return
		}
		http.NotFound(w, r)
	}))
	defer slowWorkerSrv.Close()

	lean.SetRemoteWorkerURL(slowWorkerSrv.URL)
	var wg sync.WaitGroup
	const burst = 20
	errCh := make(chan error, burst)
	for i := 0; i < burst; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			rec := httptest.NewRecorder()
			openMux.ServeHTTP(rec, newProxyReq(t, http.MethodGet, "/api/status", "alice@example.edu", nil))
			if rec.Code != http.StatusOK {
				errCh <- fmt.Errorf("concurrent /api/status got %d", rec.Code)
			}
		}()
	}
	wg.Wait()
	close(errCh)
	for err := range errCh {
		t.Fatal(err)
	}
	if got := slowHealthHits.Load(); got != 1 {
		t.Fatalf("expected %d concurrent cold-cache /api/status calls to coalesce into 1 worker /healthz probe, got %d", burst, got)
	}
}

func TestRemovedLegacyAuthEnvVarsFailFast(t *testing.T) {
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

func TestIssue11PerWorkspaceFileAndByteLimits(t *testing.T) {
	wsRoot := t.TempDir()
	_, mux := buildAuthTestStack(t, wsRoot, server.AuthConfig{
		Mode: server.AuthModeProxy,
	}, server.StoreConfig{SharedMode: true}, nil)

	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newProxyReq(t, http.MethodPost, "/api/workspaces", "alice@example.edu", map[string]string{
		"title": "Bounded Workspace",
	}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("create failed: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var created server.WorkspaceSnapshot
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

	// 2. Save another 60 files (261 > 250) -> rejected with 413, leaving 201 files untouched on disk (Issue #11 Probe C).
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
	store, err := server.NewWorkspaceStore(embeddedAssets, t.TempDir(), server.StoreConfig{SharedMode: true})
	if err != nil {
		t.Fatalf("NewWorkspaceStore: %v", err)
	}
	byteWs, err := store.CreateWorkspaceFor("alice@example.edu", "Byte Cap Test", "")
	if err != nil {
		t.Fatalf("CreateWorkspaceFor: %v", err)
	}
	sevenMiBComment := "-- " + strings.Repeat("x", 7<<20) + "\ntheorem big : True := trivial\n"
	for i := 0; i < 4; i++ {
		if _, _, sErr := store.SaveFiles(byteWs.ID, []server.BatchFileUpdate{{
			Path:   fmt.Sprintf("Chunk%d.lean", i),
			Source: sevenMiBComment,
		}}, "", false); sErr != nil {
			t.Fatalf("chunk %d (<= 28 MiB) unexpectedly failed: %v", i, sErr)
		}
	}
	if _, _, fifthErr := store.SaveFiles(byteWs.ID, []server.BatchFileUpdate{{
		Path:   "Chunk4.lean",
		Source: sevenMiBComment,
	}}, "", false); !errors.Is(fifthErr, server.ErrWorkspaceSizeLimit) {
		t.Fatalf("expected 5th 7 MiB chunk (~35 MiB > 32 MiB) to fail with ErrWorkspaceSizeLimit, got %v", fifthErr)
	}
}

type alwaysBusyDispatcher struct{}

func (alwaysBusyDispatcher) Dispatch(_ context.Context, _ lean.DispatchContext, _, _ string, _ lean.WorkspaceResolution) (*lean.ProofForest, error) {
	return nil, lean.ErrWorkerBusy
}

func TestIssue11QueueFullWorkspaceEndpointsSkipElaborationCleanly(t *testing.T) {
	_, mux := buildAuthTestStack(t, t.TempDir(), server.AuthConfig{
		Mode: server.AuthModeProxy,
	}, server.StoreConfig{SharedMode: true}, alwaysBusyDispatcher{})

	// 1. Direct `/api/elaborate` returns `503 Service Unavailable`.
	recElab := httptest.NewRecorder()
	mux.ServeHTTP(recElab, newProxyReq(t, http.MethodPost, "/api/elaborate", "alice@example.edu", map[string]string{
		"filename": "Main.lean",
		"source":   "theorem busy_test : True := trivial\n",
	}))
	if recElab.Code != http.StatusServiceUnavailable {
		t.Fatalf("expected 503 on /api/elaborate when busy, got %d (%s)", recElab.Code, recElab.Body.String())
	}

	// 2. Importing, opening, batch-saving, and forking uncached workspace sources succeed (`201`/`200`)
	//    with `forest == nil` and `elaborationSkipped != ""` — NEVER fabricating a Line-1 Lean diagnostic!
	recCreate := httptest.NewRecorder()
	mux.ServeHTTP(recCreate, newProxyReq(t, http.MethodPost, "/api/workspaces/import", "alice@example.edu", map[string]any{
		"title": "Busy Import",
		"files": []map[string]string{{"path": "Main.lean", "content": "theorem uncached_busy_open_1 : True := trivial\n"}},
	}))
	if recCreate.Code != http.StatusCreated {
		t.Fatalf("import while busy failed: %d %s", recCreate.Code, recCreate.Body.String())
	}
	var created server.WorkspaceSnapshot
	_ = json.Unmarshal(recCreate.Body.Bytes(), &created)
	if created.Forest != nil || created.ElaborationSkipped == "" {
		t.Fatalf("expected Forest==nil and ElaborationSkipped set on import under load, got forest=%+v skip=%q", created.Forest, created.ElaborationSkipped)
	}

	recGet := httptest.NewRecorder()
	mux.ServeHTTP(recGet, newProxyReq(t, http.MethodGet, "/api/workspaces/"+created.ID, "alice@example.edu", nil))
	if recGet.Code != http.StatusOK {
		t.Fatalf("get while busy failed: %d", recGet.Code)
	}
	var opened server.WorkspaceSnapshot
	_ = json.Unmarshal(recGet.Body.Bytes(), &opened)
	if opened.Forest != nil || opened.ElaborationSkipped == "" {
		t.Fatalf("expected Forest==nil and ElaborationSkipped set on open under load, got forest=%+v skip=%q", opened.Forest, opened.ElaborationSkipped)
	}

	recSave := httptest.NewRecorder()
	mux.ServeHTTP(recSave, newProxyReq(t, http.MethodPut, "/api/workspaces/"+created.ID+"/files", "alice@example.edu", map[string]any{
		"files":     []map[string]any{{"path": "Main.lean", "source": "theorem uncached_busy_save_2 : True := trivial\n"}},
		"elaborate": true,
	}))
	if recSave.Code != http.StatusOK {
		t.Fatalf("save while busy failed: %d %s", recSave.Code, recSave.Body.String())
	}
	var saveResp struct {
		Forest             *lean.ProofForest        `json:"forest"`
		ElaborationSkipped string                   `json:"elaborationSkipped"`
		Workspace          server.WorkspaceSnapshot `json:"workspace"`
	}
	_ = json.Unmarshal(recSave.Body.Bytes(), &saveResp)
	if saveResp.Forest != nil || saveResp.ElaborationSkipped == "" || saveResp.Workspace.Files[0].Source != "theorem uncached_busy_save_2 : True := trivial\n" {
		t.Fatalf("expected save under load to persist source with forest=nil & elaborationSkipped, got %+v", saveResp)
	}

	recFork := httptest.NewRecorder()
	mux.ServeHTTP(recFork, newProxyReq(t, http.MethodPost, "/api/workspaces/"+created.ID+"/fork", "alice@example.edu", map[string]any{
		"files": []map[string]any{{"path": "Main.lean", "source": "theorem uncached_busy_fork_3 : True := trivial\n"}},
	}))
	if recFork.Code != http.StatusCreated {
		t.Fatalf("fork while busy failed: %d %s", recFork.Code, recFork.Body.String())
	}
	var forked server.WorkspaceSnapshot
	_ = json.Unmarshal(recFork.Body.Bytes(), &forked)
	if forked.Forest != nil || forked.ElaborationSkipped == "" {
		t.Fatalf("expected Forest==nil and ElaborationSkipped set on fork under load, got forest=%+v skip=%q", forked.Forest, forked.ElaborationSkipped)
	}
}
