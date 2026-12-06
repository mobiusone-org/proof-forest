package server

import (
	"bytes"
	"context"
	"encoding/json"
	"io"
	"io/fs"
	"net/http"
	"net/http/httptest"
	"regexp"
	"strings"
	"testing"
	"testing/fstest"

	"proof-forest/internal/lean"
)

var randomWsIDRe = regexp.MustCompile(`^ws_[0-9a-f]{32}$`)

type funcDispatcher func(ctx context.Context, meta lean.DispatchContext, filename, cleanSource string, res lean.WorkspaceResolution) (*lean.ProofForest, error)

func (f funcDispatcher) Dispatch(ctx context.Context, meta lean.DispatchContext, filename, cleanSource string, res lean.WorkspaceResolution) (*lean.ProofForest, error) {
	return f(ctx, meta, filename, cleanSource, res)
}

type alwaysBusyDispatcher struct{}

func (alwaysBusyDispatcher) Dispatch(_ context.Context, _ lean.DispatchContext, _, _ string, _ lean.WorkspaceResolution) (*lean.ProofForest, error) {
	return nil, lean.ErrWorkerBusy
}

type headerAuthenticator struct{}

func (headerAuthenticator) Mode() string { return AuthModeNone }

func (headerAuthenticator) ResolvePrincipal(_ *http.Request) (Principal, error) {
	return localOwnerPrincipal(), nil
}

func (headerAuthenticator) ResolveActor(r *http.Request) RequestActor {
	if act := strings.TrimSpace(r.Header.Get("X-Test-Actor")); act != "" {
		return RequestActor{Key: act}
	}
	return RequestActor{Key: "actor:default"}
}

func fixtureAssetsFS(t *testing.T) (fs.FS, fs.FS) {
	t.Helper()
	memFS := fstest.MapFS{
		"web/index.html":                        {Data: []byte("<!doctype html><html><head><script src=\"/js/theme-init.js\"></script></head><body><script type=\"module\" src=\"/js/app.js\"></script></body></html>\n")},
		"web/styles.css":                        {Data: []byte(":root { color-scheme: dark light; }\n")},
		"web/js/theme-init.js":                  {Data: []byte("document.documentElement.dataset.theme = 'dark';\n")},
		"web/js/app.js":                         {Data: []byte("export const ready = true;\n")},
		"examples/IntuitionisticLogic.lean":     {Data: []byte("theorem demo_logic (P : Prop) (hp : P) : P := hp\n")},
		"examples/HoareLogic.lean":              {Data: []byte("theorem demo_hoare : True := trivial\n")},
		"examples/StackCompiler.lean":           {Data: []byte("theorem demo_compiler : True := trivial\n")},
		"examples/TypeSafety/Syntax.lean":       {Data: []byte("theorem skk_type : True := trivial\n")},
		"examples/TypeSafety/Progress.lean":     {Data: []byte("import TypeSafety.Syntax\ntheorem progress : True := trivial\n")},
		"examples/TypeSafety/Preservation.lean": {Data: []byte("import TypeSafety.Syntax\nimport TypeSafety.Progress\ntheorem preservation : True := trivial\n")},
		"examples/ScaleVerification.lean":       {Data: []byte("theorem demo_scale : True := trivial\n")},
	}
	webSub, err := fs.Sub(memFS, "web")
	if err != nil {
		t.Fatalf("fs.Sub web: %v", err)
	}
	return memFS, webSub
}

func syntheticForest(filename, cleanSource string) *lean.ProofForest {
	return &lean.ProofForest{
		EngineMode: "lean4-proof-only",
		Source:     cleanSource,
		Trees: []lean.DerivationTree{{
			ID:        "tree_ok",
			Name:      "ok",
			DeclKind:  "theorem",
			Statement: "True",
			Verdict:   "verified",
			RootID:    "tree_ok_r",
			Nodes: []*lean.DerivationNode{{
				ID:       "tree_ok_r",
				TreeID:   "tree_ok",
				Goal:     "True",
				Tactic:   "trivial",
				RuleName: "trivial",
				RuleKind: "axiom",
				Status:   "closed",
			}},
		}},
		Stats: lean.ForestStats{TotalTrees: 1, TotalNodes: 1},
	}
}

func defaultMockDispatcher() lean.WorkerDispatcher {
	return funcDispatcher(func(_ context.Context, _ lean.DispatchContext, filename, cleanSource string, _ lean.WorkspaceResolution) (*lean.ProofForest, error) {
		return syntheticForest(filename, cleanSource), nil
	})
}

func newTestServer(t *testing.T, wsDir string, opts ...ServerOption) (*Server, *http.ServeMux) {
	t.Helper()
	rootFS, webSub := fixtureAssetsFS(t)
	allOpts := append([]ServerOption{WithWorkerDispatcher(defaultMockDispatcher())}, opts...)
	srv, err := NewWithWorkspaces(rootFS, wsDir, allOpts...)
	if err != nil {
		t.Fatalf("NewWithWorkspaces failed: %v", err)
	}
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)
	return srv, mux
}

func buildAuthTestStack(t *testing.T, wsDir string, authCfg AuthConfig, storeCfg StoreConfig, disp lean.WorkerDispatcher) (*Server, *http.ServeMux) {
	t.Helper()
	auth, err := NewAuthenticator(authCfg)
	if err != nil {
		t.Fatalf("NewAuthenticator(%+v): %v", authCfg, err)
	}
	if disp == nil {
		disp = defaultMockDispatcher()
	}
	srv, mux := newTestServer(
		t,
		wsDir,
		WithAuthenticator(auth),
		WithStoreConfig(storeCfg),
		WithWorkerDispatcher(disp),
	)
	srv.AddAllowedHosts("127.0.0.1:8420,proof.example.edu")
	return srv, mux
}

func newLoopbackReq(method, target string, body io.Reader, contentType string) *http.Request {
	req := httptest.NewRequest(method, target, body)
	req.Host = "127.0.0.1:8420"
	if contentType != "" {
		req.Header.Set("Content-Type", contentType)
	}
	return req
}

func newJSONReq(t *testing.T, method, target string, payload any) *http.Request {
	t.Helper()
	b, err := json.Marshal(payload)
	if err != nil {
		t.Fatalf("marshal payload: %v", err)
	}
	return newLoopbackReq(method, target, bytes.NewReader(b), "application/json")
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
