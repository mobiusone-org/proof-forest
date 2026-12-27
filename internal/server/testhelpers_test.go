// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"io/fs"
	"net/http"
	"net/http/httptest"
	"regexp"
	"strings"
	"testing"
	"testing/fstest"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

var randomWsIDRe = regexp.MustCompile(`^ws_[0-9a-f]{32}$`)

type funcAdapter func(ctx context.Context, meta prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error)

func (f funcAdapter) Info(_ context.Context) prover.WorkerInfoResponse {
	return prover.WorkerInfoResponse{
		OK:              true,
		ProtocolVersion: prover.ProtocolVersion,
		WorkerActive:    true,
		WorkerSlots:     2,
		EngineMode:      "lean4-proof-only",
		LeanMode:        prover.PolicyProofOnly,
		LeanVersion:     "Lean 4.36.0",
		Environment: prover.EnvironmentInfo{
			ID:              "lean4-proof-only",
			Language:        "lean4",
			DisplayName:     "Lean 4.36.0",
			EngineVersion:   "Lean 4.36.0",
			EngineMode:      "lean4-proof-only",
			Extensions:      []string{".lean"},
			ExecutionPolicy: prover.PolicyProofOnly,
			Capabilities: prover.Capabilities{
				Diagnostics: true,
				Forest:      true,
				Mutate:      true,
			},
			Available: true,
		},
	}
}

func (f funcAdapter) Elaborate(ctx context.Context, meta prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
	return f(ctx, meta, in)
}

func (f funcAdapter) Mutate(ctx context.Context, meta prover.DispatchContext, in prover.MutateInput) (*prover.MutateResponse, error) {
	req := in.Request
	clean := prover.StripEmbeddedLayout(req.Filename, req.Source)
	if strings.TrimSpace(req.SourceHash) != "" && req.SourceHash != prover.ComputeSourceHash(clean) {
		return nil, prover.ErrStaleSourceHash
	}
	// First check baseline source
	if _, err := f(ctx, meta, prover.ElaborateInput{
		AffinityKey: in.AffinityKey,
		Filename:    req.Filename,
		Source:      clean,
		Files:       in.Files,
	}); err != nil {
		return nil, err
	}

	var nextSrc string
	switch req.Operation {
	case "add_theorem":
		kind := strings.TrimSpace(req.DeclKind)
		if kind == "" {
			kind = "theorem"
		}
		name := strings.TrimSpace(req.DeclName)
		if name == "" {
			name = "added_thm"
		}
		goal := strings.TrimSpace(req.Goal)
		if goal == "" {
			goal = "True"
		}
		nextSrc = strings.TrimRight(clean, "\n") + fmt.Sprintf("\n\n%s %s : %s := by\n  sorry\n", kind, name, goal)
	case "apply_tactic":
		tac := strings.TrimSpace(req.Tactic)
		if tac == "" {
			tac = "trivial"
		}
		nextSrc = strings.Replace(clean, "sorry", tac, 1)
	default:
		nextSrc = clean
	}

	nextForest, err := f(ctx, meta, prover.ElaborateInput{
		AffinityKey: in.AffinityKey,
		Filename:    req.Filename,
		Source:      nextSrc,
		Files:       in.Files,
	})
	if err != nil {
		return nil, err
	}
	nextForest.Source = nextSrc
	nextForest.SourceHash = prover.ComputeSourceHash(nextSrc)
	return &prover.MutateResponse{
		Forest:  nextForest,
		Summary: "applied " + req.Operation,
	}, nil
}

type alwaysBusyAdapter struct{}

func (alwaysBusyAdapter) Info(_ context.Context) prover.WorkerInfoResponse {
	return funcAdapter(nil).Info(context.Background())
}

func (alwaysBusyAdapter) Elaborate(_ context.Context, _ prover.DispatchContext, _ prover.ElaborateInput) (*prover.ProofForest, error) {
	return nil, prover.ErrWorkerBusy
}

func (alwaysBusyAdapter) Mutate(_ context.Context, _ prover.DispatchContext, _ prover.MutateInput) (*prover.MutateResponse, error) {
	return nil, prover.ErrWorkerBusy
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

func syntheticForest(filename, cleanSource string) *prover.ProofForest {
	return &prover.ProofForest{
		EngineMode: "lean4-proof-only",
		Filename:   filename,
		Source:     cleanSource,
		SourceHash: prover.ComputeSourceHash(cleanSource),
		Trees: []prover.DerivationTree{{
			ID:        "tree_ok",
			Name:      "ok",
			DeclKind:  "theorem",
			Statement: "True",
			Verdict:   "verified",
			RootID:    "tree_ok_r",
			Nodes: []*prover.DerivationNode{{
				ID:       "tree_ok_r",
				TreeID:   "tree_ok",
				Goal:     "True",
				Tactic:   "trivial",
				RuleName: "trivial",
				RuleKind: "axiom",
				Status:   "closed",
			}},
		}},
		Stats: prover.ForestStats{TotalTrees: 1, TotalNodes: 1},
	}
}

func defaultMockAdapter() prover.Adapter {
	return funcAdapter(func(_ context.Context, _ prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
		return syntheticForest(in.Filename, in.Source), nil
	})
}

func newTestServer(t *testing.T, wsDir string, opts ...ServerOption) (*Server, *http.ServeMux) {
	t.Helper()
	rootFS, webSub := fixtureAssetsFS(t)
	allOpts := append([]ServerOption{
		WithProverAdapter(defaultMockAdapter()),
		WithEnableForestCache(false),
	}, opts...)
	srv, err := NewWithWorkspaces(rootFS, wsDir, allOpts...)
	if err != nil {
		t.Fatalf("NewWithWorkspaces failed: %v", err)
	}
	t.Cleanup(func() {
		shutCtx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
		defer cancel()
		_ = srv.Shutdown(shutCtx)
	})
	mux := http.NewServeMux()
	srv.RegisterRoutes(mux, webSub)
	return srv, mux
}

func buildAuthTestStack(t *testing.T, wsDir string, authCfg AuthConfig, storeCfg StoreConfig, ad prover.Adapter) (*Server, *http.ServeMux) {
	t.Helper()
	auth, err := NewAuthenticator(authCfg)
	if err != nil {
		t.Fatalf("NewAuthenticator(%+v): %v", authCfg, err)
	}
	if ad == nil {
		ad = defaultMockAdapter()
	}
	srv, mux := newTestServer(
		t,
		wsDir,
		WithAuthenticator(auth),
		WithStoreConfig(storeCfg),
		WithProverAdapter(ad),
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
