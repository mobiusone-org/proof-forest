// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package prover

import (
	"context"
	"errors"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
)

type mockTier1Adapter struct {
	env EnvironmentInfo
}

func (m *mockTier1Adapter) Info(_ context.Context) WorkerInfoResponse {
	return WorkerInfoResponse{
		OK:              true,
		ProtocolVersion: ProtocolVersion,
		Environment:     m.env,
		WorkerActive:    true,
		WorkerSlots:     2,
	}
}

func (m *mockTier1Adapter) Elaborate(ctx context.Context, _ DispatchContext, in ElaborateInput) (*ProofForest, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	clean := StripEmbeddedLayout(in.Filename, in.Source)
	var diags []Diagnostic
	if strings.Contains(clean, "SYNTAX_ERROR") {
		diags = append(diags, Diagnostic{Line: 1, Column: 1, Severity: "error", Message: "mock syntax error"})
	}
	return &ProofForest{
		EnvironmentID: m.env.ID,
		Language:      m.env.Language,
		FileExt:       m.env.Extensions[0],
		Filename:      in.Filename,
		Source:        clean,
		SourceHash:    ComputeSourceHash(clean),
		EngineMode:    m.env.EngineMode,
		Trees:         []DerivationTree{},
		Diagnostics:   diags,
	}, nil
}

func (m *mockTier1Adapter) Mutate(_ context.Context, _ DispatchContext, _ MutateInput) (*MutateResponse, error) {
	return nil, ErrMutateUnsupported
}

func TestRegistryMultiEnvironmentGroupingPolicyAndConformance(t *testing.T) {
	reg := NewRegistry()

	// Simulate 3 remote worker containers:
	//   - 2 replicas of `lean4-4.36.0-std` (proof-only, 2 slots each -> pooled into 4 slots)
	//   - 1 instance of `lean4-4.36.0-mathlib` (unrestricted, 2 slots)
	//   - 1 instance of `rocq-9.0` (unrestricted, Tier 1 diagnostics-only, 1 slot)
	reg.probeClientOverride = func(u string) (WorkerInfoResponse, bool) {
		switch u {
		case "http://lean-std-1:8421", "http://lean-std-2:8421":
			return WorkerInfoResponse{
				OK:              true,
				ProtocolVersion: ProtocolVersion,
				WorkerActive:    true,
				WorkerSlots:     2,
				Environment: EnvironmentInfo{
					ID:              "lean4-4.36.0-std",
					Language:        "lean4",
					DisplayName:     "Lean 4.36.0",
					EngineVersion:   "Lean 4.36.0",
					EngineMode:      "lean4-proof-only",
					Extensions:      []string{".lean"},
					ExecutionPolicy: PolicyProofOnly,
					Capabilities:    Capabilities{Diagnostics: true, Forest: true, Mutate: true},
				},
			}, true
		case "http://lean-mathlib:8421":
			return WorkerInfoResponse{
				OK:              true,
				ProtocolVersion: ProtocolVersion,
				WorkerActive:    true,
				WorkerSlots:     2,
				Environment: EnvironmentInfo{
					ID:              "lean4-4.36.0-mathlib",
					Language:        "lean4",
					DisplayName:     "Lean 4.36.0",
					EngineVersion:   "Lean 4.36.0",
					EngineMode:      "lean4-kernel",
					Extensions:      []string{".lean"},
					ExecutionPolicy: PolicyUnrestricted,
					Capabilities:    Capabilities{Diagnostics: true, Forest: true, Mutate: true},
				},
			}, true
		case "http://rocq-worker:8421":
			return WorkerInfoResponse{
				OK:              true,
				ProtocolVersion: ProtocolVersion,
				WorkerActive:    true,
				WorkerSlots:     1,
				Environment: EnvironmentInfo{
					ID:              "rocq-9.0",
					Language:        "rocq",
					DisplayName:     "Rocq 9.0",
					EngineVersion:   "Rocq 9.0",
					EngineMode:      "rocq-kernel",
					Extensions:      []string{".v"},
					ExecutionPolicy: PolicyUnrestricted,
					Capabilities:    Capabilities{Diagnostics: true, Forest: false, Mutate: false},
				},
			}, true
		default:
			return WorkerInfoResponse{}, false
		}
	}

	reg.SetRemoteWorkerURLs("http://lean-std-1:8421, http://lean-std-2:8421, http://lean-mathlib:8421, http://rocq-worker:8421")

	// 1. With AllowUnrestricted=true: 3 distinct environments, TotalSlots = (2+2) + 2 + 1 = 7
	snap := reg.Snapshot(context.Background())
	if len(snap.Environments) != 3 || snap.TotalSlots != 7 {
		t.Fatalf("expected 3 grouped environments with 7 total slots, got %+v", snap)
	}

	adStd, envStd, err := reg.Resolve(context.Background(), "", "Main.lean")
	if err != nil || envStd.ID != "lean4-4.36.0-std" {
		t.Fatalf("expected default .lean resolution to lean4-4.36.0-std, got env=%+v err=%v", envStd, err)
	}
	if pool, ok := adStd.(*RemotePoolAdapter); !ok || len(pool.URLs()) != 2 {
		t.Fatalf("expected lean4-4.36.0-std to pool both replica URLs, got %T (%+v)", adStd, adStd)
	}

	_, envMathlib, err := reg.Resolve(context.Background(), "lean4-4.36.0-mathlib", "Main.lean")
	if err != nil || envMathlib.ID != "lean4-4.36.0-mathlib" {
		t.Fatalf("expected explicit environmentId resolution to mathlib, got env=%+v err=%v", envMathlib, err)
	}

	_, envRocq, err := reg.Resolve(context.Background(), "", "Proof.v")
	if err != nil || envRocq.ID != "rocq-9.0" {
		t.Fatalf("expected .v file to resolve to rocq-9.0, got env=%+v err=%v", envRocq, err)
	}

	if _, _, missingErr := reg.Resolve(context.Background(), "nonexistent-env", "Main.lean"); !errors.Is(missingErr, ErrEnvironmentNotFound) {
		t.Fatalf("expected ErrEnvironmentNotFound for unknown environmentId, got %v", missingErr)
	}

	// 2. With AllowUnrestricted=false: unrestricted workers are filtered out, leaving only proof-only environment
	reg.SetAllowUnrestricted(false)
	snapRestricted := reg.Snapshot(context.Background())
	if len(snapRestricted.Environments) != 1 || snapRestricted.Environments[0].ID != "lean4-4.36.0-std" || snapRestricted.TotalSlots != 4 {
		t.Fatalf("expected only proof-only environment when AllowUnrestricted=false, got %+v", snapRestricted)
	}

	// 3. Tier 1 mock adapter passes shared conformance suite (including capability-gated Mutate rejection)
	tier1 := &mockTier1Adapter{
		env: EnvironmentInfo{
			ID:              "rocq-tier1-mock",
			Language:        "rocq",
			DisplayName:     "Rocq 9.0",
			EngineMode:      "rocq-check",
			Extensions:      []string{".v"},
			ExecutionPolicy: PolicyProofOnly,
			Capabilities:    Capabilities{Diagnostics: true, Forest: false, Mutate: false},
			Available:       true,
		},
	}
	RunAdapterConformanceSuite(t, tier1, ConformanceFixture{
		ValidFilename: "Demo.v",
		ValidSource:   "Theorem t : True. Proof. exact I. Qed.\n",
		InvalidSource: "SYNTAX_ERROR\n",
	})
}

func TestLayoutCommentCodecsAndModulePrefixDetection(t *testing.T) {
	layout := &SidecarLayout{
		Version:     1,
		Orientation: "topdown",
		Notes:       []BoardNote{{ID: "n1", Body: " Watch -/ and *) escapes ", Color: "mint"}},
	}
	for _, tc := range []struct {
		file string
		src  string
	}{
		{"Test.lean", "theorem a : True := trivial\n"},
		{"Test.v", "Theorem a : True. Proof. exact I. Qed.\n"},
		{"Test.thy", "theory Test imports Main begin end\n"},
	} {
		embedded := EmbedLayoutComment(tc.file, tc.src, layout)
		extracted := ExtractEmbeddedLayout(tc.file, embedded)
		if extracted == nil || extracted.Orientation != "topdown" || len(extracted.Notes) != 1 {
			t.Fatalf("%s failed layout round-trip: %+v\nembedded:\n%s", tc.file, extracted, embedded)
		}
		if stripped := StripEmbeddedLayout(tc.file, embedded); stripped != tc.src {
			t.Fatalf("%s strip mismatch:\ngot:  %q\nwant: %q", tc.file, stripped, tc.src)
		}
	}

	if !SourceReferencesRootModule("Pkg/A.lean", "-- comment\nimport Pkg.B\n", "Pkg") {
		t.Fatalf("expected Lean import Pkg.B to detect root module prefix Pkg")
	}
	if SourceReferencesRootModule("Wrapper/A.lean", "/- import Wrapper.B -/\n-- import Wrapper.B\ntheorem x : True := Wrapper.foo\n", "Wrapper") {
		t.Fatalf("expected commented-out Lean import or body identifier not to trigger root module prefix")
	}
	if SourceReferencesRootModule("Wrapper/A.lean", "import Std\nopen Wrapper.Sub\nnamespace Wrapper.Sub\ndef msg := \"/- not a comment\"\ntheorem t : True := trivial\n", "Wrapper") {
		t.Fatalf("expected `open Wrapper.Sub` / `namespace Wrapper.Sub` after `import Std` not to be misread as an import header")
	}
	if !SourceReferencesRootModule("Pkg/A.lean", "def pre := 1 -- no header\n", "Pkg") == false {
		t.Fatalf("unexpected header match")
	}
	if !SourceReferencesRootModule("Pkg/A.lean", "module\n-- \"/- fake block open\"\npublic import all Pkg.Core\n", "Pkg") {
		t.Fatalf("expected string-like text in line comment not to break subsequent public import all Pkg.Core")
	}
	if !SourceReferencesRootModule("CoqPkg/A.v", "(* hdr *)\nFrom CoqPkg Require Import Base.\n", "CoqPkg") {
		t.Fatalf("expected Rocq `From CoqPkg Require` to detect root module prefix")
	}

	wrapped := wrapSentinelOnce(ErrWorkerMemoryLimit, "prover worker exceeded subprocess memory limit (3092 MiB > 3072 MiB); worker restarted")
	if !errors.Is(wrapped, ErrWorkerMemoryLimit) {
		t.Fatalf("expected wrapped error to match ErrWorkerMemoryLimit")
	}
	if strings.Count(wrapped.Error(), ErrWorkerMemoryLimit.Error()) != 1 {
		t.Fatalf("expected single sentinel prefix without duplication, got %q", wrapped.Error())
	}
}

type recordingDispatchAdapter struct {
	env      EnvironmentInfo
	lastMeta DispatchContext
	lastAff  string
}

func (r *recordingDispatchAdapter) Info(_ context.Context) WorkerInfoResponse {
	return WorkerInfoResponse{
		OK:              true,
		ProtocolVersion: ProtocolVersion,
		Environment:     r.env,
		WorkerActive:    true,
		WorkerSlots:     2,
	}
}

func (r *recordingDispatchAdapter) Elaborate(_ context.Context, meta DispatchContext, in ElaborateInput) (*ProofForest, error) {
	r.lastMeta = meta
	r.lastAff = in.AffinityKey
	return &ProofForest{
		EnvironmentID: r.env.ID,
		Language:      "lean4",
		FileExt:       ".lean",
		Filename:      in.Filename,
		Source:        in.Source,
		SourceHash:    ComputeSourceHash(in.Source),
		EngineMode:    r.env.EngineMode,
	}, nil
}

func (r *recordingDispatchAdapter) Mutate(ctx context.Context, meta DispatchContext, in MutateInput) (*MutateResponse, error) {
	f, err := r.Elaborate(ctx, meta, ElaborateInput{
		AffinityKey: in.AffinityKey,
		Filename:    in.Request.Filename,
		Source:      in.Request.Source,
	})
	if err != nil {
		return nil, err
	}
	return &MutateResponse{Forest: f, Summary: "ok"}, nil
}

type roundTripFunc func(*http.Request) (*http.Response, error)

func (fn roundTripFunc) RoundTrip(r *http.Request) (*http.Response, error) {
	return fn(r)
}

func TestWorkerHTTPActorHeaderPropagationAndTrailingJSONRejection(t *testing.T) {
	env := EnvironmentInfo{
		ID:              "lean4-std",
		Language:        "lean4",
		DisplayName:     "Lean 4",
		EngineMode:      "lean4-proof-only",
		Extensions:      []string{".lean"},
		ExecutionPolicy: PolicyProofOnly,
		Capabilities:    Capabilities{Diagnostics: true, Forest: true, Mutate: true},
		Available:       true,
	}
	recAd0 := &recordingDispatchAdapter{env: env}
	recAd1 := &recordingDispatchAdapter{env: env}
	handler0 := NewWorkerHTTPHandler(recAd0)
	handler1 := NewWorkerHTTPHandler(recAd1)

	prevTransport := defaultWorkerHTTPClient.Transport
	defaultWorkerHTTPClient.Transport = roundTripFunc(func(r *http.Request) (*http.Response, error) {
		rec := httptest.NewRecorder()
		if r.URL.Host == "worker-1:8421" {
			handler1.ServeHTTP(rec, r)
		} else {
			handler0.ServeHTTP(rec, r)
		}
		return rec.Result(), nil
	})
	defer func() { defaultWorkerHTTPClient.Transport = prevTransport }()

	pool := NewRemotePoolAdapter([]string{"http://worker-0:8421", "http://worker-1:8421"}, env, nil)

	// 1. End-to-end `RemotePoolAdapter` -> `NewWorkerHTTPHandler` round-trips `ActorKey` on `Elaborate` and `Mutate`
	// while distributing empty-`WorkspaceID` playground requests across replicas via `HashAffinityIndex(ActorKey)`.
	hitReplicas := map[int]bool{}
	for _, actor := range []string{"user:alice", "user:bob", "user:carol", "user:dave"} {
		_, err := pool.Elaborate(context.Background(), DispatchContext{ActorKey: actor}, ElaborateInput{
			Filename: "Main.lean",
			Source:   "theorem t : True := trivial\n",
		})
		if err != nil {
			t.Fatalf("RemotePoolAdapter.Elaborate(%s): %v", actor, err)
		}
		idx := HashAffinityIndex(actor, 2)
		hitReplicas[idx] = true
		gotAd := recAd0
		if idx == 1 {
			gotAd = recAd1
		}
		if gotAd.lastMeta.ActorKey != actor || gotAd.lastMeta.WorkspaceID != "" || gotAd.lastAff != "" {
			t.Fatalf("expected replica %d to receive ActorKey=%q and empty WorkspaceID, got meta=%+v aff=%q",
				idx, actor, gotAd.lastMeta, gotAd.lastAff)
		}
	}
	if len(hitReplicas) != 2 {
		t.Fatalf("expected empty-WorkspaceID playground actors to distribute across both replicas, got %v", hitReplicas)
	}

	_, mErr := pool.Mutate(context.Background(), DispatchContext{
		ActorKey:    "user:alice",
		WorkspaceID: "ws-proof-1",
	}, MutateInput{
		Request: MutateRequest{
			Filename:  "Main.lean",
			Source:    "theorem t : True := trivial\n",
			Operation: "reset_sorry",
		},
	})
	if mErr != nil {
		t.Fatalf("RemotePoolAdapter.Mutate: %v", mErr)
	}
	mutReplica := recAd0
	if HashAffinityIndex("ws-proof-1", 2) == 1 {
		mutReplica = recAd1
	}
	if mutReplica.lastMeta.ActorKey != "user:alice" || mutReplica.lastMeta.WorkspaceID != "ws-proof-1" {
		t.Fatalf("expected Mutate to round-trip ActorKey and WorkspaceID, got %+v", mutReplica.lastMeta)
	}

	// 2. Trailing JSON tokens are rejected by `NewWorkerHTTPHandler` with HTTP 400 (both elaborate and mutate).
	for _, path := range []string{"/v1/elaborate", "/v1/mutate"} {
		badReq := httptest.NewRequest(http.MethodPost, path, strings.NewReader(`{"filename":"Main.lean"} {"trailing":1}`))
		badReq.Header.Set("Content-Type", "application/json")
		badRec := httptest.NewRecorder()
		handler0.ServeHTTP(badRec, badReq)
		if badRec.Code != http.StatusBadRequest {
			t.Fatalf("expected 400 Bad Request for trailing JSON tokens on %s, got %d (%s)", path, badRec.Code, badRec.Body.String())
		}
	}

	// 3. Header sanitization drops CR/LF control characters while deterministically hashing non-ASCII actor keys.
	if got := sanitizeDispatchHeaderToken("user:alice\r\nInjected: 1"); got != "" {
		t.Fatalf("expected control-character actor token to be rejected, got %q", got)
	}
	nonASCII1 := sanitizeDispatchHeaderToken("user:佐藤@lab.example.jp")
	nonASCII2 := sanitizeDispatchHeaderToken("user:鈴木@lab.example.jp")
	if !strings.HasPrefix(nonASCII1, "sha256:") || nonASCII1 == nonASCII2 || nonASCII1 != sanitizeDispatchHeaderToken("user:佐藤@lab.example.jp") {
		t.Fatalf("expected stable distinct sha256 actor tokens for non-ASCII principals, got %q vs %q", nonASCII1, nonASCII2)
	}

	// 4. Policy guard prevents fallback resolution onto unrestricted remote workers when AllowUnrestricted=false,
	//    and dead-replica failover routes around unreachable replicas.
	policyReg := NewRegistry()
	policyReg.SetAllowUnrestricted(false)
	unresLive := false
	policyReg.probeClientOverride = func(u string) (WorkerInfoResponse, bool) {
		if !unresLive {
			return WorkerInfoResponse{}, false
		}
		return WorkerInfoResponse{
			OK:              true,
			ProtocolVersion: ProtocolVersion,
			WorkerActive:    true,
			WorkerSlots:     1,
			Environment: EnvironmentInfo{
				ID:              "lean4-full",
				Language:        "lean4",
				DisplayName:     "Lean 4",
				EngineMode:      "lean4-kernel",
				Extensions:      []string{".lean"},
				ExecutionPolicy: PolicyUnrestricted,
				Capabilities:    Capabilities{Diagnostics: true, Forest: true, Mutate: true},
			},
		}, true
	}
	policyReg.SetRemoteWorkerURLs("http://unres-only:8421")
	// Even if worker was unreachable during initial Resolve and comes up unrestricted right before HTTP call,
	// guarded RemotePoolAdapter must fail closed without dispatching `/v1/elaborate`.
	guardedAd, _, gErr := policyReg.Resolve(context.Background(), "", "Main.lean")
	if gErr != nil {
		t.Fatalf("unexpected error on initial unreachable resolve: %v", gErr)
	}
	unresLive = true
	if _, elabErr := guardedAd.Elaborate(context.Background(), DispatchContext{}, ElaborateInput{
		Filename: "Main.lean",
		Source:   "#eval 1\n",
	}); !errors.Is(elabErr, ErrEnvironmentNotFound) {
		t.Fatalf("expected guarded pool to block late-booting unrestricted worker with ErrEnvironmentNotFound, got %v", elabErr)
	}
	policyReg.InvalidateCache()
	if _, _, blockErr := policyReg.Resolve(context.Background(), "", "Main.lean"); !errors.Is(blockErr, ErrEnvironmentNotFound) {
		t.Fatalf("expected Resolve to fail closed when all .lean workers are unrestricted, got %v", blockErr)
	}

	// 5. Dead replica failover: if worker-0 fails connection, pool fails over to healthy worker-1.
	defaultWorkerHTTPClient.Transport = roundTripFunc(func(r *http.Request) (*http.Response, error) {
		if r.URL.Host == "dead-0:8421" {
			return nil, errors.New("connection refused")
		}
		rec := httptest.NewRecorder()
		handler1.ServeHTTP(rec, r)
		return rec.Result(), nil
	})
	failoverPool := NewRemotePoolAdapter([]string{"http://dead-0:8421", "http://worker-1:8421"}, env, nil)
	if _, foErr := failoverPool.Elaborate(context.Background(), DispatchContext{ActorKey: "user:failover"}, ElaborateInput{
		AffinityKey: "pin-to-0",
		Filename:    "Main.lean",
		Source:      "theorem t : True := trivial\n",
	}); foErr != nil {
		t.Fatalf("expected failover from dead replica to healthy replica, got %v", foErr)
	}

	// 6. Cache key injectivity across NUL/delimiter boundary tricks.
	k1 := BuildWorkspaceForestCacheKey("env1", "Main.lean", "src\x00Dep.lean=000000000000000000000000", nil)
	k2 := BuildWorkspaceForestCacheKey("env1", "Main.lean", "src", map[string]string{"Dep.lean": "x"})
	if k1 == k2 {
		t.Fatalf("expected distinct cache keys across NUL-injected source vs sibling map")
	}
}

func TestRegistryCanonicalVersionAndProfileOrdering(t *testing.T) {
	reg := NewRegistry()
	reg.probeClientOverride = func(u string) (WorkerInfoResponse, bool) {
		mk := func(id, lang, ver, mode, policy, ext string) (WorkerInfoResponse, bool) {
			return WorkerInfoResponse{
				OK:              true,
				ProtocolVersion: ProtocolVersion,
				WorkerActive:    true,
				WorkerSlots:     1,
				Environment: EnvironmentInfo{
					ID:              id,
					Language:        lang,
					DisplayName:     ver,
					EngineVersion:   ver,
					EngineMode:      mode,
					Extensions:      []string{ext},
					ExecutionPolicy: policy,
					Capabilities:    Capabilities{Diagnostics: true, Forest: true, Mutate: true},
				},
			}, true
		}
		switch u {
		case "http://w-436:8421":
			return mk("lean4-4.36.0-proof-only", "lean4", "Lean 4.36.0", "lean4-proof-only", PolicyProofOnly, ".lean")
		case "http://w-mathlib:8421":
			return mk("lean4-4.37.1-mathlib", "lean4", "Lean 4.37.1", "lean4-kernel", PolicyUnrestricted, ".lean")
		case "http://w-rocq:8421":
			return mk("rocq-9.0", "rocq", "Rocq 9.0", "rocq-kernel", PolicyUnrestricted, ".v")
		case "http://w-full:8421":
			return mk("lean4-4.37.1-full", "lean4", "Lean 4.37.1", "lean4-kernel", PolicyUnrestricted, ".lean")
		case "http://w-437:8421":
			return mk("lean4-4.37.1-proof-only", "lean4", "Lean 4.37.1", "lean4-proof-only", PolicyProofOnly, ".lean")
		default:
			return WorkerInfoResponse{}, false
		}
	}

	// Register in deliberately scrambled URL order without explicit SetDefaultEnvironmentID.
	reg.SetRemoteWorkerURLs("http://w-436:8421, http://w-mathlib:8421, http://w-rocq:8421, http://w-full:8421, http://w-437:8421")
	snap := reg.Snapshot(context.Background())

	wantOrder := []string{
		"lean4-4.37.1-proof-only",
		"lean4-4.37.1-full",
		"lean4-4.37.1-mathlib",
		"lean4-4.36.0-proof-only",
		"rocq-9.0",
	}
	if len(snap.Environments) != len(wantOrder) {
		t.Fatalf("expected %d environments, got %+v", len(wantOrder), snap.Environments)
	}
	for i, wantID := range wantOrder {
		if snap.Environments[i].ID != wantID {
			t.Fatalf("index %d: got %q, want %q (full=%+v)", i, snap.Environments[i].ID, wantID, snap.Environments)
		}
	}
	if snap.DefaultEnvID != "lean4-4.37.1-proof-only" {
		t.Fatalf("expected newest proof-only environment as default, got %q", snap.DefaultEnvID)
	}

	// Mixed-language workspace fallback: explicit Lean environmentId falls back to Rocq on `.v` files.
	_, resolvedRocq, err := reg.Resolve(context.Background(), "lean4-4.37.1-proof-only", "Demo.v")
	if err != nil || resolvedRocq.ID != "rocq-9.0" {
		t.Fatalf("expected mixed-language .v fallback to rocq-9.0, got env=%+v err=%v", resolvedRocq, err)
	}

	// Multi-digit version segments (e.g. `rocq10.1.0` > `9.0` and `4.100.0` > `4.37.1`) parse numerically.
	if segs := parseFirstNumericVersion("rocq10.1.0"); len(segs) != 3 || segs[0] != 10 || segs[1] != 1 || segs[2] != 0 {
		t.Fatalf("expected [10 1 0] for rocq10.1.0, got %v", segs)
	}
	if cmp := compareVersionSegmentsDesc(parseFirstNumericVersion("lean4-4.100.0"), parseFirstNumericVersion("lean4-4.37.1")); cmp >= 0 {
		t.Fatalf("expected 4.100.0 to sort before 4.37.1, got cmp=%d", cmp)
	}
}

func TestEnvironmentDisplayNameCanonicalContract(t *testing.T) {
	for _, valid := range []string{"Lean 4.37.1", "Lean 4", "Rocq 9.0", "Isabelle"} {
		if err := ValidateEnvironmentDisplayName(valid); err != nil {
			t.Fatalf("expected %q to be a valid base DisplayName, got %v", valid, err)
		}
	}
	for _, invalid := range []string{
		"",
		"Lean 4 (Proof-Only)",
		"Lean 4.37.1 (Mathlib)",
		"Lean 4 + Mathlib",
		"Lean 4.37.1 · Full",
		"Lean 4 Full",
		"Lean 4.36.0 (Std)",
		"Rocq (Source Only)",
		"Lean 4.36.0 (Offline)",
	} {
		if err := ValidateEnvironmentDisplayName(invalid); err == nil {
			t.Fatalf("expected non-canonical DisplayName %q to be rejected", invalid)
		}
	}

	for _, spec := range RegisteredLanguages() {
		stubEnv := NewStubAdapter(spec).Info(context.Background()).Environment
		if err := ValidateEnvironmentDisplayName(stubEnv.DisplayName); err != nil {
			t.Fatalf("StubAdapter(%s) emitted non-canonical DisplayName: %v", spec.ID, err)
		}
	}

	cases := []struct {
		env           EnvironmentInfo
		wantVariant   string
		wantQualified string
	}{
		{
			env: EnvironmentInfo{
				ID:              "lean4-4.37.1-proof-only",
				Language:        "lean4",
				DisplayName:     "Lean 4.37.1",
				ExecutionPolicy: PolicyProofOnly,
			},
			wantVariant:   "",
			wantQualified: "Lean 4.37.1",
		},
		{
			env: EnvironmentInfo{
				ID:              "lean4-4.37.1-full",
				Language:        "lean4",
				DisplayName:     "Lean 4.37.1",
				ExecutionPolicy: PolicyUnrestricted,
			},
			wantVariant:   "Full",
			wantQualified: "Lean 4.37.1 · Full",
		},
		{
			env: EnvironmentInfo{
				ID:              "lean4-4.37.1-mathlib",
				Language:        "lean4",
				DisplayName:     "Lean 4.37.1",
				ExecutionPolicy: PolicyUnrestricted,
			},
			wantVariant:   "Mathlib",
			wantQualified: "Lean 4.37.1 · Mathlib",
		},
		{
			env: EnvironmentInfo{
				ID:              "rocq-9.0",
				Language:        "rocq",
				DisplayName:     "Rocq 9.0",
				ExecutionPolicy: PolicyUnrestricted,
			},
			wantVariant:   "",
			wantQualified: "Rocq 9.0",
		},
		{
			env: EnvironmentInfo{
				ID:              "lean4_mathlib",
				Language:        "lean4",
				ExecutionPolicy: PolicyUnrestricted,
			},
			wantVariant:   "Mathlib",
			wantQualified: "Lean 4 · Mathlib",
		},
		{
			env: EnvironmentInfo{
				ID: "lean4-4.37.1-mathlib",
			},
			wantVariant:   "Mathlib",
			wantQualified: "lean4-4.37.1-mathlib",
		},
	}
	for _, tc := range cases {
		if got := tc.env.VariantLabel(); got != tc.wantVariant {
			t.Fatalf("%s VariantLabel() = %q, want %q", tc.env.ID, got, tc.wantVariant)
		}
		if got := tc.env.QualifiedDisplayName(); got != tc.wantQualified {
			t.Fatalf("%s QualifiedDisplayName() = %q, want %q", tc.env.ID, got, tc.wantQualified)
		}
	}
}
