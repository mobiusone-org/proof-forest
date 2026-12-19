package prover

import (
	"context"
	"errors"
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
					DisplayName:     "Lean 4.36.0 (Std)",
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
					DisplayName:     "Lean 4.36.0 (Mathlib)",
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
			DisplayName:     "Rocq Mock (Tier 1)",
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
