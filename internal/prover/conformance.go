// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package prover

import (
	"context"
	"errors"
	"strings"
	"testing"
)

// ConformanceFixture provides language-appropriate sample inputs for running the shared
// Worker API v1 conformance test suite against any `Adapter` (Lean 4, Rocq, Isabelle, mock, etc.).
type ConformanceFixture struct {
	ValidFilename   string
	ValidSource     string
	InvalidSource   string
	ImportFiles     map[string]string
	ImportMainFile  string
	ImportMainSrc   string
	MutateOpenSrc   string
	MutateOperation string
	MutateTactic    string
	MutateDeclKind  string
	MutateDeclName  string
	MutateGoal      string
}

// RunAdapterConformanceSuite verifies that an `Adapter` (in-process or over HTTP Worker API v1)
// obeys protocol version & capability reporting, elaboration invariants, 1-based line/column ranges,
// multi-file workspace imports, cancellation, and capability-gated mutation contracts.
func RunAdapterConformanceSuite(t *testing.T, ad Adapter, fx ConformanceFixture) {
	t.Helper()
	ctx := context.Background()

	// 1. Info & Capability consistency
	info := ad.Info(ctx)
	if info.ProtocolVersion != ProtocolVersion {
		t.Fatalf("expected ProtocolVersion=%q, got %q", ProtocolVersion, info.ProtocolVersion)
	}
	env := info.Environment
	if strings.TrimSpace(env.ID) == "" || strings.TrimSpace(env.Language) == "" || len(env.Extensions) == 0 {
		t.Fatalf("invalid EnvironmentInfo declaration: %+v", env)
	}
	if err := ValidateEnvironmentDisplayName(env.DisplayName); err != nil {
		t.Fatalf("invalid EnvironmentInfo.DisplayName: %v", err)
	}
	if env.ExecutionPolicy != PolicyProofOnly && env.ExecutionPolicy != PolicyUnrestricted {
		t.Fatalf("expected ExecutionPolicy %q or %q, got %q", PolicyProofOnly, PolicyUnrestricted, env.ExecutionPolicy)
	}
	if !info.OK {
		t.Fatalf("conformance suite requires healthy adapter (OK=true), got %+v", info)
	}

	// 2. Pre-canceled context returns promptly without running kernel work
	canceledCtx, cancel := context.WithCancel(ctx)
	cancel()
	if _, err := ad.Elaborate(canceledCtx, DispatchContext{}, ElaborateInput{
		Filename: fx.ValidFilename,
		Source:   fx.ValidSource,
	}); !errors.Is(err, context.Canceled) {
		t.Fatalf("expected context.Canceled on pre-canceled Elaborate, got %v", err)
	}

	// 3. Valid source elaboration
	if env.Capabilities.Diagnostics {
		fValid, err := ad.Elaborate(ctx, DispatchContext{WorkspaceID: "ws-conformance"}, ElaborateInput{
			AffinityKey: "ws-conformance",
			Filename:    fx.ValidFilename,
			Source:      fx.ValidSource,
		})
		if err != nil {
			t.Fatalf("Elaborate(ValidSource) failed: %v", err)
		}
		if fValid == nil || fValid.SourceHash == "" || fValid.Filename != fx.ValidFilename {
			t.Fatalf("incomplete ProofForest metadata: %+v", fValid)
		}
		for _, d := range fValid.Diagnostics {
			if d.Severity == "error" {
				t.Fatalf("unexpected error diagnostic on ValidSource: %+v", d)
			}
			if d.Line < 1 || d.Column < 1 {
				t.Fatalf("expected 1-based diagnostic coordinates, got %+v", d)
			}
		}
		if env.Capabilities.Forest {
			if len(fValid.Trees) == 0 {
				t.Fatalf("adapter declares capabilities.forest=true but returned 0 trees on ValidSource")
			}
			for _, tr := range fValid.Trees {
				if tr.ID == "" || tr.RootID == "" || len(tr.Nodes) == 0 {
					t.Fatalf("malformed DerivationTree: %+v", tr)
				}
			}
		}
	}

	// 4. Invalid source produces >=1 error diagnostic with 1-based coordinates
	if env.Capabilities.Diagnostics && fx.InvalidSource != "" {
		fInvalid, err := ad.Elaborate(ctx, DispatchContext{WorkspaceID: "ws-conformance"}, ElaborateInput{
			AffinityKey: "ws-conformance",
			Filename:    fx.ValidFilename,
			Source:      fx.InvalidSource,
		})
		if err != nil {
			t.Fatalf("Elaborate(InvalidSource) returned transport error instead of diagnostic forest: %v", err)
		}
		hasErr := false
		for _, d := range fInvalid.Diagnostics {
			if d.Severity == "error" {
				hasErr = true
				if d.Line < 1 || d.Column < 1 {
					t.Fatalf("diagnostic coordinates must be >=1, got %+v", d)
				}
			}
		}
		if !hasErr {
			t.Fatalf("expected error diagnostic on InvalidSource, got %+v", fInvalid.Diagnostics)
		}
	}

	// 5. Multi-file workspace resolution inside adapter
	if env.Capabilities.Diagnostics && len(fx.ImportFiles) > 0 && fx.ImportMainFile != "" {
		fImp, err := ad.Elaborate(ctx, DispatchContext{WorkspaceID: "ws-conformance"}, ElaborateInput{
			AffinityKey: "ws-conformance",
			Filename:    fx.ImportMainFile,
			Source:      fx.ImportMainSrc,
			Files:       fx.ImportFiles,
		})
		if err != nil {
			t.Fatalf("multi-file Elaborate failed: %v", err)
		}
		for _, d := range fImp.Diagnostics {
			if d.Severity == "error" {
				t.Fatalf("unexpected error diagnostic in multi-file workspace: %+v", d)
			}
		}
	}

	// 6. Capability-gated mutation contract & stale SourceHash detection
	if !env.Capabilities.Mutate {
		_, mErr := ad.Mutate(ctx, DispatchContext{}, MutateInput{
			Request: MutateRequest{
				Filename:  fx.ValidFilename,
				Source:    fx.ValidSource,
				Operation: "add_theorem",
			},
		})
		if !errors.Is(mErr, ErrMutateUnsupported) {
			t.Fatalf("adapter with capabilities.mutate=false must return ErrMutateUnsupported, got %v", mErr)
		}
		return
	}

	if fx.MutateOpenSrc != "" {
		// Stale sourceHash must fail with ErrStaleSourceHash
		_, staleErr := ad.Mutate(ctx, DispatchContext{WorkspaceID: "ws-conformance"}, MutateInput{
			AffinityKey: "ws-conformance",
			Request: MutateRequest{
				Filename:   fx.ValidFilename,
				Source:     fx.MutateOpenSrc,
				SourceHash: "00000000000000000000000000000000",
				Operation:  fx.MutateOperation,
				DeclKind:   fx.MutateDeclKind,
				DeclName:   fx.MutateDeclName,
				Goal:       fx.MutateGoal,
			},
		})
		if !errors.Is(staleErr, ErrStaleSourceHash) {
			t.Fatalf("expected ErrStaleSourceHash on mismatched sourceHash, got %v", staleErr)
		}

		cleanOpen := StripEmbeddedLayout(fx.ValidFilename, fx.MutateOpenSrc)
		fOpen, err := ad.Elaborate(ctx, DispatchContext{WorkspaceID: "ws-conformance"}, ElaborateInput{
			AffinityKey: "ws-conformance",
			Filename:    fx.ValidFilename,
			Source:      cleanOpen,
		})
		if err != nil {
			t.Fatalf("elaborate MutateOpenSrc: %v", err)
		}
		req := MutateRequest{
			Filename:   fx.ValidFilename,
			Source:     fOpen.Source,
			SourceHash: fOpen.SourceHash,
			Operation:  fx.MutateOperation,
			Tactic:     fx.MutateTactic,
			DeclKind:   fx.MutateDeclKind,
			DeclName:   fx.MutateDeclName,
			Goal:       fx.MutateGoal,
		}
		if len(fOpen.Trees) > 0 {
			req.NodeID = fOpen.Trees[0].RootID
		}
		mRes, mErr := ad.Mutate(ctx, DispatchContext{WorkspaceID: "ws-conformance"}, MutateInput{
			AffinityKey: "ws-conformance",
			Request:     req,
		})
		if mErr != nil {
			t.Fatalf("Mutate(%s) failed: %v", fx.MutateOperation, mErr)
		}
		if mRes == nil || mRes.Forest == nil || mRes.Forest.Source == fOpen.Source {
			t.Fatalf("expected Mutate to return updated source and forest, got %+v", mRes)
		}
	}
}
