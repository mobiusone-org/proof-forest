// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package prover

import "testing"

func TestParseLakeProjectMetadataAndSupportedToolchain(t *testing.T) {
	tomlCfg := `
name = "DemoPkg"
srcDir = "src"

[leanOptions]
autoImplicit = false
"pp.unicode.fun" = true
maxSynthPendingDepth = 3
`
	meta := ParseLakeProjectMetadata(tomlCfg, "")
	if meta.SrcDir != "src" {
		t.Fatalf("expected SrcDir='src', got %q", meta.SrcDir)
	}
	if len(meta.LeanOptions) != 3 {
		t.Fatalf("expected 3 parsed leanOptions, got %+v", meta.LeanOptions)
	}
	if meta.LeanOptions[0].Name != "autoImplicit" || meta.LeanOptions[0].BoolVal == nil || *meta.LeanOptions[0].BoolVal {
		t.Fatalf("expected autoImplicit=false, got %+v", meta.LeanOptions[0])
	}
	if meta.LeanOptions[1].Name != "pp.unicode.fun" || meta.LeanOptions[1].BoolVal == nil || !*meta.LeanOptions[1].BoolVal {
		t.Fatalf("expected pp.unicode.fun=true, got %+v", meta.LeanOptions[1])
	}
	if meta.LeanOptions[2].Name != "maxSynthPendingDepth" || meta.LeanOptions[2].NatVal == nil || *meta.LeanOptions[2].NatVal != 3 {
		t.Fatalf("expected maxSynthPendingDepth=3, got %+v", meta.LeanOptions[2])
	}

	inlineMeta := ParseLakeProjectMetadata(`leanOptions = { autoImplicit = false, "weak.relaxedAutoImplicit" = false }`, "")
	if len(inlineMeta.LeanOptions) != 2 || inlineMeta.LeanOptions[1].Name != "relaxedAutoImplicit" {
		t.Fatalf("expected inline table + weak. stripping, got %+v", inlineMeta.LeanOptions)
	}

	leanCfg := `
import Lake
open Lake DSL

package «MathDemo» where
  srcDir := "LeanSrc"
  leanOptions := #[
    ⟨` + "`autoImplicit" + `, false⟩,
    ⟨` + "`pp.unicode.fun" + `, true⟩
  ]
`
	dslMeta := ParseLakeProjectMetadata("", leanCfg)
	if dslMeta.SrcDir != "LeanSrc" || len(dslMeta.LeanOptions) != 2 {
		t.Fatalf("expected DSL srcDir='LeanSrc' and 2 leanOptions, got %+v", dslMeta)
	}

	if tag, ok, _ := CheckSupportedLeanToolchain("leanprover/lean4:v4.37.1"); !ok || tag != "4.37.1" {
		t.Fatalf("expected 4.37.1 supported, got tag=%q ok=%v", tag, ok)
	}
	if tag, ok, _ := CheckSupportedLeanToolchain("leanprover/lean4:v4.36.0-rc1"); !ok || tag != "4.36.0-rc1" {
		t.Fatalf("expected 4.36.0-rc1 supported, got tag=%q ok=%v", tag, ok)
	}
	if tag, ok, reason := CheckSupportedLeanToolchain("leanprover/lean4:v4.20.0"); ok || tag != "4.20.0" || reason == "" {
		t.Fatalf("expected 4.20.0 unsupported, got tag=%q ok=%v reason=%q", tag, ok, reason)
	}
	if _, ok, _ := CheckSupportedLeanToolchain("leanprover-community/lean:3.51.1"); ok {
		t.Fatalf("expected Lean 3 toolchain to be unsupported")
	}
}
