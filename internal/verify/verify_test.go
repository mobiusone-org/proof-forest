// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package verify

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

func TestUnsupportedToolchainExitsGracefullyWithStructuredReport(t *testing.T) {
	projDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(projDir, "lean-toolchain"), []byte("leanprover/lean4:v4.20.0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(projDir, "lakefile.toml"), []byte("name = \"OldProj\"\nsrcDir = \"src\"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(projDir, "src"), 0o755); err != nil {
		t.Fatal(err)
	}
	cleanSrc := "theorem old_thm : True := trivial\n"
	if err := os.WriteFile(filepath.Join(projDir, "src", "Main.lean"), []byte(cleanSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	outJSON := filepath.Join(t.TempDir(), "report.json")
	var stdout, stderr bytes.Buffer
	code := RunCLI(context.Background(), []string{
		"-json",
		"-out", outJSON,
		"-repo", "org/old-proj",
		"-commit", "0123456789abcdef0123456789abcdef01234567",
		projDir,
	}, &stdout, &stderr)
	if code != ExitUnsupportedToolchain {
		t.Fatalf("expected ExitUnsupportedToolchain (%d), got %d (stderr=%s)", ExitUnsupportedToolchain, code, stderr.String())
	}

	var rep Report
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("decode JSON stdout: %v (%s)", err, stdout.String())
	}
	if rep.Status != StatusUnsupportedToolchain || rep.LeanToolchain != "leanprover/lean4:v4.20.0" {
		t.Fatalf("unexpected unsupported_toolchain report: %+v", rep)
	}
	wantDigest := prover.ComputeSourceMapFilesDigest(map[string]string{"Main.lean": cleanSrc})
	if rep.FilesDigest != wantDigest {
		t.Fatalf("expected srcDir-normalized FilesDigest %s, got %s", wantDigest, rep.FilesDigest)
	}
	if _, err := os.Stat(outJSON); err != nil {
		t.Fatalf("expected -out report JSON written even on unsupported_toolchain: %v", err)
	}
}

func TestHeadlessVerifyLakeOptionsGatesAndBundleArtifacts(t *testing.T) {
	if resolveToolchainBinary("LEAN_BIN", "lean") == "" {
		t.Skip("local Lean 4 toolchain not available; skipping real kernel verify CLI test")
	}
	// Quick probe whether elan/lean can execute in the current sandbox environment.
	if probeOut, err := resolveAndProbeLean(t); err != nil {
		t.Skipf("local Lean binary cannot execute in current environment (%v: %s); skipping", err, probeOut)
	}

	projDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(projDir, "lean-toolchain"), []byte("leanprover/lean4:v4.37.1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	lakeToml := "name = \"VerifyDemo\"\nsrcDir = \"src\"\n\n[leanOptions]\nautoImplicit = false\n"
	if err := os.WriteFile(filepath.Join(projDir, "lakefile.toml"), []byte(lakeToml), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(projDir, "src", "VerifyDemo"), 0o755); err != nil {
		t.Fatal(err)
	}

	defsSrc := strings.Join([]string{
		"namespace VerifyDemo",
		"def CustomClaim : Prop := True",
		"axiom custom_oracle : CustomClaim",
		"theorem clean_base (P : Prop) (hp : P) : P := hp",
		"theorem base_sorry (Q : Prop) : Q := by",
		"  sorry",
		"end VerifyDemo",
		"",
	}, "\n")
	mainSrc := strings.Join([]string{
		"import VerifyDemo.Defs",
		"namespace VerifyDemo",
		"theorem thm_verified (A : Prop) (ha : A) : A := clean_base A ha",
		"theorem thm_axiomatic : CustomClaim := custom_oracle",
		"theorem thm_trans_sorry (B : Prop) : B := base_sorry B",
		"end VerifyDemo",
		"",
	}, "\n")

	if err := os.WriteFile(filepath.Join(projDir, "src", "VerifyDemo", "Defs.lean"), []byte(defsSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(projDir, "src", "VerifyDemo", "Main.lean"), []byte(mainSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	// 1. Default run without gates passes (0 kernel errors) while reporting overall verdict="incomplete",
	//    exact counts (2 verified, 1 axiomatic, 2 incomplete), and writing directory bundle artifacts.
	bundleDir := filepath.Join(t.TempDir(), "bundle-out")
	var out1, err1 bytes.Buffer
	code1 := RunCLI(context.Background(), []string{
		"-out", bundleDir,
		"-repo", "org/verify-demo",
		"-commit", "abcdef0123456789abcdef0123456789abcdef01",
		projDir,
	}, &out1, &err1)
	if code1 != ExitOK {
		t.Fatalf("expected ExitOK without sorry/axiom failure gates, got %d (stderr=%s, stdout=%s)", code1, err1.String(), out1.String())
	}

	manifestBytes, err := os.ReadFile(filepath.Join(bundleDir, "manifest.json"))
	if err != nil {
		t.Fatalf("read manifest.json: %v", err)
	}
	var manifest Report
	if err := json.Unmarshal(manifestBytes, &manifest); err != nil {
		t.Fatalf("decode manifest.json: %v", err)
	}
	if manifest.Status != StatusPassed || manifest.Verdict != "incomplete" {
		t.Fatalf("expected status=passed verdict=incomplete, got %+v", manifest)
	}
	if manifest.Summary.TotalFiles != 2 ||
		manifest.Summary.TotalDeclarations != 5 ||
		manifest.Summary.VerifiedCount != 2 ||
		manifest.Summary.AxiomaticCount != 1 ||
		manifest.Summary.IncompleteCount != 2 ||
		manifest.Summary.ErrorDeclCount != 0 {
		t.Fatalf("unexpected declaration summary counts: %+v", manifest.Summary)
	}
	if len(manifest.Summary.DistinctUsedAxioms) != 1 || manifest.Summary.DistinctUsedAxioms[0] != "VerifyDemo.custom_oracle" {
		t.Fatalf("expected DistinctUsedAxioms=[VerifyDemo.custom_oracle], got %+v", manifest.Summary.DistinctUsedAxioms)
	}
	wantDigest := prover.ComputeSourceMapFilesDigest(map[string]string{
		"VerifyDemo/Defs.lean": defsSrc,
		"VerifyDemo/Main.lean": mainSrc,
	})
	if manifest.FilesDigest != wantDigest {
		t.Fatalf("manifest FilesDigest=%s, want %s", manifest.FilesDigest, wantDigest)
	}
	for _, f := range manifest.Files {
		if f.ForestFile == "" {
			t.Fatalf("expected ForestFile populated in directory bundle manifest for %s", f.Path)
		}
		if _, sErr := os.Stat(filepath.Join(bundleDir, filepath.FromSlash(f.ForestFile))); sErr != nil {
			t.Fatalf("missing forest artifact %s: %v", f.ForestFile, sErr)
		}
	}

	// 2. `-fail-on-sorry` fails with ExitFailed (1).
	var out2, err2 bytes.Buffer
	if code2 := RunCLI(context.Background(), []string{"-fail-on-sorry", projDir}, &out2, &err2); code2 != ExitFailed {
		t.Fatalf("expected ExitFailed with -fail-on-sorry, got %d", code2)
	}

	// 3. `-fail-on-custom-axioms` fails unless `-allow-axioms VerifyDemo.custom_oracle` is passed.
	var out3, err3 bytes.Buffer
	if code3 := RunCLI(context.Background(), []string{"-fail-on-custom-axioms", projDir}, &out3, &err3); code3 != ExitFailed {
		t.Fatalf("expected ExitFailed with -fail-on-custom-axioms, got %d", code3)
	}
	var out4, err4 bytes.Buffer
	if code4 := RunCLI(context.Background(), []string{
		"-fail-on-custom-axioms",
		"-allow-axioms", "VerifyDemo.custom_oracle",
		projDir,
	}, &out4, &err4); code4 != ExitOK {
		t.Fatalf("expected ExitOK when custom axiom is allowlisted, got %d (%s)", code4, out4.String())
	}

	// 4. `autoImplicit = false` from `lakefile.toml` rejects unbound implicit identifiers with ExitFailed (1)!
	badAutoSrc := mainSrc + "\ntheorem bad_auto : unboundIdent = unboundIdent := rfl\n"
	if err := os.WriteFile(filepath.Join(projDir, "src", "VerifyDemo", "Main.lean"), []byte(badAutoSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	var out5, err5 bytes.Buffer
	if code5 := RunCLI(context.Background(), []string{"-json", projDir}, &out5, &err5); code5 != ExitFailed {
		t.Fatalf("expected ExitFailed when autoImplicit=false rejects unbound identifier, got %d (%s)", code5, out5.String())
	}
}

func resolveAndProbeLean(t *testing.T) (string, error) {
	t.Helper()
	leanBin := resolveToolchainBinary("LEAN_BIN", "lean")
	if leanBin == "" {
		return "", os.ErrNotExist
	}
	probeFile := filepath.Join(t.TempDir(), "Probe.lean")
	if err := os.WriteFile(probeFile, []byte("theorem probe_ok : True := True.intro\n"), 0o644); err != nil {
		return "", err
	}
	rep, _, err := Run(context.Background(), Options{
		ProjectDir:     probeFile,
		IncludeForests: true,
	})
	if err != nil {
		return "", err
	}
	if rep.Summary.FilesWithErrors > 0 {
		b, _ := json.Marshal(rep)
		t.Fatalf("unexpected probe error on real Lean binary: %s", string(b))
	}
	return rep.LeanVersion, nil
}
