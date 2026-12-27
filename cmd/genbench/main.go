// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package main

import (
	"context"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/mobiusone-org/proof-forest/internal/lean"
)

func main() {
	pipelines := flag.Int("pipelines", 16, "number of symbolic pipeline stage theorems in Section 4")
	out := flag.String("out", "examples/ScaleVerification.lean", "output .lean file path")
	flag.Parse()
	defer lean.ShutdownWorkerPool()

	src := generateScaleVerificationSource(*pipelines)
	modFilename := filepath.Base(*out)
	if modFilename == "" || modFilename == "." || modFilename == string(filepath.Separator) {
		modFilename = "ScaleVerification.lean"
	}
	forest, err := lean.ElaborateLeanSource(context.Background(), lean.DispatchContext{}, lean.DefaultWorkerDispatcher(), modFilename, src, nil)
	if err != nil {
		fmt.Fprintf(os.Stderr, "failed to elaborate %s: %v\n", *out, err)
		os.Exit(1)
	}
	errCount := 0
	for _, d := range forest.Diagnostics {
		if d.Severity == "error" {
			errCount++
			fmt.Fprintf(os.Stderr, "ERROR L%d:%d: %s\n", d.Line, d.Column, d.Message)
		}
	}
	if errCount > 0 {
		fmt.Fprintf(os.Stderr, "aborting write to %s due to %d kernel error(s)\n", *out, errCount)
		os.Exit(1)
	}
	if err := os.WriteFile(*out, []byte(src), 0o644); err != nil {
		fmt.Fprintf(os.Stderr, "failed to write %s: %v\n", *out, err)
		os.Exit(1)
	}
	fmt.Printf("Generated %s: %d theorems, %d derivation nodes (%d open), %d lemmaLinks, %d errors, parsed in %d µs\n",
		*out, forest.Stats.TotalTrees, forest.Stats.TotalNodes, forest.Stats.OpenGoals, len(forest.LemmaLinks), errCount, forest.ParseTimeUs)
}

func generateScaleVerificationSource(numPipelines int) string {
	if numPipelines <= 0 {
		numPipelines = 16
	}

	var b strings.Builder
	b.WriteString("-- SPDX-License-Identifier: Apache-2.0\n")
	b.WriteString("-- Copyright (C) 2026 MobiusOne.org and contributors\n\n")
	b.WriteString("-- Proof Forest Demo 05: Large-Scale Verification & Rendering Benchmark (~1,650+ Nodes)\n")
	b.WriteString("-- Kernel-verified formal verification certificates combining:\n")
	b.WriteString("--   1. Haken's Pigeonhole Principle (PHP_3^2, PHP_4^3 ternary cut-free fan & polynomial `have`-cut reduction)\n")
	b.WriteString("--   2. Knuth's 0–1 Principle on an optimal 4-wire sorting network (Shannon BDD expansion)\n")
	b.WriteString("--   3. Carry-Lookahead vs. Ripple-Carry Adder, Carry-Save Compressor, Gray & Hamming SEC BDDs\n")
	b.WriteString("--   4. Divide-and-conquer symbolic pipeline transition invariants\n")
	b.WriteString("-- Tip: Open `METRICS` (bottom-left), press `F` (Fit All) for LOD-0, and pan/zoom at 60–120 FPS!\n\n")

	// =========================================================================
	// Section 1: Pigeonhole Principle (Cut-Free Ternary Tree vs. Cut Reduction)
	// =========================================================================
	b.WriteString("-- ─── Section 1: Pigeonhole Principle Proof Complexity ─────────────────────\n\n")
	b.WriteString("inductive InHole2 (h₀ h₁ : Prop) : Prop where\n")
	b.WriteString("  | hole0 : h₀ → InHole2 h₀ h₁\n")
	b.WriteString("  | hole1 : h₁ → InHole2 h₀ h₁\n\n")

	b.WriteString("inductive InHole3 (h₀ h₁ h₂ : Prop) : Prop where\n")
	b.WriteString("  | hole0 : h₀ → InHole3 h₀ h₁ h₂\n")
	b.WriteString("  | hole1 : h₁ → InHole3 h₀ h₁ h₂\n")
	b.WriteString("  | hole2 : h₂ → InHole3 h₀ h₁ h₂\n\n")

	b.WriteString("inductive PigeonCollision (occ : Nat → Nat → Prop) : Prop where\n")
	b.WriteString("  | shared (p₁ p₂ hole : Nat) : occ p₁ hole → occ p₂ hole → PigeonCollision occ\n\n")

	// PHP_3^2 cut-free
	b.WriteString("theorem php_3_2_cut_free (occ : Nat → Nat → Prop)\n")
	b.WriteString("    (p₀ : InHole2 (occ 0 0) (occ 0 1))\n")
	b.WriteString("    (p₁ : InHole2 (occ 1 0) (occ 1 1))\n")
	b.WriteString("    (p₂ : InHole2 (occ 2 0) (occ 2 1)) :\n")
	b.WriteString("    PigeonCollision occ := by\n")
	emitPHP(&b, 1, 3, 2, nil)
	b.WriteString("\n")

	// PHP_4^3 cut-free (115+ node ternary Gentzen fan!)
	b.WriteString("theorem php_4_3_cut_free (occ : Nat → Nat → Prop)\n")
	b.WriteString("    (p₀ : InHole3 (occ 0 0) (occ 0 1) (occ 0 2))\n")
	b.WriteString("    (p₁ : InHole3 (occ 1 0) (occ 1 1) (occ 1 2))\n")
	b.WriteString("    (p₂ : InHole3 (occ 2 0) (occ 2 1) (occ 2 2))\n")
	b.WriteString("    (p₃ : InHole3 (occ 3 0) (occ 3 1) (occ 3 2)) :\n")
	b.WriteString("    PigeonCollision occ := by\n")
	emitPHP(&b, 1, 4, 3, nil)
	b.WriteString("\n")

	// PHP_4^3 with `have` hole-elimination cuts reducing directly to `php_3_2_cut_free`!
	b.WriteString("-- Polynomial `have`-cut reduction: eliminates Pigeon 3's hole to invoke `php_3_2_cut_free`\n")
	b.WriteString("theorem php_4_3_via_cut (occ : Nat → Nat → Prop)\n")
	b.WriteString("    (p₀ : InHole3 (occ 0 0) (occ 0 1) (occ 0 2))\n")
	b.WriteString("    (p₁ : InHole3 (occ 1 0) (occ 1 1) (occ 1 2))\n")
	b.WriteString("    (p₂ : InHole3 (occ 2 0) (occ 2 1) (occ 2 2))\n")
	b.WriteString("    (p₃ : InHole3 (occ 3 0) (occ 3 1) (occ 3 2)) :\n")
	b.WriteString("    PigeonCollision occ := by\n")
	emitPHPViaCut(&b)
	b.WriteString("\n")

	// =========================================================================
	// Section 2: Knuth's 0-1 Principle for Optimal 4-Wire Sorting Network
	// =========================================================================
	b.WriteString("-- ─── Section 2: Optimal 4-Wire Sorting Network (Knuth 0–1 Principle) ──────\n\n")
	b.WriteString("structure Wire4 where\n")
	b.WriteString("  w₀ : Bool\n")
	b.WriteString("  w₁ : Bool\n")
	b.WriteString("  w₂ : Bool\n")
	b.WriteString("  w₃ : Bool\n\n")

	b.WriteString("def sort4 (x₀ x₁ x₂ x₃ : Bool) : Wire4 :=\n")
	b.WriteString("  let a₀ := x₀ && x₁\n")
	b.WriteString("  let a₁ := x₀ || x₁\n")
	b.WriteString("  let a₂ := x₂ && x₃\n")
	b.WriteString("  let a₃ := x₂ || x₃\n")
	b.WriteString("  let b₀ := a₀ && a₂\n")
	b.WriteString("  let b₂ := a₀ || a₂\n")
	b.WriteString("  let b₁ := a₁ && a₃\n")
	b.WriteString("  let b₃ := a₁ || a₃\n")
	b.WriteString("  { w₀ := b₀, w₁ := b₁ && b₂, w₂ := b₁ || b₂, w₃ := b₃ }\n\n")

	b.WriteString("def BoolLe (a b : Bool) : Prop := (a = false) ∨ (b = true)\n\n")

	b.WriteString("def SortedWire4 (q : Wire4) : Prop :=\n")
	b.WriteString("  BoolLe q.w₀ q.w₁ ∧ BoolLe q.w₁ q.w₂ ∧ BoolLe q.w₂ q.w₃\n\n")

	b.WriteString("def popCount4 (x₀ x₁ x₂ x₃ : Bool) : Nat :=\n")
	b.WriteString("  (if x₀ then 1 else 0) + (if x₁ then 1 else 0) + (if x₂ then 1 else 0) + (if x₃ then 1 else 0)\n\n")

	b.WriteString("theorem sort4_sorted_01 (x₀ x₁ x₂ x₃ : Bool) : SortedWire4 (sort4 x₀ x₁ x₂ x₃) := by\n")
	emitSort4SortedBDD(&b, 1, []string{"x₀", "x₁", "x₂", "x₃"}, nil)
	b.WriteString("\n")

	b.WriteString("theorem sort4_idempotent_01 (x₀ x₁ x₂ x₃ : Bool) :\n")
	b.WriteString("    let q := sort4 x₀ x₁ x₂ x₃\n")
	b.WriteString("    sort4 q.w₀ q.w₁ q.w₂ q.w₃ = q := by\n")
	emitRflBDD(&b, 1, []string{"x₀", "x₁", "x₂", "x₃"})
	b.WriteString("\n")

	b.WriteString("theorem sort4_popcount_preserved (x₀ x₁ x₂ x₃ : Bool) :\n")
	b.WriteString("    let q := sort4 x₀ x₁ x₂ x₃\n")
	b.WriteString("    popCount4 q.w₀ q.w₁ q.w₂ q.w₃ = popCount4 x₀ x₁ x₂ x₃ := by\n")
	emitRflBDD(&b, 1, []string{"x₀", "x₁", "x₂", "x₃"})
	b.WriteString("\n")

	// =========================================================================
	// Section 3: Carry-Lookahead (CLA), Carry-Save (CSA), Gray & Hamming BDDs
	// =========================================================================
	b.WriteString("-- ─── Section 3: Hardware Datapath Shannon BDD Equivalence Suite ───────────\n\n")
	b.WriteString("def faSum (a b cin : Bool) : Bool := xor (xor a b) cin\n")
	b.WriteString("def faCarry (a b cin : Bool) : Bool := (a && b) || ((xor a b) && cin)\n\n")

	b.WriteString("def rcaCarry3 (a₀ b₀ a₁ b₁ a₂ b₂ cin : Bool) : Bool :=\n")
	b.WriteString("  let c₁ := faCarry a₀ b₀ cin\n")
	b.WriteString("  let c₂ := faCarry a₁ b₁ c₁\n")
	b.WriteString("  faCarry a₂ b₂ c₂\n\n")

	b.WriteString("def claCarry3 (a₀ b₀ a₁ b₁ a₂ b₂ cin : Bool) : Bool :=\n")
	b.WriteString("  let p₀ := xor a₀ b₀; let g₀ := a₀ && b₀\n")
	b.WriteString("  let p₁ := xor a₁ b₁; let g₁ := a₁ && b₁\n")
	b.WriteString("  let p₂ := xor a₂ b₂; let g₂ := a₂ && b₂\n")
	b.WriteString("  g₂ || (p₂ && g₁) || (p₂ && p₁ && g₀) || (p₂ && p₁ && p₀ && cin)\n\n")

	b.WriteString("theorem cla2_eq_rca2 (a₀ b₀ a₁ b₁ cin : Bool) :\n")
	b.WriteString("    let p₀ := xor a₀ b₀; let g₀ := a₀ && b₀\n")
	b.WriteString("    let p₁ := xor a₁ b₁; let g₁ := a₁ && b₁\n")
	b.WriteString("    (g₁ || (p₁ && g₀) || (p₁ && p₀ && cin)) = faCarry a₁ b₁ (faCarry a₀ b₀ cin) := by\n")
	emitRflBDD(&b, 1, []string{"a₀", "b₀", "a₁", "b₁", "cin"})
	b.WriteString("\n")

	b.WriteString("theorem cla3_eq_rca3_zero (a₀ b₀ a₁ b₁ a₂ b₂ : Bool) :\n")
	b.WriteString("    claCarry3 a₀ b₀ a₁ b₁ a₂ b₂ false = rcaCarry3 a₀ b₀ a₁ b₁ a₂ b₂ false := by\n")
	emitRflBDD(&b, 1, []string{"a₀", "b₀", "a₁", "b₁", "a₂", "b₂"})
	b.WriteString("\n")

	b.WriteString("theorem cla3_eq_rca3_one (a₀ b₀ a₁ b₁ a₂ b₂ : Bool) :\n")
	b.WriteString("    claCarry3 a₀ b₀ a₁ b₁ a₂ b₂ true = rcaCarry3 a₀ b₀ a₁ b₁ a₂ b₂ true := by\n")
	emitRflBDD(&b, 1, []string{"a₀", "b₀", "a₁", "b₁", "a₂", "b₂"})
	b.WriteString("\n")

	// Wallace-tree 3-to-2 Carry-Save Compressor equivalence against cascaded ripple addition
	b.WriteString("theorem csa_3to2_compressor_bdd (x₀ x₁ y₀ y₁ z₀ z₁ : Bool) :\n")
	b.WriteString("    let s₀ := faSum x₀ y₀ z₀; let c₁ := faCarry x₀ y₀ z₀\n")
	b.WriteString("    let s₁ := faSum x₁ y₁ z₁\n")
	b.WriteString("    let csaOut₁ := faSum s₁ c₁ false\n")
	b.WriteString("    let xy₀ := faSum x₀ y₀ false; let xyc₁ := faCarry x₀ y₀ false\n")
	b.WriteString("    let xy₁ := faSum x₁ y₁ xyc₁\n")
	b.WriteString("    let rcac₁ := faCarry xy₀ z₀ false\n")
	b.WriteString("    let rcaOut₁ := faSum xy₁ z₁ rcac₁\n")
	b.WriteString("    (s₀, csaOut₁) = (faSum xy₀ z₀ false, rcaOut₁) := by\n")
	emitRflBDD(&b, 1, []string{"x₀", "x₁", "y₀", "y₁", "z₀", "z₁"})
	b.WriteString("\n")

	b.WriteString("def grayEncode5 (b₀ b₁ b₂ b₃ b₄ : Bool) : Bool × Bool × Bool × Bool × Bool :=\n")
	b.WriteString("  (b₄, xor b₄ b₃, xor b₃ b₂, xor b₂ b₁, xor b₁ b₀)\n\n")

	b.WriteString("def grayDecode5 (g : Bool × Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool × Bool :=\n")
	b.WriteString("  let b₄ := g.1\n")
	b.WriteString("  let b₃ := xor b₄ g.2.1\n")
	b.WriteString("  let b₂ := xor b₃ g.2.2.1\n")
	b.WriteString("  let b₁ := xor b₂ g.2.2.2.1\n")
	b.WriteString("  let b₀ := xor b₁ g.2.2.2.2\n")
	b.WriteString("  (b₀, b₁, b₂, b₃, b₄)\n\n")

	b.WriteString("theorem gray5_roundtrip_bdd (b₀ b₁ b₂ b₃ b₄ : Bool) :\n")
	b.WriteString("    grayDecode5 (grayEncode5 b₀ b₁ b₂ b₃ b₄) = (b₀, b₁, b₂, b₃, b₄) := by\n")
	emitRflBDD(&b, 1, []string{"b₀", "b₁", "b₂", "b₃", "b₄"})
	b.WriteString("\n")

	b.WriteString("def hammingCheck (d₀ d₁ d₂ d₃ : Bool) : Bool × Bool × Bool :=\n")
	b.WriteString("  (xor (xor d₀ d₁) d₃, xor (xor d₀ d₂) d₃, xor (xor d₁ d₂) d₃)\n\n")

	b.WriteString("theorem hamming74_zero_syndrome (d₀ d₁ d₂ d₃ : Bool) :\n")
	b.WriteString("    let p := hammingCheck d₀ d₁ d₂ d₃\n")
	b.WriteString("    (xor p.1 (xor (xor d₀ d₁) d₃), xor p.2.1 (xor (xor d₀ d₂) d₃), xor p.2.2 (xor (xor d₁ d₂) d₃)) =\n")
	b.WriteString("    (false, false, false) := by\n")
	emitRflBDD(&b, 1, []string{"d₀", "d₁", "d₂", "d₃"})
	b.WriteString("\n")

	b.WriteString("theorem barrel6_rot_inverse (x₀ x₁ x₂ x₃ x₄ x₅ : Bool) :\n")
	b.WriteString("    let r₂ := (x₂, x₃, x₄, x₅, x₀, x₁)\n")
	b.WriteString("    (r₂.2.2.2.2.1, r₂.2.2.2.2.2, r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2.1) = (x₀, x₁, x₂, x₃, x₄, x₅) := by\n")
	emitRflBDD(&b, 1, []string{"x₀", "x₁", "x₂", "x₃", "x₄", "x₅"})
	b.WriteString("\n")

	// =========================================================================
	// Section 4: Divide-and-Conquer Symbolic Pipeline Invariant Forest
	// =========================================================================
	b.WriteString("-- ─── Section 4: Divide-and-Conquer Symbolic Pipeline Invariants ───────────\n\n")
	for t := 1; t <= numPipelines; t++ {
		thmName := fmt.Sprintf("pipeline_invariant_%02d", t)
		b.WriteString(fmt.Sprintf(
			"theorem %s (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)\n"+
				"    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)\n"+
				"    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :\n"+
				"    S₀ → S₈ := by\n",
			thmName,
		))
		b.WriteString("  intro h₀\n")
		leaveOpen := (t == numPipelines)
		emitPipelineDivideConquer(&b, 1, 0, 8, "h₀", leaveOpen)
		b.WriteString("\n")
	}

	return b.String()
}

type holeAssign struct {
	pigeon int
	hole   int
	hyp    string
}

func emitPHP(b *strings.Builder, indentLevel, numPigeons, numHoles int, placed []holeAssign) {
	pad := strings.Repeat("  ", indentLevel)
	pIdx := len(placed)
	pVar := fmt.Sprintf("p%s", subDigit(pIdx))

	b.WriteString(fmt.Sprintf("%scases %s with\n", pad, pVar))
	for hole := 0; hole < numHoles; hole++ {
		hyp := fmt.Sprintf("h_%d_%d", pIdx, hole)
		b.WriteString(fmt.Sprintf("%s| hole%d %s =>\n", pad, hole, hyp))

		collidedIdx := -1
		var prevHyp string
		for _, prev := range placed {
			if prev.hole == hole {
				collidedIdx = prev.pigeon
				prevHyp = prev.hyp
				break
			}
		}

		innerPad := pad + "  "
		if collidedIdx >= 0 {
			b.WriteString(fmt.Sprintf("%sapply PigeonCollision.shared %d %d %d\n", innerPad, collidedIdx, pIdx, hole))
			b.WriteString(fmt.Sprintf("%s· exact %s\n", innerPad, prevHyp))
			b.WriteString(fmt.Sprintf("%s· exact %s\n", innerPad, hyp))
		} else if pIdx+1 < numPigeons {
			next := append(append([]holeAssign{}, placed...), holeAssign{pigeon: pIdx, hole: hole, hyp: hyp})
			emitPHP(b, indentLevel+1, numPigeons, numHoles, next)
		}
	}
}

func emitPHPViaCut(b *strings.Builder) {
	// Eliminate Pigeon 3's hole `elimHole` so the remaining two holes `{a, b}` map onto `php_3_2_cut_free`!
	b.WriteString("  cases p₃ with\n")
	remHoles := [3][2]int{{1, 2}, {0, 2}, {0, 1}}
	for elimHole := 0; elimHole < 3; elimHole++ {
		a, c := remHoles[elimHole][0], remHoles[elimHole][1]
		h3 := fmt.Sprintf("h_3_%d", elimHole)
		b.WriteString(fmt.Sprintf("  | hole%d %s =>\n", elimHole, h3))
		curPad := "    "
		for p := 0; p < 3; p++ {
			rName := fmt.Sprintf("r%d", p)
			qName := fmt.Sprintf("q%d", p)
			b.WriteString(fmt.Sprintf("%shave %s : PigeonCollision occ ∨ InHole2 (occ %d %d) (occ %d %d) := by\n",
				curPad, rName, p, a, p, c))
			b.WriteString(fmt.Sprintf("%s  cases p%s with\n", curPad, subDigit(p)))
			for h := 0; h < 3; h++ {
				hp := fmt.Sprintf("h_%d_%d", p, h)
				b.WriteString(fmt.Sprintf("%s  | hole%d %s =>\n", curPad, h, hp))
				if h == elimHole {
					b.WriteString(fmt.Sprintf("%s    left\n", curPad))
					b.WriteString(fmt.Sprintf("%s    exact PigeonCollision.shared %d 3 %d %s %s\n", curPad, p, elimHole, hp, h3))
				} else if h == a {
					b.WriteString(fmt.Sprintf("%s    right\n", curPad))
					b.WriteString(fmt.Sprintf("%s    exact InHole2.hole0 %s\n", curPad, hp))
				} else {
					b.WriteString(fmt.Sprintf("%s    right\n", curPad))
					b.WriteString(fmt.Sprintf("%s    exact InHole2.hole1 %s\n", curPad, hp))
				}
			}
			b.WriteString(fmt.Sprintf("%scases %s with\n", curPad, rName))
			b.WriteString(fmt.Sprintf("%s| inl hcol => exact hcol\n", curPad))
			b.WriteString(fmt.Sprintf("%s| inr %s =>\n", curPad, qName))
			curPad += "  "
		}
		// Map the two remaining holes `{a, c}` to virtual 2-hole relation `occ' i k`
		b.WriteString(fmt.Sprintf("%shave h_reduced : PigeonCollision (fun i k => if k = 0 then occ i %d else occ i %d) := by\n", curPad, a, c))
		b.WriteString(fmt.Sprintf("%s  exact php_3_2_cut_free (fun i k => if k = 0 then occ i %d else occ i %d) q0 q1 q2\n", curPad, a, c))
		b.WriteString(fmt.Sprintf("%scases h_reduced with\n", curPad))
		b.WriteString(fmt.Sprintf("%s| shared i j k hik hjk =>\n", curPad))
		b.WriteString(fmt.Sprintf("%s  cases k with\n", curPad))
		b.WriteString(fmt.Sprintf("%s  | zero => exact PigeonCollision.shared i j %d hik hjk\n", curPad, a))
		b.WriteString(fmt.Sprintf("%s  | succ k' => exact PigeonCollision.shared i j %d hik hjk\n", curPad, c))
	}
}

func evalSort4(vals []bool) [4]bool {
	x0, x1, x2, x3 := vals[0], vals[1], vals[2], vals[3]
	a0 := x0 && x1
	a1 := x0 || x1
	a2 := x2 && x3
	a3 := x2 || x3
	b0 := a0 && a2
	b2 := a0 || a2
	b1 := a1 && a3
	b3 := a1 || a3
	return [4]bool{b0, b1 && b2, b1 || b2, b3}
}

func emitSort4SortedBDD(b *strings.Builder, indentLevel int, vars []string, vals []bool) {
	pad := strings.Repeat("  ", indentLevel)
	if len(vals) < len(vars) {
		v := vars[len(vals)]
		b.WriteString(fmt.Sprintf("%scases %s with\n", pad, v))
		b.WriteString(fmt.Sprintf("%s| false =>\n", pad))
		emitSort4SortedBDD(b, indentLevel+1, vars, append(append([]bool{}, vals...), false))
		b.WriteString(fmt.Sprintf("%s| true =>\n", pad))
		emitSort4SortedBDD(b, indentLevel+1, vars, append(append([]bool{}, vals...), true))
		return
	}

	out := evalSort4(vals)
	b.WriteString(pad + "constructor\n")
	b.WriteString(pad + "· ")
	if !out[0] {
		b.WriteString("left\n" + pad + "  rfl\n")
	} else {
		b.WriteString("right\n" + pad + "  rfl\n")
	}
	b.WriteString(pad + "· constructor\n")
	b.WriteString(pad + "  · ")
	if !out[1] {
		b.WriteString("left\n" + pad + "    rfl\n")
	} else {
		b.WriteString("right\n" + pad + "    rfl\n")
	}
	b.WriteString(pad + "  · ")
	if !out[2] {
		b.WriteString("left\n" + pad + "    rfl\n")
	} else {
		b.WriteString("right\n" + pad + "    rfl\n")
	}
}

func emitRflBDD(b *strings.Builder, indentLevel int, vars []string) {
	pad := strings.Repeat("  ", indentLevel)
	if len(vars) == 0 {
		b.WriteString(pad + "rfl\n")
		return
	}
	v := vars[0]
	b.WriteString(fmt.Sprintf("%scases %s with\n", pad, v))
	b.WriteString(fmt.Sprintf("%s| false =>\n", pad))
	emitRflBDD(b, indentLevel+1, vars[1:])
	b.WriteString(fmt.Sprintf("%s| true =>\n", pad))
	emitRflBDD(b, indentLevel+1, vars[1:])
}

func emitPipelineDivideConquer(b *strings.Builder, indentLevel, fromIdx, toIdx int, curHyp string, allowOpen bool) {
	pad := strings.Repeat("  ", indentLevel)
	if toIdx <= fromIdx+1 {
		if allowOpen {
			b.WriteString(pad + "-- Open frontier at scale: click `App (step₇)` on the canvas!\n")
			b.WriteString(pad + "sorry\n")
			return
		}
		b.WriteString(fmt.Sprintf("%sapply step%s\n", pad, subDigit(fromIdx)))
		b.WriteString(fmt.Sprintf("%sexact %s\n", pad, curHyp))
		return
	}

	midIdx := (fromIdx + toIdx) / 2
	hypName := fmt.Sprintf("h_%d_%d", fromIdx, midIdx)
	b.WriteString(fmt.Sprintf("%shave %s : S%s := by\n", pad, hypName, subDigit(midIdx)))
	emitPipelineDivideConquer(b, indentLevel+1, fromIdx, midIdx, curHyp, false)
	emitPipelineDivideConquer(b, indentLevel, midIdx, toIdx, hypName, allowOpen)
}

func subDigit(n int) string {
	subs := []string{"₀", "₁", "₂", "₃", "₄", "₅", "₆", "₇", "₈", "₉"}
	if n >= 0 && n < len(subs) {
		return subs[n]
	}
	return fmt.Sprintf("%d", n)
}
