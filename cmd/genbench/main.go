package main

import (
	"flag"
	"fmt"
	"os"
	"prfrst/internal/lean"
	"strings"
)

func main() {
	theorems := flag.Int("theorems", 40, "number of benchmark theorems to generate (~36 derivation nodes each)")
	out := flag.String("out", "examples/StressBenchmark.lean", "output .lean file path")
	flag.Parse()

	src := generateBenchmarkLeanSource(*theorems)
	if err := os.WriteFile(*out, []byte(src), 0o644); err != nil {
		fmt.Fprintf(os.Stderr, "failed to write %s: %v\n", *out, err)
		os.Exit(1)
	}
	forest := lean.ElaborateLeanSource(*out, src)
	fmt.Printf("Generated %s: %d theorems, %d derivation nodes, parsed in %d µs\n",
		*out, forest.Stats.TotalTrees, forest.Stats.TotalNodes, forest.ParseTimeUs)
}

func generateBenchmarkLeanSource(numTheorems int) string {
	if numTheorems <= 0 {
		numTheorems = 40
	}

	var b strings.Builder
	b.WriteString("-- PRFRST Benchmark Suite: Auto-generated Valid Lean 4 Proof Forest (~1,400 derivation nodes)\n")
	b.WriteString("-- Loaded through the standard .lean InfoTree elaborator pipeline.\n")
	b.WriteString("-- You can inspect any node, edit tactics below, and press Cmd/Ctrl+Enter to re-elaborate.\n\n")

	b.WriteString("theorem chain_relay (A B C : Prop) (hab : A → B) (hbc : B → C) (ha : A) : C := by\n")
	b.WriteString("  apply hbc\n")
	b.WriteString("  apply hab\n")
	b.WriteString("  exact ha\n\n")

	for t := 1; t <= numTheorems; t++ {
		thmName := fmt.Sprintf("sector_derivation_%02d", t)
		b.WriteString(fmt.Sprintf(
			"theorem %s (P₀ P₁ P₂ P₃ P₄ : Prop) (f₀ : P₀ → P₁) (f₁ : P₁ → P₂) (f₂ : P₂ → P₃) (f₃ : P₃ → P₄) : P₀ → P₄ := by\n",
			thmName,
		))
		b.WriteString("  intro h₀\n")
		leaveOpen := (t%9 == 0)
		emitBalancedHave(&b, 1, 4, 0, 4, "h₀", leaveOpen)
		b.WriteString("\n")
	}

	return b.String()
}

func emitBalancedHave(b *strings.Builder, indentLevel, splitDepth, fromIdx, toIdx int, curHyp string, allowOpen bool) {
	pad := strings.Repeat("  ", indentLevel)
	if splitDepth <= 0 {
		if allowOpen {
			b.WriteString(pad + "sorry\n")
			return
		}
		stepIdx := fromIdx % 4
		if toIdx == fromIdx+1 {
			b.WriteString(fmt.Sprintf("%sapply f%s\n", pad, subDigit(stepIdx)))
			b.WriteString(fmt.Sprintf("%sexact %s\n", pad, curHyp))
			return
		}
		b.WriteString(fmt.Sprintf("%sexact %s\n", pad, curHyp))
		return
	}

	midIdx := (fromIdx + toIdx) / 2
	if midIdx == fromIdx && toIdx > fromIdx {
		midIdx = fromIdx + 1
	}
	if midIdx > 4 {
		midIdx = 4
	}

	hypName := fmt.Sprintf("s%d_%d", splitDepth, midIdx)
	b.WriteString(fmt.Sprintf("%shave %s : P%s := by\n", pad, hypName, subDigit(midIdx)))
	emitBalancedHave(b, indentLevel+1, splitDepth-1, fromIdx, midIdx, curHyp, false)
	emitBalancedHave(b, indentLevel, splitDepth-1, midIdx, toIdx, hypName, allowOpen)
}

func subDigit(n int) string {
	subs := []string{"₀", "₁", "₂", "₃", "₄"}
	if n >= 0 && n < len(subs) {
		return subs[n]
	}
	return fmt.Sprintf("%d", n)
}
