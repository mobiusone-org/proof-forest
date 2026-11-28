package main

import (
	"flag"
	"fmt"
	"os"
	"prfrst/internal/lean"
)

func main() {
	theorems := flag.Int("theorems", 40, "number of benchmark theorems to generate (~36 derivation nodes each)")
	out := flag.String("out", "examples/StressBenchmark.lean", "output .lean file path")
	flag.Parse()

	src := lean.GenerateBenchmarkLeanSource(*theorems)
	if err := os.WriteFile(*out, []byte(src), 0o644); err != nil {
		fmt.Fprintf(os.Stderr, "failed to write %s: %v\n", *out, err)
		os.Exit(1)
	}
	forest := lean.ElaborateLeanSource(*out, src, nil)
	fmt.Printf("Generated %s: %d theorems, %d derivation nodes, parsed in %d µs\n",
		*out, forest.Stats.TotalTrees, forest.Stats.TotalNodes, forest.ParseTimeUs)
}
