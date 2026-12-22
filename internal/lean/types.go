package lean

import (
	"fmt"
	"strings"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

const (
	DefaultLeanFilename   = prover.DefaultLeanFilename
	LeanModeProofOnly     = prover.PolicyProofOnly
	LeanModeFull          = "full"
	MaxWorkerRequestBytes = prover.MaxWorkerRequestBytes
)

// NormalizeLeanMode validates and normalizes a Lean worker execution mode ("proof-only" | "full").
func NormalizeLeanMode(raw string) (string, error) {
	trimmed := strings.ToLower(strings.TrimSpace(raw))
	switch trimmed {
	case "", LeanModeProofOnly:
		return LeanModeProofOnly, nil
	case LeanModeFull:
		return LeanModeFull, nil
	default:
		return "", fmt.Errorf("invalid Lean mode %q (expected %q or %q)", raw, LeanModeProofOnly, LeanModeFull)
	}
}

// EngineModeForLeanMode returns the ProofForest.EngineMode label corresponding to a validated Lean mode.
func EngineModeForLeanMode(mode string) string {
	if mode == LeanModeFull {
		return "lean4-kernel"
	}
	return "lean4-proof-only"
}

// ExecutionPolicyForLeanMode maps a Lean worker mode onto the prover-agnostic execution policy.
func ExecutionPolicyForLeanMode(mode string) string {
	if mode == LeanModeFull {
		return prover.PolicyUnrestricted
	}
	return prover.PolicyProofOnly
}

// Type aliases unifying `internal/lean` with the prover-agnostic `internal/prover` model.
type (
	ProofForest             = prover.ProofForest
	SyntaxRange             = prover.SyntaxRange
	CommandUnit             = prover.CommandUnit
	GoalHole                = prover.GoalHole
	ExternalTheoremRef      = prover.ExternalTheoremRef
	TheoremRefTarget        = prover.TheoremRefTarget
	Diagnostic              = prover.Diagnostic
	ForestStats             = prover.ForestStats
	DerivationTree          = prover.DerivationTree
	Hypothesis              = prover.Hypothesis
	RuleAction              = prover.RuleAction
	DerivationNode          = prover.DerivationNode
	LemmaLink               = prover.LemmaLink
	MetaLink                = prover.MetaLink
	BoardNote               = prover.BoardNote
	Vec2                    = prover.Vec2
	SidecarLayout           = prover.SidecarLayout
	MutateRequest           = prover.MutateRequest
	MutateResponse          = prover.MutateResponse
	WorkerElaborateResponse = prover.WorkerElaborateResponse
)

// WorkerHealthResponse preserves backward compatibility with existing health probe callers while
// embedding full Worker API v1 fields when served via `prover.WorkerInfoResponse`.
type WorkerHealthResponse = prover.WorkerInfoResponse

// Legacy wire request types retained for internal extractor dependency resolution.
type WorkerElaborateRequest struct {
	AffinityKey   string            `json:"affinityKey,omitempty"`
	Module        string            `json:"module,omitempty"`
	Filename      string            `json:"filename"`
	Source        string            `json:"source"`
	Files         map[string]string `json:"files,omitempty"`
	StdlibImports []StdlibImport    `json:"stdlibImports,omitempty"`
	Deps          []WorkspaceDep    `json:"deps,omitempty"`
}

type WorkspaceDep struct {
	Module   string `json:"module"`
	Filename string `json:"filename"`
	Source   string `json:"source"`
	Hash     string `json:"hash"`
}

type StdlibImport struct {
	Module string `json:"module"`
	Line   int    `json:"line"`
}
