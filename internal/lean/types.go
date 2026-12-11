package lean

import (
	"fmt"
	"strings"
)

const (
	DefaultLeanFilename   = "Scratchpad.lean"
	LeanModeProofOnly     = "proof-only"
	LeanModeFull          = "full"
	MaxWorkerRequestBytes = 40 << 20 // 40 MiB JSON wire cap (covers 32 MiB workspace + JSON framing)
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

// ProofForest represents the kernel-verified derivation forest and diagnostics for a source file.
// Spatial layout (offsets, folds, notes) lives exclusively in SidecarLayout and never inside ProofForest.
type ProofForest struct {
	Language         string               `json:"language"`
	FileExt          string               `json:"fileExt"`
	Filename         string               `json:"filename"`
	Source           string               `json:"source"`
	SourceHash       string               `json:"sourceHash"`
	EngineMode       string               `json:"engineMode"`
	LeanVersion      string               `json:"leanVersion,omitempty"`
	ParseTimeUs      int64                `json:"parseTimeUs"`
	Trees            []DerivationTree     `json:"trees"`
	ImportedTheorems []DerivationTree     `json:"importedTheorems,omitempty"`
	Commands         []CommandUnit        `json:"commands,omitempty"`
	LemmaLinks       []LemmaLink          `json:"lemmaLinks"`
	MetaLinks        []MetaLink           `json:"metaLinks"`
	ExternalTheorems []ExternalTheoremRef `json:"externalTheorems,omitempty"`
	Diagnostics      []Diagnostic         `json:"diagnostics,omitempty"`
	Stats            ForestStats          `json:"stats"`
}

// FindNode locates a derivation node and its owning tree by node ID.
func (f *ProofForest) FindNode(nodeID string) (*DerivationTree, *DerivationNode) {
	if f == nil || nodeID == "" {
		return nil, nil
	}
	for i := range f.Trees {
		t := &f.Trees[i]
		for _, n := range t.Nodes {
			if n.ID == nodeID {
				return t, n
			}
		}
	}
	return nil, nil
}

// SyntaxRange identifies a half-open UTF-8 byte span [StartByte, EndByte) and 1-based line/column coordinates
// in clean source (without embedded @proof-forest doc-comments).
type SyntaxRange struct {
	StartByte int `json:"startByte"`
	EndByte   int `json:"endByte"`
	StartLine int `json:"startLine"`
	StartCol  int `json:"startCol"`
	EndLine   int `json:"endLine"`
	EndCol    int `json:"endCol"`
}

// CommandUnit describes a kernel-parsed top-level command span, scope key, declared constants,
// and intra-file dependency command indices returned directly by ProofForestExtractor.lean.
type CommandUnit struct {
	Range      SyntaxRange `json:"range"`
	ScopeKey   string      `json:"scopeKey"`
	NsPrefix   string      `json:"nsPrefix,omitempty"`
	IsMovable  bool        `json:"isMovable,omitempty"`
	DeclNames  []string    `json:"declNames,omitempty"`
	ShortNames []string    `json:"shortNames,omitempty"`
	Deps       []int       `json:"deps,omitempty"`
}

// GoalHole describes how an open goal maps to clean source:
//   - Kind == "sorry": [StartByte, EndByte) is the exact `sorry` / `admit` tactic span.
//   - Kind == "unsolved": StartByte == EndByte is the tail of the innermost enclosing tactic sequence
//     where `scaffold` appends remaining `sorry` placeholders at `Indent` (0-based visual column).
type GoalHole struct {
	Kind       string `json:"kind"` // sorry | unsolved
	StartByte  int    `json:"startByte"`
	EndByte    int    `json:"endByte"`
	Indent     int    `json:"indent"`
	GoalIndex  int    `json:"goalIndex,omitempty"`
	GoalCount  int    `json:"goalCount,omitempty"`
	UseBullets bool   `json:"useBullets,omitempty"`
}

// ExternalTheoremRef describes an imported declaration from another file in the same workspace
// so the frontend can offer cross-file "Go to Theorem Definition" in a prover-agnostic way.
type ExternalTheoremRef struct {
	Name      string `json:"name"`
	ShortName string `json:"shortName,omitempty"`
	Module    string `json:"module"`
	FilePath  string `json:"filePath"`
	DeclKind  string `json:"declKind"`
	Statement string `json:"statement,omitempty"`
	StartLine int    `json:"startLine"`
	EndLine   int    `json:"endLine"`
}

// TheoremRefTarget points to the definition of a theorem/lemma applied in a proof step,
// either in the current file (`FilePath == ""`) or in an imported workspace file.
type TheoremRefTarget struct {
	Name      string `json:"name"`
	FilePath  string `json:"filePath,omitempty"`
	TreeID    string `json:"treeId,omitempty"`
	StartLine int    `json:"startLine"`
}

type Diagnostic struct {
	StartByte int    `json:"startByte,omitempty"`
	EndByte   int    `json:"endByte,omitempty"`
	Line      int    `json:"line"`
	Column    int    `json:"column"`
	EndLine   int    `json:"endLine,omitempty"`
	EndColumn int    `json:"endColumn,omitempty"`
	Severity  string `json:"severity"` // error | warning | info
	Message   string `json:"message"`
}

type ForestStats struct {
	TotalTrees int `json:"totalTrees"`
	TotalNodes int `json:"totalNodes"`
	OpenGoals  int `json:"openGoals"`
}

type DerivationTree struct {
	ID             string            `json:"id"`
	Name           string            `json:"name"`
	QualifiedName  string            `json:"qualifiedName,omitempty"`
	OriginModule   string            `json:"originModule,omitempty"`
	OriginFile     string            `json:"originFile,omitempty"`
	DeclKind       string            `json:"declKind"` // theorem | lemma | example | def
	Statement      string            `json:"statement"`
	ConclusionHead string            `json:"conclusionHead,omitempty"`
	Verdict        string            `json:"verdict"` // verified | axiomatic | incomplete | error | unchecked
	UsedAxioms     []string          `json:"usedAxioms,omitempty"`
	Range          *SyntaxRange      `json:"range,omitempty"`
	StartLine      int               `json:"startLine"`
	EndLine        int               `json:"endLine"`
	RootID         string            `json:"rootId"`
	Nodes          []*DerivationNode `json:"nodes"`
}

type Hypothesis struct {
	Name           string `json:"name"`
	Type           string `json:"type"`
	TypeHead       string `json:"typeHead,omitempty"`
	ConclusionHead string `json:"conclusionHead,omitempty"`
	IsNew          bool   `json:"isNew,omitempty"`
}

type RuleAction struct {
	ID          string `json:"id"`
	RuleSymbol  string `json:"ruleSymbol"`
	Label       string `json:"label"`
	Category    string `json:"category"` // close | intro | apply | elim | rewrite | cut | auto
	Tactic      string `json:"tactic"`
	Description string `json:"description,omitempty"`
	NeedsInput  bool   `json:"needsInput,omitempty"`
	InputLabel  string `json:"inputLabel,omitempty"`
	Placeholder string `json:"placeholder,omitempty"`
	Recommended bool   `json:"recommended,omitempty"`
}

type DerivationNode struct {
	ID         string             `json:"id"`
	TreeID     string             `json:"treeId"`
	ParentID   string             `json:"parentId,omitempty"`
	PremiseIDs []string           `json:"premiseIds"`
	Goal        string             `json:"goal"`
	GoalHead    string             `json:"goalHead,omitempty"`
	NonPropGoal bool               `json:"nonPropGoal,omitempty"`
	Tactic     string             `json:"tactic"`
	RawTactic  string             `json:"rawTactic"`
	RuleName   string             `json:"ruleName"`
	RuleKind   string             `json:"ruleKind"` // intro | structural | rewrite | apply | macro | axiom | open
	Status     string             `json:"status"`   // closed | open | error
	Range      *SyntaxRange       `json:"range,omitempty"`
	Hole       *GoalHole          `json:"hole,omitempty"`
	Hypotheses []Hypothesis       `json:"hypotheses"`
	TypeParams []Hypothesis       `json:"typeParams,omitempty"`
	MetaVars   []string           `json:"metaVars,omitempty"`
	Depth      int                `json:"depth"`
	SourceLine int                `json:"sourceLine"`
	CanEdit    bool               `json:"canEdit,omitempty"`
	CanPrune   bool               `json:"canPrune,omitempty"`
	HasError   bool               `json:"hasError,omitempty"`
	Errors     []Diagnostic       `json:"errors,omitempty"`
	LemmaRefs  []TheoremRefTarget `json:"lemmaRefs,omitempty"`
	Actions    []RuleAction       `json:"actions,omitempty"`
}

type LemmaLink struct {
	ID         string `json:"id"`
	FromTreeID string `json:"fromTreeId"`
	ToTreeID   string `json:"toTreeId"`
	ToNodeID   string `json:"toNodeId"`
	LemmaName  string `json:"lemmaName"`
}

type MetaLink struct {
	ID       string `json:"id"`
	MetaVar  string `json:"metaVar"`
	FromNode string `json:"fromNode"`
	ToNode   string `json:"toNode"`
	Reason   string `json:"reason"`
}

type BoardNote struct {
	ID           string  `json:"id"`
	Title        string  `json:"title,omitempty"`
	Body         string  `json:"body"`
	Color        string  `json:"color"`                  // slate | mint | amber | sky | violet
	AnchorNodeID string  `json:"anchorNodeId,omitempty"` // sequent node ID when anchored to a derivation step
	OffsetX      float64 `json:"offsetX,omitempty"`      // note top-left X offset from anchored sequent center
	OffsetY      float64 `json:"offsetY,omitempty"`      // note top-left Y offset from anchored sequent center
	X            float64 `json:"x"`                      // world X (fallback when anchor tree is absent, or unanchored)
	Y            float64 `json:"y"`                      // world Y (fallback when anchor tree is absent, or unanchored)
}

type Vec2 struct {
	X float64 `json:"x"`
	Y float64 `json:"y"`
}

// SidecarLayout preserves freeform whiteboard spatial arrangement (.proof-forest.json or embedded comment)
// completely decoupled from kernel ProofForest state.
type SidecarLayout struct {
	Version     int             `json:"version"`
	Title       string          `json:"title,omitempty"`
	Orientation string          `json:"orientation,omitempty"` // gentzen | topdown
	TreeOffsets map[string]Vec2 `json:"treeOffsets,omitempty"`
	NodeOffsets map[string]Vec2 `json:"nodeOffsets,omitempty"`
	FoldedNodes map[string]bool `json:"foldedNodes,omitempty"`
	Notes       []BoardNote     `json:"notes,omitempty"`
}

// HasContent reports whether the sidecar carries any non-default spatial or board state.
func (l *SidecarLayout) HasContent() bool {
	if l == nil {
		return false
	}
	return len(l.TreeOffsets) > 0 ||
		len(l.NodeOffsets) > 0 ||
		len(l.FoldedNodes) > 0 ||
		len(l.Notes) > 0 ||
		strings.TrimSpace(l.Title) != "" ||
		(l.Orientation != "" && l.Orientation != "gentzen")
}

// WorkerHealthResponse is the JSON wire payload returned by `lean-worker` `GET /healthz`.
type WorkerHealthResponse struct {
	OK           bool   `json:"ok"`
	WorkerActive bool   `json:"workerActive"`
	WorkerSlots  int    `json:"workerSlots"`
	BusySlots    int    `json:"busySlots"`
	LeanVersion  string `json:"leanVersion"`
	LeanMode     string `json:"leanMode"`
	EngineMode   string `json:"engineMode"`
	GoArch       string `json:"goArch"`
}

// WorkerElaborateRequest is the JSON wire request sent to `lean-worker` `/elaborate`.
type WorkerElaborateRequest struct {
	AffinityKey   string         `json:"affinityKey,omitempty"`
	Module        string         `json:"module,omitempty"`
	Filename      string         `json:"filename"`
	Source        string         `json:"source"`
	StdlibImports []StdlibImport `json:"stdlibImports,omitempty"`
	Deps          []WorkspaceDep `json:"deps,omitempty"`
}

// WorkerElaborateResponse is the JSON wire response returned by `lean-worker` `/elaborate`.
type WorkerElaborateResponse struct {
	Error       string       `json:"error,omitempty"`
	Busy        bool         `json:"busy,omitempty"`
	TimedOut    bool         `json:"timedOut,omitempty"`
	MemoryLimit bool         `json:"memoryLimit,omitempty"`
	Forest      *ProofForest `json:"forest,omitempty"`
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

// MutateRequest describes an interactive GUI proof mutation sent from the whiteboard.
type MutateRequest struct {
	WorkspaceID    string            `json:"workspaceId,omitempty"`
	WorkspaceFiles map[string]string `json:"workspaceFiles,omitempty"`
	Filename       string            `json:"filename"`
	Source         string            `json:"source"`
	SourceHash     string            `json:"sourceHash,omitempty"`
	Operation      string            `json:"operation"` // apply_tactic | connect_lemma | prune_node | add_theorem | extract_lemma
	NodeID         string            `json:"nodeId,omitempty"`
	ActionID       string            `json:"actionId,omitempty"`
	Tactic         string            `json:"tactic,omitempty"`
	UserInput      string            `json:"userInput,omitempty"`
	DeclKind       string            `json:"declKind,omitempty"` // theorem | example
	DeclName       string            `json:"declName,omitempty"`
	Binders        string            `json:"binders,omitempty"`
	Goal           string            `json:"goal,omitempty"`
}

type MutateResponse struct {
	Forest         *ProofForest `json:"forest"`
	Summary        string       `json:"summary"`
	Persisted      bool         `json:"persisted"`
	SelectedNodeID string       `json:"selectedNodeId,omitempty"`
	CreatedTreeID  string       `json:"createdTreeId,omitempty"`
}
