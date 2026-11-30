package lean

// ProofForest represents a collection of derivation trees and whiteboard artifacts
// extracted from a proof source file (e.g. .lean, with future multi-kernel support for .v).
type ProofForest struct {
	Language         string               `json:"language"`
	FileExt          string               `json:"fileExt"`
	Title            string               `json:"title,omitempty"`
	Filename         string               `json:"filename"`
	Source           string               `json:"source"`
	EngineMode       string               `json:"engineMode"`
	LeanDetected     bool                 `json:"leanDetected"`
	LeanVersion      string               `json:"leanVersion,omitempty"`
	ParseTimeUs      int64                `json:"parseTimeUs"`
	Trees            []DerivationTree     `json:"trees"`
	LemmaLinks       []LemmaLink          `json:"lemmaLinks"`
	MetaLinks        []MetaLink           `json:"metaLinks"`
	ExternalTheorems []ExternalTheoremRef `json:"externalTheorems,omitempty"`
	Diagnostics      []Diagnostic         `json:"diagnostics,omitempty"`
	Notes            []BoardNote          `json:"notes"`
	Stats            ForestStats          `json:"stats"`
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
	Line      int    `json:"line"`
	Column    int    `json:"column"`
	EndLine   int    `json:"endLine,omitempty"`
	EndColumn int    `json:"endColumn,omitempty"`
	Severity  string `json:"severity"` // error | warning | info
	Message   string `json:"message"`
}

type ForestStats struct {
	TotalTrees      int `json:"totalTrees"`
	TotalNodes      int `json:"totalNodes"`
	ProvenNodes     int `json:"provenNodes"`
	OpenGoals       int `json:"openGoals"`
	MacroNodes      int `json:"macroNodes"`
	HiddenKernelOps int `json:"hiddenKernelOps"`
	CoupledPairs    int `json:"coupledPairs"`
}

type DerivationTree struct {
	ID           string            `json:"id"`
	Name         string            `json:"name"`
	OriginModule string            `json:"originModule,omitempty"`
	OriginFile   string            `json:"originFile,omitempty"`
	DeclKind     string            `json:"declKind"` // theorem | lemma | example
	Statement    string            `json:"statement"`
	Status       string            `json:"status"` // proven | open
	StartLine    int               `json:"startLine"`
	EndLine      int               `json:"endLine"`
	RootID       string            `json:"rootId"`
	RootOffset   *Vec2             `json:"rootOffset,omitempty"`
	Nodes        []*DerivationNode `json:"nodes"`
	Scopes       []ScopeBox        `json:"scopes"`
	UsedLemmas   []string          `json:"usedLemmas,omitempty"`
}

type Hypothesis struct {
	Name   string `json:"name"`
	Type   string `json:"type"`
	IsNew  bool   `json:"isNew,omitempty"`
	Origin string `json:"origin,omitempty"`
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
	ID          string             `json:"id"`
	Path        string             `json:"path,omitempty"`
	TreeID      string             `json:"treeId"`
	ParentID    string             `json:"parentId,omitempty"`
	PremiseIDs  []string           `json:"premiseIds"`
	BranchLabel string             `json:"branchLabel,omitempty"`
	Goal        string             `json:"goal"`
	Tactic      string             `json:"tactic"`
	RawTactic   string             `json:"rawTactic"`
	RuleName    string             `json:"ruleName"`
	RuleKind    string             `json:"ruleKind"` // intro | structural | rewrite | apply | macro | axiom | open
	Status      string             `json:"status"`   // proven | open | coupled
	Hypotheses  []Hypothesis       `json:"hypotheses"`
	AddedHyps   []Hypothesis       `json:"addedHyps,omitempty"`
	MetaVars    []string           `json:"metaVars,omitempty"`
	KernelSteps int                `json:"kernelSteps,omitempty"`
	Depth       int                `json:"depth"`
	SourceLine  int                `json:"sourceLine"`
	Folded      bool               `json:"folded,omitempty"`
	PinOffset   *Vec2              `json:"pinOffset,omitempty"`
	CanEdit     bool               `json:"canEdit,omitempty"`
	CanPrune    bool               `json:"canPrune,omitempty"`
	HasError    bool               `json:"hasError,omitempty"`
	Errors      []Diagnostic       `json:"errors,omitempty"`
	LemmaRefs   []TheoremRefTarget `json:"lemmaRefs,omitempty"`
	Actions     []RuleAction       `json:"actions,omitempty"`
}

type ScopeBox struct {
	ID        string   `json:"id"`
	TreeID    string   `json:"treeId"`
	Label     string   `json:"label"`
	AnchorID  string   `json:"anchorId"`
	NodeIDs   []string `json:"nodeIds"`
	NestLevel int      `json:"nestLevel"`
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
	ID    string  `json:"id"`
	Title string  `json:"title,omitempty"`
	Body  string  `json:"body"`
	Color string  `json:"color"` // mint | amber | sky
	X     float64 `json:"x"`
	Y     float64 `json:"y"`
}

type Vec2 struct {
	X float64 `json:"x"`
	Y float64 `json:"y"`
}

// SidecarLayout preserves freeform whiteboard spatial arrangement (.prfrst.json or embedded comment)
// without polluting standard prover syntax.
type SidecarLayout struct {
	Version     int             `json:"version"`
	Title       string          `json:"title,omitempty"`
	Orientation string          `json:"orientation,omitempty"` // gentzen | topdown
	TreeOffsets map[string]Vec2 `json:"treeOffsets,omitempty"`
	NodeOffsets map[string]Vec2 `json:"nodeOffsets,omitempty"`
	FoldedNodes map[string]bool `json:"foldedNodes,omitempty"`
	Notes       []BoardNote     `json:"notes,omitempty"`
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
// All prover-specific CST/indentation code generation stays inside the backend ProverDriver.
type MutateRequest struct {
	WorkspaceID    string            `json:"workspaceId,omitempty"`
	WorkspaceFiles map[string]string `json:"workspaceFiles,omitempty"`
	Filename       string            `json:"filename"`
	Source         string            `json:"source"`
	Layout         *SidecarLayout    `json:"layout,omitempty"`
	Operation      string            `json:"operation"` // apply_tactic | prune_node | add_theorem | extract_lemma
	NodeID         string            `json:"nodeId,omitempty"`
	ActionID       string            `json:"actionId,omitempty"`
	Tactic         string            `json:"tactic,omitempty"`
	UserInput      string            `json:"userInput,omitempty"`
	DeclKind       string            `json:"declKind,omitempty"` // theorem | example
	DeclName       string            `json:"declName,omitempty"`
	Binders        string            `json:"binders,omitempty"`
	Goal           string            `json:"goal,omitempty"`
	Position       *Vec2             `json:"position,omitempty"`
}

type MutateResponse struct {
	Forest         *ProofForest `json:"forest"`
	Summary        string       `json:"summary"`
	SelectedNodeID string       `json:"selectedNodeId,omitempty"`
	CreatedTreeID  string       `json:"createdTreeId,omitempty"`
}
