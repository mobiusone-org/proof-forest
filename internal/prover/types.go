// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package prover

import (
	"crypto/sha256"
	"encoding/hex"
	"os"
	"slices"
	"sort"
	"strconv"
	"strings"
	"time"
)

const (
	ProtocolVersion       = "1"
	DefaultLeanFilename   = "Scratchpad.lean"
	PolicyProofOnly       = "proof-only"
	PolicyUnrestricted    = "unrestricted"
	MaxWorkerRequestBytes = 40 << 20 // 40 MiB default JSON wire cap (covers 32 MiB workspace + JSON framing)
)

// ProofForest represents the kernel-verified derivation forest and diagnostics for a source file.
// Spatial layout (offsets, folds, notes) lives exclusively in SidecarLayout and never inside ProofForest.
type ProofForest struct {
	EnvironmentID    string               `json:"environmentId,omitempty"`
	Language         string               `json:"language"`
	FileExt          string               `json:"fileExt"`
	Filename         string               `json:"filename"`
	Source           string               `json:"source"`
	SourceHash       string               `json:"sourceHash"`
	EngineMode       string               `json:"engineMode"`
	EngineVersion    string               `json:"engineVersion,omitempty"`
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

// SyntaxRange identifies a half-open UTF-8 byte span [StartByte, EndByte) and 1-based line / UTF-16 column
// coordinates in clean source (without embedded @proof-forest comments).
type SyntaxRange struct {
	StartByte int `json:"startByte"`
	EndByte   int `json:"endByte"`
	StartLine int `json:"startLine"`
	StartCol  int `json:"startCol"`
	EndLine   int `json:"endLine"`
	EndCol    int `json:"endCol"`
}

// CommandUnit describes a parsed top-level command span, scope key, declared constants,
// and intra-file dependency command indices.
type CommandUnit struct {
	Range      SyntaxRange `json:"range"`
	ScopeKey   string      `json:"scopeKey"`
	NsPrefix   string      `json:"nsPrefix,omitempty"`
	IsMovable  bool        `json:"isMovable,omitempty"`
	DeclNames  []string    `json:"declNames,omitempty"`
	ShortNames []string    `json:"shortNames,omitempty"`
	Deps       []int       `json:"deps,omitempty"`
}

// GoalHole describes how an open goal maps to clean source.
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

// TheoremRefTarget points to the definition of a theorem/lemma applied in a proof step.
type TheoremRefTarget struct {
	Name      string `json:"name"`
	FilePath  string `json:"filePath,omitempty"`
	TreeID    string `json:"treeId,omitempty"`
	StartLine int    `json:"startLine"`
}

// Diagnostic represents an error, warning, or informational message at 1-based line and 1-based UTF-16 column.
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
	Value          string `json:"value,omitempty"`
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
	ID          string             `json:"id"`
	TreeID      string             `json:"treeId"`
	ParentID    string             `json:"parentId,omitempty"`
	PremiseIDs  []string           `json:"premiseIds"`
	Goal        string             `json:"goal"`
	GoalHead    string             `json:"goalHead,omitempty"`
	NonPropGoal bool               `json:"nonPropGoal,omitempty"`
	Tactic      string             `json:"tactic"`
	RawTactic   string             `json:"rawTactic"`
	BranchLabel string             `json:"branchLabel,omitempty"`
	RuleName    string             `json:"ruleName"`
	RuleKind    string             `json:"ruleKind"` // intro | structural | rewrite | apply | macro | axiom | open
	Status      string             `json:"status"`   // closed | open | error
	Range       *SyntaxRange       `json:"range,omitempty"`
	Hole        *GoalHole          `json:"hole,omitempty"`
	Hypotheses  []Hypothesis       `json:"hypotheses"`
	TypeParams  []Hypothesis       `json:"typeParams,omitempty"`
	MetaVars    []string           `json:"metaVars,omitempty"`
	Depth       int                `json:"depth"`
	SourceLine  int                `json:"sourceLine"`
	CanEdit     bool               `json:"canEdit,omitempty"`
	CanPrune    bool               `json:"canPrune,omitempty"`
	HasError    bool               `json:"hasError,omitempty"`
	Errors      []Diagnostic       `json:"errors,omitempty"`
	LemmaRefs   []TheoremRefTarget `json:"lemmaRefs,omitempty"`
	Actions     []RuleAction       `json:"actions,omitempty"`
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

// Clone returns a deep in-memory copy of l without JSON serialization overhead.
func (l *SidecarLayout) Clone() *SidecarLayout {
	if l == nil {
		return nil
	}
	cp := &SidecarLayout{
		Version:     l.Version,
		Title:       l.Title,
		Orientation: l.Orientation,
	}
	if len(l.TreeOffsets) > 0 {
		cp.TreeOffsets = make(map[string]Vec2, len(l.TreeOffsets))
		for k, v := range l.TreeOffsets {
			cp.TreeOffsets[k] = v
		}
	}
	if len(l.NodeOffsets) > 0 {
		cp.NodeOffsets = make(map[string]Vec2, len(l.NodeOffsets))
		for k, v := range l.NodeOffsets {
			cp.NodeOffsets[k] = v
		}
	}
	if len(l.FoldedNodes) > 0 {
		cp.FoldedNodes = make(map[string]bool, len(l.FoldedNodes))
		for k, v := range l.FoldedNodes {
			cp.FoldedNodes[k] = v
		}
	}
	if len(l.Notes) > 0 {
		cp.Notes = make([]BoardNote, len(l.Notes))
		copy(cp.Notes, l.Notes)
	}
	return cp
}

// MutateRequest describes an interactive GUI proof mutation sent from the whiteboard.
type MutateRequest struct {
	WorkspaceID    string            `json:"workspaceId,omitempty"`
	EnvironmentID  string            `json:"environmentId,omitempty"`
	WorkspaceFiles map[string]string `json:"workspaceFiles,omitempty"`
	LeanOptions    []LakeOptionEntry `json:"leanOptions,omitempty"`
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

// MutateResponse carries the updated derivation forest and optional multi-file edits produced by an adapter.
type MutateResponse struct {
	Forest         *ProofForest      `json:"forest"`
	UpdatedFiles   map[string]string `json:"updatedFiles,omitempty"`
	Summary        string            `json:"summary"`
	Persisted      bool              `json:"persisted"`
	SelectedNodeID string            `json:"selectedNodeId,omitempty"`
	CreatedTreeID  string            `json:"createdTreeId,omitempty"`
}

// ComputeSourceHash returns the 32-hex-char SHA-256 digest prefix of normalized clean source.
func ComputeSourceHash(cleanSource string) string {
	sum := sha256.Sum256([]byte(cleanSource))
	return hex.EncodeToString(sum[:16])
}

// UTF16LineIndex maps UTF-8 byte offsets in cleanSource to 1-based line and 1-based UTF-16 column coordinates.
type UTF16LineIndex struct {
	source     string
	lineStarts []int
}

func NewUTF16LineIndex(source string) UTF16LineIndex {
	starts := []int{0}
	for i := 0; i < len(source); i++ {
		if source[i] == '\n' {
			starts = append(starts, i+1)
		}
	}
	return UTF16LineIndex{source: source, lineStarts: starts}
}

func (idx UTF16LineIndex) ByteToLineCol(bytePos int) (line1, col1 int) {
	if bytePos <= 0 || len(idx.source) == 0 {
		return 1, 1
	}
	if bytePos > len(idx.source) {
		bytePos = len(idx.source)
	}
	lo, hi := 0, len(idx.lineStarts)
	for lo+1 < hi {
		mid := (lo + hi) >> 1
		if idx.lineStarts[mid] <= bytePos {
			lo = mid
		} else {
			hi = mid
		}
	}
	lineStart := idx.lineStarts[lo]
	col := 1
	for _, r := range idx.source[lineStart:bytePos] {
		if r >= 0x10000 {
			col += 2
		} else {
			col++
		}
	}
	return lo + 1, col
}

func (idx UTF16LineIndex) NormalizeSyntaxRange(r *SyntaxRange) {
	if r == nil || len(idx.source) == 0 {
		return
	}
	if r.StartByte >= 0 && r.EndByte >= r.StartByte && r.EndByte <= len(idx.source) && (r.StartByte > 0 || r.EndByte > 0 || r.StartLine == 1) {
		r.StartLine, r.StartCol = idx.ByteToLineCol(r.StartByte)
		r.EndLine, r.EndCol = idx.ByteToLineCol(r.EndByte)
	}
}

// NormalizePositionsAndDiagnostics normalizes byte-backed ranges and diagnostics to 1-based UTF-16 columns
// and stably sorts diagnostics in document order.
func NormalizePositionsAndDiagnostics(cleanSource string, forest *ProofForest) {
	if forest == nil {
		return
	}
	idx := NewUTF16LineIndex(cleanSource)
	for i := range forest.Trees {
		tr := &forest.Trees[i]
		idx.NormalizeSyntaxRange(tr.Range)
		if tr.Range != nil {
			tr.StartLine = tr.Range.StartLine
			tr.EndLine = tr.Range.EndLine
		}
		for _, nd := range tr.Nodes {
			if nd != nil {
				idx.NormalizeSyntaxRange(nd.Range)
				if nd.Range != nil && nd.SourceLine > 0 {
					nd.SourceLine = nd.Range.StartLine
				}
			}
		}
	}
	for i := range forest.Commands {
		idx.NormalizeSyntaxRange(&forest.Commands[i].Range)
	}
	for i := range forest.Diagnostics {
		d := &forest.Diagnostics[i]
		if len(cleanSource) > 0 && (d.StartByte > 0 || d.EndByte > 0) && d.StartByte <= len(cleanSource) {
			d.Line, d.Column = idx.ByteToLineCol(d.StartByte)
			if d.EndByte > d.StartByte && d.EndByte <= len(cleanSource) {
				d.EndLine, d.EndColumn = idx.ByteToLineCol(d.EndByte)
			}
		}
	}
	slices.SortStableFunc(forest.Diagnostics, func(a, b Diagnostic) int {
		if a.Line != b.Line {
			return a.Line - b.Line
		}
		if a.Column != b.Column {
			return a.Column - b.Column
		}
		return a.StartByte - b.StartByte
	})
}

// EnvString returns the trimmed value of environment variable `name`.
func EnvString(name string) string {
	return strings.TrimSpace(os.Getenv(name))
}

// EnvBool parses a boolean environment variable ("1", "true", "yes", "on").
func EnvBool(name string) bool {
	switch strings.ToLower(EnvString(name)) {
	case "1", "true", "yes", "on":
		return true
	default:
		return false
	}
}

// EnvPositiveInt parses a strictly positive integer environment variable, returning 0 if unset or invalid.
func EnvPositiveInt(name string) int {
	if raw := EnvString(name); raw != "" {
		if v, err := strconv.Atoi(raw); err == nil && v > 0 {
			return v
		}
	}
	return 0
}

// ParseOptionalLimitEnv parses an optional non-negative limit environment variable where `"0"` or
// `"unlimited"` (case-insensitive) denotes an explicitly disabled limit (`unlimited == true`),
// a positive integer `> 0` sets a custom cap, and an empty value leaves `set == false`.
func ParseOptionalLimitEnv(name string) (limit int, unlimited bool, set bool, err error) {
	raw := EnvString(name)
	if raw == "" {
		return 0, false, false, nil
	}
	if strings.EqualFold(raw, "unlimited") || strings.EqualFold(raw, "none") {
		return -1, true, true, nil
	}
	v, convErr := strconv.Atoi(raw)
	if convErr != nil || v < 0 {
		return 0, false, true, &InvalidLimitEnvError{Name: name, Value: raw}
	}
	if v == 0 {
		return -1, true, true, nil
	}
	return v, false, true, nil
}

// InvalidLimitEnvError reports an invalid negative or non-numeric limit environment variable value.
type InvalidLimitEnvError struct {
	Name  string
	Value string
}

func (e *InvalidLimitEnvError) Error() string {
	return "invalid " + e.Name + " value " + strconv.Quote(e.Value) + ": expected positive integer, 0, or \"unlimited\""
}

// EnvPositiveDuration parses a strictly positive time.Duration environment variable, returning 0 if unset or invalid.
func EnvPositiveDuration(name string) time.Duration {
	if raw := EnvString(name); raw != "" {
		if d, err := time.ParseDuration(raw); err == nil && d > 0 {
			return d
		}
	}
	return 0
}

// HashCleanSourceFileSet computes the canonical SHA-256 digest over a workspace or snapshot file set
// (sorted normalized relative paths + NUL + SHA-256 of each file's layout-stripped clean source),
// optionally overriding `overridePath` with `overrideCleanSrc` when non-empty.
func HashCleanSourceFileSet(overridePath, overrideCleanSrc string, files map[string]string) [32]byte {
	type fileDigest struct {
		path string
		sum  [32]byte
	}
	normTarget := ""
	if overridePath != "" {
		normTarget = overridePath
		if n, err := NormalizeSourceWorkspacePath(overridePath); err == nil {
			normTarget = n
		}
	}
	items := make([]fileDigest, 0, len(files)+1)
	seenTarget := false
	for k, v := range files {
		nk := k
		if n, err := NormalizeSourceWorkspacePath(k); err == nil {
			nk = n
		}
		src := StripEmbeddedLayout(nk, v)
		if normTarget != "" && nk == normTarget {
			src = overrideCleanSrc
			seenTarget = true
		}
		items = append(items, fileDigest{
			path: nk,
			sum:  sha256.Sum256([]byte(src)),
		})
	}
	if !seenTarget && normTarget != "" {
		items = append(items, fileDigest{
			path: normTarget,
			sum:  sha256.Sum256([]byte(overrideCleanSrc)),
		})
	}
	sort.Slice(items, func(i, j int) bool { return items[i].path < items[j].path })
	h := sha256.New()
	for _, it := range items {
		_, _ = h.Write([]byte(it.path))
		_, _ = h.Write([]byte{0})
		_, _ = h.Write(it.sum[:])
	}
	var out [32]byte
	copy(out[:], h.Sum(nil))
	return out
}

// ComputeSourceMapFilesDigest returns the 64-character lowercase hex SHA-256 digest of `files`
// using the canonical path and layout-stripped clean-source normalization shared by `?gh=` snapshots
// and `proof-forest verify`.
func ComputeSourceMapFilesDigest(files map[string]string) string {
	sum := HashCleanSourceFileSet("", "", files)
	return hex.EncodeToString(sum[:])
}
