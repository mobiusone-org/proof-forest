package lean

import (
	"encoding/json"
	"fmt"
	"regexp"
	"runtime"
	"strings"
	"time"
)

var (
	declHeaderRe  = regexp.MustCompile(`^(theorem|lemma|example)\s+([A-Za-z0-9_'.]+)?\s*(.*)$`)
	layoutBlockRe = regexp.MustCompile(`(?s)/-!\s*@prfrst\s*(\{.*?\})\s*-/`)
	byAssignRe    = regexp.MustCompile(`:=\s*by\b`)
)

type tacticLine struct {
	lineNo    int
	indent    int
	bulletCol int
	isBullet  bool
	text      string
}

type declBlock struct {
	kind      string
	name      string
	header    string
	startLine int
	endLine   int
	tactics   []tacticLine
}

// ExtractEmbeddedLayout extracts optional `/-! @prfrst { ... } -/` metadata from a .lean file.
func ExtractEmbeddedLayout(source string) *SidecarLayout {
	m := layoutBlockRe.FindStringSubmatch(source)
	if len(m) < 2 {
		return nil
	}
	var layout SidecarLayout
	if err := json.Unmarshal([]byte(m[1]), &layout); err != nil {
		return nil
	}
	return &layout
}

// StripEmbeddedLayout returns pure .lean code without any @prfrst layout block.
func StripEmbeddedLayout(source string) string {
	cleaned := layoutBlockRe.ReplaceAllString(source, "")
	return strings.TrimRight(cleaned, " \t\n") + "\n"
}

// EmbedLayoutComment embeds layout JSON inside a valid Lean 4 doc-comment block.
func EmbedLayoutComment(source string, layout *SidecarLayout) string {
	clean := StripEmbeddedLayout(source)
	if layout == nil {
		return clean
	}
	b, err := json.MarshalIndent(layout, "", "  ")
	if err != nil {
		return clean
	}
	return clean + "\n/-! @prfrst\n" + string(b) + "\n-/\n"
}

// ElaborateLeanSource elaborates a standalone .lean file without sibling workspace imports.
func ElaborateLeanSource(filename, source string, layout *SidecarLayout) *ProofForest {
	return ElaborateLeanSourceWithWorkspace(filename, source, layout, nil)
}

// ElaborateLeanSourceWithWorkspace elaborates a .lean file with optional intra-workspace `import`
// resolution across sibling files in `workspaceFiles` via:
//  1. Remote isolated `lean-worker` container (when LEAN_WORKER_URL / -lean-worker is set)
//  2. Local host Lean 4 InfoTree worker (when `lean` is installed on host)
//  3. Portable pure-Go AST elaborator fallback.
func ElaborateLeanSourceWithWorkspace(filename, source string, layout *SidecarLayout, workspaceFiles map[string]string) *ProofForest {
	if layout == nil {
		layout = ExtractEmbeddedLayout(source)
	}
	clean := StripEmbeddedLayout(source)
	res := ResolveWorkspaceImports(filename, clean, workspaceFiles)

	finalize := func(forest *ProofForest) *ProofForest {
		forest.Source = source
		forest.ExternalTheorems = res.ExternalRefs
		if len(res.CycleDiagnostics) > 0 {
			forest.Diagnostics = append(append([]Diagnostic{}, res.CycleDiagnostics...), forest.Diagnostics...)
		}
		ApplySidecarLayout(forest, layout)
		EnrichForestForEditingWithImports(forest, res.ImportedTheorems)
		return forest
	}

	// Priority 1: Separated `lean-worker` container service
	if workerURL := getRemoteWorkerURL(); workerURL != "" {
		if forest, err := ElaborateViaRemoteWorkerWithDeps(workerURL, filename, clean, res); err == nil &&
			(len(forest.Trees) > 0 || len(forest.Diagnostics) > 0 || len(res.Deps) > 0 || strings.TrimSpace(clean) == "") {
			return finalize(forest)
		}
	}

	// Priority 2: Local host Lean 4 InfoTree subprocess
	rt := DetectLocalLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
	if rt.LeanDetected && rt.LeanPath != "" {
		if forest, err := globalWorker.elaborateWithDeps(rt.LeanPath, filename, clean, res); err == nil &&
			(len(forest.Trees) > 0 || len(forest.Diagnostics) > 0 || len(res.Deps) > 0 || strings.TrimSpace(clean) == "") {
			return finalize(forest)
		}
	}

	// Priority 3: Portable zero-dependency Go AST fallback
	return ElaborateLeanSourceASTWithImports(filename, source, layout, res)
}

// ElaborateLeanSourceAST parses a .lean file purely in Go as a zero-dependency portable fallback.
func ElaborateLeanSourceAST(filename, source string, layout *SidecarLayout) *ProofForest {
	clean := StripEmbeddedLayout(source)
	res := ResolveWorkspaceImports(filename, clean, nil)
	return ElaborateLeanSourceASTWithImports(filename, source, layout, res)
}

// ElaborateLeanSourceASTWithImports parses a .lean file in Go while recognizing imported workspace theorems.
func ElaborateLeanSourceASTWithImports(filename, source string, layout *SidecarLayout, res WorkspaceResolution) *ProofForest {
	start := time.Now()
	rt := DetectLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)

	if layout == nil {
		layout = ExtractEmbeddedLayout(source)
	}

	decls := scanDeclarations(source)
	knownTheorems := map[string]string{} // theoremName -> goal statement
	for _, imp := range res.ImportedTheorems {
		if imp.Name != "" {
			knownTheorems[imp.Name] = imp.Statement
			if dot := strings.LastIndex(imp.Name, "."); dot >= 0 {
				short := imp.Name[dot+1:]
				if _, exists := knownTheorems[short]; !exists {
					knownTheorems[short] = imp.Statement
				}
			}
		}
	}

	forest := &ProofForest{
		Language:         "lean4",
		FileExt:          ".lean",
		Filename:         filename,
		Source:           source,
		EngineMode:       rt.EngineMode,
		LeanDetected:     rt.LeanDetected,
		LeanVersion:      rt.LeanVersion,
		Trees:            make([]DerivationTree, 0, len(decls)),
		LemmaLinks:       []LemmaLink{},
		MetaLinks:        []MetaLink{},
		ExternalTheorems: res.ExternalRefs,
		Diagnostics:      append([]Diagnostic{}, res.CycleDiagnostics...),
		Notes:            []BoardNote{},
	}

	if layout != nil {
		if strings.TrimSpace(layout.Title) != "" {
			forest.Title = strings.TrimSpace(layout.Title)
		}
		if len(layout.Notes) > 0 {
			forest.Notes = append(forest.Notes, layout.Notes...)
		}
	}

	theoremTreeID := map[string]string{}
	seenTreeIDs := map[string]bool{}

	for idx, d := range decls {
		baseTreeID := fmt.Sprintf("tree_%s", sanitizeID(d.name))
		treeID := baseTreeID
		if seenTreeIDs[treeID] {
			treeID = fmt.Sprintf("%s_%d", baseTreeID, idx+1)
		}
		seenTreeIDs[treeID] = true

		params, initHyps, goal := parseSignature(d.header)
		knownTheorems[d.name] = goal
		theoremTreeID[d.name] = treeID

		b := &treeBuilder{
			treeID:        treeID,
			decl:          d,
			knownTheorems: knownTheorems,
			nodes:         []*DerivationNode{},
			scopes:        []ScopeBox{},
			usedLemmas:    map[string]string{},
			metaOwners:    map[string][]string{},
			layout:        layout,
		}
		_ = params

		rootID := b.buildBlock(d.tactics, initHyps, goal, "", "", "r", 0, d.startLine)

		// Add outer theorem context scope if initial hypotheses exist
		if len(initHyps) > 0 && len(b.nodes) > 0 {
			labels := make([]string, 0, len(initHyps))
			for _, h := range initHyps {
				labels = append(labels, fmt.Sprintf("%s : %s", h.Name, h.Type))
			}
			allIDs := make([]string, 0, len(b.nodes))
			for _, n := range b.nodes {
				allIDs = append(allIDs, n.ID)
			}
			b.scopes = append([]ScopeBox{{
				ID:        fmt.Sprintf("%s_scope_ctx", treeID),
				TreeID:    treeID,
				Label:     strings.Join(labels, "   "),
				AnchorID:  rootID,
				NodeIDs:   allIDs,
				NestLevel: 0,
			}}, b.scopes...)
		}

		treeStatus := "proven"
		for _, n := range b.nodes {
			forest.Stats.TotalNodes++
			switch n.Status {
			case "open":
				treeStatus = "open"
				forest.Stats.OpenGoals++
			default:
				forest.Stats.ProvenNodes++
			}
			if n.RuleKind == "macro" {
				forest.Stats.MacroNodes++
				forest.Stats.HiddenKernelOps += n.KernelSteps
			}
		}

		var rootOffset *Vec2
		if layout != nil && layout.TreeOffsets != nil {
			if off, ok := layout.TreeOffsets[treeID]; ok {
				offCopy := off
				rootOffset = &offCopy
			} else if offByName, ok := layout.TreeOffsets[d.name]; ok {
				offCopy := offByName
				rootOffset = &offCopy
			}
		}

		usedList := make([]string, 0, len(b.usedLemmas))
		for lemName, targetNodeID := range b.usedLemmas {
			usedList = append(usedList, lemName)
			if fromID, ok := theoremTreeID[lemName]; ok && fromID != treeID {
				forest.LemmaLinks = append(forest.LemmaLinks, LemmaLink{
					ID:         fmt.Sprintf("lem_%s_%s", fromID, targetNodeID),
					FromTreeID: fromID,
					ToTreeID:   treeID,
					ToNodeID:   targetNodeID,
					LemmaName:  lemName,
				})
			}
		}

		for mv, nodeIDs := range b.metaOwners {
			if len(nodeIDs) >= 2 {
				for i := 0; i < len(nodeIDs)-1; i++ {
					forest.MetaLinks = append(forest.MetaLinks, MetaLink{
						ID:       fmt.Sprintf("meta_%s_%d", sanitizeID(mv), len(forest.MetaLinks)+1),
						MetaVar:  mv,
						FromNode: nodeIDs[i],
						ToNode:   nodeIDs[i+1],
						Reason:   fmt.Sprintf("Shared metavariable %s unified across sibling subgoals", mv),
					})
					forest.Stats.CoupledPairs++
				}
			}
		}

		forest.Trees = append(forest.Trees, DerivationTree{
			ID:         treeID,
			Name:       d.name,
			DeclKind:   d.kind,
			Statement:  goal,
			Status:     treeStatus,
			StartLine:  d.startLine,
			EndLine:    d.endLine,
			RootID:     rootID,
			RootOffset: rootOffset,
			Nodes:      b.nodes,
			Scopes:     b.scopes,
			UsedLemmas: usedList,
		})
	}

	forest.Stats.TotalTrees = len(forest.Trees)
	EnrichForestForEditingWithImports(forest, res.ImportedTheorems)
	forest.ParseTimeUs = time.Since(start).Microseconds()
	if forest.ParseTimeUs == 0 {
		forest.ParseTimeUs = 1
	}
	return forest
}

func scanDeclarations(source string) []declBlock {
	clean := StripEmbeddedLayout(source)
	rawLines := strings.Split(clean, "\n")
	var decls []declBlock

	inBlockComment := 0
	var cur *declBlock
	inByBody := false

	for idx, raw := range rawLines {
		lineNo := idx + 1
		trimmed := strings.TrimSpace(raw)

		// Track /- ... -/ block comments
		if strings.Contains(trimmed, "/-") {
			inBlockComment += strings.Count(trimmed, "/-")
		}
		if inBlockComment > 0 {
			if strings.Contains(trimmed, "-/") {
				inBlockComment -= strings.Count(trimmed, "-/")
				if inBlockComment < 0 {
					inBlockComment = 0
				}
			}
			continue
		}

		// Strip -- line comments
		if cIdx := strings.Index(raw, "--"); cIdx >= 0 {
			raw = raw[:cIdx]
			trimmed = strings.TrimSpace(raw)
		}
		if trimmed == "" {
			continue
		}

		// Ignore top-level directives and non-theorem commands
		if countIndent(raw) == 0 && (strings.HasPrefix(trimmed, "import ") ||
			strings.HasPrefix(trimmed, "open ") ||
			strings.HasPrefix(trimmed, "variable ") ||
			strings.HasPrefix(trimmed, "namespace ") ||
			strings.HasPrefix(trimmed, "section ") ||
			strings.HasPrefix(trimmed, "end ") ||
			strings.HasPrefix(trimmed, "universe ") ||
			strings.HasPrefix(trimmed, "set_option ") ||
			strings.HasPrefix(trimmed, "def ") ||
			strings.HasPrefix(trimmed, "abbrev ") ||
			strings.HasPrefix(trimmed, "structure ") ||
			strings.HasPrefix(trimmed, "inductive ") ||
			strings.HasPrefix(trimmed, "class ") ||
			strings.HasPrefix(trimmed, "instance ") ||
			strings.HasPrefix(trimmed, "axiom ") ||
			strings.HasPrefix(trimmed, "opaque ") ||
			strings.HasPrefix(trimmed, "#")) {
			if cur != nil {
				decls = append(decls, *cur)
				cur = nil
				inByBody = false
			}
			continue
		}

		if m := declHeaderRe.FindStringSubmatch(trimmed); m != nil && countIndent(raw) == 0 {
			if cur != nil {
				decls = append(decls, *cur)
			}
			name := m[2]
			if name == "" {
				name = fmt.Sprintf("example_%d", len(decls)+1)
			}
			rest := m[3]
			inByBody = false
			var inlineTac string
			if byIdx := findByAssign(rest); byIdx >= 0 {
				afterBy := strings.TrimSpace(rest[byIdx+len(":= by"):])
				rest = strings.TrimSpace(rest[:byIdx])
				inByBody = true
				if afterBy != "" {
					inlineTac = afterBy
				}
			} else if strings.HasSuffix(rest, ":=") {
				rest = strings.TrimSpace(strings.TrimSuffix(rest, ":="))
				inByBody = true
			}
			cur = &declBlock{
				kind:      m[1],
				name:      name,
				header:    rest,
				startLine: lineNo,
				endLine:   lineNo,
			}
			if inlineTac != "" {
				for _, seg := range splitSemicolonTactics(inlineTac) {
					cur.tactics = append(cur.tactics, tacticLine{
						lineNo: lineNo,
						indent: 2,
						text:   seg,
					})
				}
			}
			continue
		}

		if cur != nil {
			cur.endLine = lineNo
			if !inByBody {
				if byIdx := findByAssign(trimmed); byIdx >= 0 {
					before := strings.TrimSpace(trimmed[:byIdx])
					after := strings.TrimSpace(trimmed[byIdx+len(":= by"):])
					if before != "" {
						cur.header += " " + before
					}
					inByBody = true
					if after != "" {
						for _, seg := range splitSemicolonTactics(after) {
							cur.tactics = append(cur.tactics, tacticLine{
								lineNo: lineNo,
								indent: countIndent(raw) + 2,
								text:   seg,
							})
						}
					}
				} else if trimmed == "by" {
					inByBody = true
				} else {
					cur.header += " " + trimmed
				}
			} else {
				rawCol := countIndent(raw)
				ind := rawCol
				isBul := strings.HasPrefix(trimmed, "· ") || strings.HasPrefix(trimmed, ". ")
				cleanedTac := strings.TrimSpace(strings.TrimPrefix(strings.TrimPrefix(trimmed, "· "), ". "))
				if isBul {
					ind += 2
				}
				for sIdx, seg := range splitSemicolonTactics(cleanedTac) {
					cur.tactics = append(cur.tactics, tacticLine{
						lineNo:    lineNo,
						indent:    ind,
						bulletCol: rawCol,
						isBullet:  isBul && sIdx == 0,
						text:      seg,
					})
				}
			}
		}
	}

	if cur != nil {
		decls = append(decls, *cur)
	}
	return decls
}

func findByAssign(s string) int {
	loc := byAssignRe.FindStringIndex(s)
	if loc == nil {
		return -1
	}
	return loc[0]
}

func splitSemicolonTactics(s string) []string {
	parts := strings.Split(s, ";")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		p = strings.TrimSpace(p)
		if p != "" {
			out = append(out, p)
		}
	}
	return out
}

func countIndent(s string) int {
	n := 0
	for _, r := range s {
		if r == ' ' {
			n++
		} else if r == '\t' {
			n += 2
		} else {
			break
		}
	}
	return n
}

func parseSignature(header string) (params []Hypothesis, hyps []Hypothesis, goal string) {
	s := strings.TrimSpace(header)
	i := 0
	for i < len(s) {
		for i < len(s) && s[i] == ' ' {
			i++
		}
		if i >= len(s) {
			break
		}
		if s[i] == '(' || s[i] == '{' || s[i] == '[' {
			open := s[i]
			closeCh := byte(')')
			if open == '{' {
				closeCh = '}'
			} else if open == '[' {
				closeCh = ']'
			}
			depth := 1
			start := i + 1
			i++
			for i < len(s) && depth > 0 {
				if s[i] == open {
					depth++
				} else if s[i] == closeCh {
					depth--
				}
				i++
			}
			group := strings.TrimSpace(s[start : i-1])
			if colon := strings.Index(group, ":"); colon > 0 {
				names := strings.Fields(strings.TrimSpace(group[:colon]))
				typ := prettifyMath(strings.TrimSpace(group[colon+1:]))
				isSort := typ == "Prop" || typ == "Type" || strings.HasPrefix(typ, "Type ") || strings.HasPrefix(typ, "Set ") && open == '{'
				for _, nm := range names {
					h := Hypothesis{Name: nm, Type: typ}
					if isSort || open == '{' || open == '[' {
						params = append(params, h)
					} else {
						hyps = append(hyps, h)
					}
				}
			}
		} else if s[i] == ':' {
			goal = prettifyMath(strings.TrimSpace(s[i+1:]))
			return params, hyps, goal
		} else {
			i++
		}
	}
	if goal == "" {
		goal = prettifyMath(s)
	}
	return params, hyps, goal
}

type treeBuilder struct {
	treeID        string
	decl          declBlock
	knownTheorems map[string]string
	nodes         []*DerivationNode
	scopes        []ScopeBox
	usedLemmas    map[string]string
	metaOwners    map[string][]string
	layout        *SidecarLayout
	seq           int
	metaSeq       int
}

func (b *treeBuilder) newNode(parentID, branchLabel, path, goal, rawTactic, ruleName, ruleKind, status string, hyps, added []Hypothesis, depth, lineNo int) *DerivationNode {
	if path == "" {
		b.seq++
		path = fmt.Sprintf("n%d", b.seq)
	}
	id := fmt.Sprintf("%s_%s", b.treeID, path)
	hypsCopy := make([]Hypothesis, len(hyps))
	copy(hypsCopy, hyps)

	n := &DerivationNode{
		ID:          id,
		Path:        path,
		TreeID:      b.treeID,
		ParentID:    parentID,
		PremiseIDs:  []string{},
		BranchLabel: branchLabel,
		Goal:        prettifyMath(goal),
		Tactic:      prettifyMath(rawTactic),
		RawTactic:   rawTactic,
		RuleName:    ruleName,
		RuleKind:    ruleKind,
		Status:      status,
		Hypotheses:  hypsCopy,
		AddedHyps:   added,
		Depth:       depth,
		SourceLine:  lineNo,
	}

	if b.layout != nil {
		if b.layout.FoldedNodes != nil && b.layout.FoldedNodes[id] {
			n.Folded = true
		}
		if b.layout.NodeOffsets != nil {
			if off, ok := b.layout.NodeOffsets[id]; ok {
				offCopy := off
				n.PinOffset = &offCopy
			}
		}
	}

	// Track shared metavariables (?w, ?m1, etc.)
	for _, tok := range strings.FieldsFunc(n.Goal+" "+n.Tactic, func(r rune) bool {
		return r == ' ' || r == '(' || r == ')' || r == ',' || r == '⟨' || r == '⟩'
	}) {
		if strings.HasPrefix(tok, "?") && len(tok) > 1 {
			n.MetaVars = appendUnique(n.MetaVars, tok)
			b.metaOwners[tok] = appendUnique(b.metaOwners[tok], id)
		}
	}

	// Track cross-lemma usage
	for lemName := range b.knownTheorems {
		if lemName != b.decl.name && containsIdentifier(rawTactic, lemName) {
			b.usedLemmas[lemName] = id
		}
	}

	b.nodes = append(b.nodes, n)
	return n
}

func (b *treeBuilder) buildBlock(lines []tacticLine, hyps []Hypothesis, goal, parentID, branchLabel, path string, depth, fallbackLine int) string {
	if len(lines) == 0 {
		openNode := b.newNode(parentID, branchLabel, path, goal, "sorry", "open goal", "open", "open", hyps, nil, depth, fallbackLine)
		return openNode.ID
	}

	cur := lines[0]
	rest := lines[1:]
	txt := strings.TrimSpace(cur.text)

	// 1. Explicit sorry / admit
	if txt == "sorry" || txt == "admit" {
		n := b.newNode(parentID, branchLabel, path, goal, txt, "sorry", "open", "open", hyps, nil, depth, cur.lineNo)
		return n.ID
	}

	// 2. Closing axioms / exact / assumption / rfl / trivial / contradiction
	if strings.HasPrefix(txt, "exact ") || txt == "assumption" || txt == "rfl" || txt == "trivial" || txt == "contradiction" {
		rule := "exact"
		if !strings.HasPrefix(txt, "exact ") {
			rule = txt
		} else {
			arg := strings.TrimSpace(strings.TrimPrefix(txt, "exact "))
			rule = "exact " + truncateStr(prettifyMath(arg), 18)
		}
		n := b.newNode(parentID, branchLabel, path, goal, txt, rule, "axiom", "proven", hyps, nil, depth, cur.lineNo)
		return n.ID
	}

	// 3. Automation macro-tactics (simp, omega, aesop, linarith, ring, tauto, decide)
	if isMacroTactic(txt) && len(rest) == 0 {
		head := strings.Fields(txt)[0]
		steps := estimateMacroKernelSteps(head, goal)
		n := b.newNode(parentID, branchLabel, path, goal, txt, head, "macro", "proven", hyps, nil, depth, cur.lineNo)
		n.KernelSteps = steps
		return n.ID
	}

	// 4. intro / intros -> ScopeBox + stripped goal
	if strings.HasPrefix(txt, "intro ") || strings.HasPrefix(txt, "intros ") || txt == "intro" {
		names := strings.Fields(txt)[1:]
		if len(names) == 0 {
			names = []string{"h"}
		}
		nextGoal := goal
		added := []Hypothesis{}
		newHyps := append([]Hypothesis{}, hyps...)
		scopeLabels := []string{}
		hasForall := false

		for _, nm := range names {
			lhs, rhs, isForall, ok := peelGoalBinder(nextGoal, nm)
			if ok {
				if isForall {
					hasForall = true
				}
				nextGoal = rhs
				h := Hypothesis{Name: nm, Type: lhs, IsNew: true, Origin: "intro"}
				added = append(added, h)
				newHyps = append(newHyps, h)
				scopeLabels = append(scopeLabels, fmt.Sprintf("%s : %s", nm, lhs))
			} else {
				h := Hypothesis{Name: nm, Type: "Prop", IsNew: true, Origin: "intro"}
				added = append(added, h)
				newHyps = append(newHyps, h)
				scopeLabels = append(scopeLabels, nm)
			}
		}

		ruleSym := "→I"
		if hasForall {
			ruleSym = "∀I"
		}
		beforeCount := len(b.nodes)
		n := b.newNode(parentID, branchLabel, path, goal, txt, ruleSym, "intro", "proven", hyps, added, depth, cur.lineNo)
		childID := b.buildBlock(rest, newHyps, nextGoal, n.ID, "", path+"_0", depth+1, cur.lineNo)
		n.PremiseIDs = []string{childID}

		subIDs := make([]string, 0, len(b.nodes)-beforeCount)
		for i := beforeCount + 1; i < len(b.nodes); i++ {
			subIDs = append(subIDs, b.nodes[i].ID)
		}
		if len(subIDs) > 0 {
			b.scopes = append(b.scopes, ScopeBox{
				ID:        fmt.Sprintf("%s_scope_%d", b.treeID, len(b.scopes)+1),
				TreeID:    b.treeID,
				Label:     strings.Join(scopeLabels, ", "),
				AnchorID:  childID,
				NodeIDs:   subIDs,
				NestLevel: (depth % 3) + 1,
			})
		}
		return n.ID
	}

	// 5. `have h : T := by` (forward reasoning sub-derivation + main continuation!)
	if strings.HasPrefix(txt, "have ") {
		hName, hType, inlineTerm, isBy := parseHaveHeader(txt)
		n := b.newNode(parentID, branchLabel, path, goal, fmt.Sprintf("have %s : %s", hName, hType), "Have ("+hName+")", "structural", "proven", hyps, nil, depth, cur.lineNo)

		var subLines, mainLines []tacticLine
		if isBy {
			for i, l := range rest {
				if l.indent > cur.indent {
					subLines = append(subLines, l)
				} else {
					mainLines = rest[i:]
					break
				}
			}
		} else {
			if inlineTerm != "" {
				subLines = []tacticLine{{lineNo: cur.lineNo, indent: cur.indent + 2, text: "exact " + inlineTerm}}
			}
			mainLines = rest
		}

		premLemma := b.buildBlock(subLines, hyps, hType, n.ID, "have "+hName, path+"_0", depth+1, cur.lineNo)

		addedH := Hypothesis{Name: hName, Type: hType, IsNew: true, Origin: "have"}
		contHyps := append(append([]Hypothesis{}, hyps...), addedH)
		beforeCont := len(b.nodes)
		premMain := b.buildBlock(mainLines, contHyps, goal, n.ID, "in goal", path+"_1", depth+1, cur.lineNo)

		subIDs := []string{}
		for i := beforeCont; i < len(b.nodes); i++ {
			subIDs = append(subIDs, b.nodes[i].ID)
		}
		if len(subIDs) > 0 {
			b.scopes = append(b.scopes, ScopeBox{
				ID:        fmt.Sprintf("%s_scope_%d", b.treeID, len(b.scopes)+1),
				TreeID:    b.treeID,
				Label:     fmt.Sprintf("+ %s : %s", hName, prettifyMath(hType)),
				AnchorID:  premMain,
				NodeIDs:   subIDs,
				NestLevel: (depth % 3) + 1,
			})
		}

		n.PremiseIDs = []string{premLemma, premMain}
		return n.ID
	}

	// 6. `cases` / `rcases` / `induction` with `| tag vars =>` branches
	if strings.HasPrefix(txt, "cases ") || strings.HasPrefix(txt, "rcases ") || strings.HasPrefix(txt, "induction ") {
		headWord := strings.Fields(txt)[0]
		targetVar := extractCasesTarget(txt)
		branches := splitCaseBranches(rest, cur.indent)
		if len(branches) > 0 {
			ruleLabel := "∨E (" + targetVar + ")"
			if headWord == "induction" {
				ruleLabel = "Ind (" + targetVar + ")"
			}
			n := b.newNode(parentID, branchLabel, path, goal, txt, ruleLabel, "structural", "proven", hyps, nil, depth, cur.lineNo)
			targetHypType := lookupHypType(hyps, targetVar)
			leftDisj, rightDisj := splitBinaryOp(targetHypType, "∨")
			leftConj, rightConj := splitBinaryOp(targetHypType, "∧")
			exVar, exBody, isEx := peelExists(targetHypType)

			for bIdx, br := range branches {
				brHyps := append([]Hypothesis{}, hyps...)
				brGoal := goal
				var added []Hypothesis
				switch {
				case headWord == "induction" && strings.HasPrefix(br.tag, "zero"):
					brGoal = replaceIdent(goal, targetVar, "0")
				case headWord == "induction" && strings.HasPrefix(br.tag, "succ"):
					kName := "k"
					ihName := "ih"
					if len(br.vars) >= 1 {
						kName = br.vars[0]
					}
					if len(br.vars) >= 2 {
						ihName = br.vars[1]
					}
					ihType := replaceIdent(goal, targetVar, kName)
					added = []Hypothesis{
						{Name: kName, Type: "ℕ", IsNew: true, Origin: "induction"},
						{Name: ihName, Type: ihType, IsNew: true, Origin: "induction"},
					}
					brHyps = append(brHyps, added...)
					brGoal = replaceIdent(goal, targetVar, kName+" + 1")
				case leftConj != "" && rightConj != "" && len(br.vars) >= 2:
					added = []Hypothesis{
						{Name: br.vars[0], Type: leftConj, IsNew: true, Origin: "cases"},
						{Name: br.vars[1], Type: rightConj, IsNew: true, Origin: "cases"},
					}
					brHyps = append(brHyps, added...)
				case isEx && len(br.vars) >= 2:
					added = []Hypothesis{
						{Name: br.vars[0], Type: "term", IsNew: true, Origin: "cases"},
						{Name: br.vars[1], Type: replaceIdent(exBody, exVar, br.vars[0]), IsNew: true, Origin: "cases"},
					}
					brHyps = append(brHyps, added...)
				default:
					vName := "h_case"
					if len(br.vars) >= 1 {
						vName = br.vars[0]
					}
					vType := "Prop"
					if bIdx == 0 && leftDisj != "" {
						vType = leftDisj
					} else if bIdx == 1 && rightDisj != "" {
						vType = rightDisj
					}
					h := Hypothesis{Name: vName, Type: vType, IsNew: true, Origin: "cases"}
					added = []Hypothesis{h}
					brHyps = append(brHyps, h)
				}

				beforeBr := len(b.nodes)
				childID := b.buildBlock(br.body, brHyps, brGoal, n.ID, "| "+br.tag, fmt.Sprintf("%s_%d", path, bIdx), depth+1, br.lineNo)
				n.PremiseIDs = append(n.PremiseIDs, childID)

				if len(added) > 0 {
					subIDs := []string{}
					for k := beforeBr; k < len(b.nodes); k++ {
						subIDs = append(subIDs, b.nodes[k].ID)
					}
					lbls := []string{}
					for _, ah := range added {
						lbls = append(lbls, fmt.Sprintf("+ %s : %s", ah.Name, ah.Type))
					}
					b.scopes = append(b.scopes, ScopeBox{
						ID:        fmt.Sprintf("%s_scope_%d", b.treeID, len(b.scopes)+1),
						TreeID:    b.treeID,
						Label:     strings.Join(lbls, "  "),
						AnchorID:  childID,
						NodeIDs:   subIDs,
						NestLevel: (depth % 3) + 1,
					})
				}
			}
			return n.ID
		}
		// Zero-branch `cases h_false` (e.g. False elimination)
		if len(rest) == 0 {
			n := b.newNode(parentID, branchLabel, path, goal, txt, "⊥E ("+targetVar+")", "axiom", "proven", hyps, nil, depth, cur.lineNo)
			return n.ID
		}
	}

	// 7. `constructor` / `refine ⟨_, _⟩` / `exists ...` -> Binary split (∧I, ↔I, or ∃I with coupled metavariable!)
	if txt == "constructor" || strings.HasPrefix(txt, "refine ⟨") || strings.HasPrefix(txt, "use ") || strings.HasPrefix(txt, "exists ") {
		if strings.HasPrefix(txt, "use ") || strings.HasPrefix(txt, "exists ") {
			witness := strings.TrimSpace(strings.TrimPrefix(strings.TrimPrefix(txt, "use "), "exists "))
			varName, body, ok := peelExists(goal)
			nextGoal := goal
			if ok {
				nextGoal = replaceIdent(body, varName, witness)
			}
			if len(rest) == 0 {
				n := b.newNode(parentID, branchLabel, path, goal, txt, "∃I ("+prettifyMath(witness)+")", "axiom", "proven", hyps, nil, depth, cur.lineNo)
				return n.ID
			}
			n := b.newNode(parentID, branchLabel, path, goal, txt, "∃I (witness "+prettifyMath(witness)+")", "intro", "proven", hyps, nil, depth, cur.lineNo)
			childID := b.buildBlock(rest, hyps, nextGoal, n.ID, "", path+"_0", depth+1, cur.lineNo)
			n.PremiseIDs = []string{childID}
			return n.ID
		}

		// Check existential goal `∃ x, P ∧ Q` or `∃ x : T, Body` -> introduces coupled metavariable ?w!
		if varName, exBody, ok := peelExists(goal); ok {
			b.metaSeq++
			mv := fmt.Sprintf("?%s_%d", varName, b.metaSeq)
			instGoal := replaceIdent(exBody, varName, mv)
			n := b.newNode(parentID, branchLabel, path, goal, txt, "∃I ("+mv+")", "structural", "proven", hyps, nil, depth, cur.lineNo)
			bullets := splitBulletSubblocks(rest)
			if len(bullets) == 2 {
				p1 := b.buildBlock(bullets[0], hyps, "Witness "+mv, n.ID, "witness "+mv, path+"_0", depth+1, cur.lineNo)
				p2 := b.buildBlock(bullets[1], hyps, instGoal, n.ID, "spec "+mv, path+"_1", depth+1, cur.lineNo)
				n.PremiseIDs = []string{p1, p2}
			} else {
				childID := b.buildBlock(rest, hyps, instGoal, n.ID, "", path+"_0", depth+1, cur.lineNo)
				n.PremiseIDs = []string{childID}
			}
			return n.ID
		}

		// Conjunction `A ∧ B` or Iff `A ↔ B`
		g1, g2 := splitConjunctionOrIff(goal)
		bullets := splitBulletSubblocks(rest)
		cRule := "∧I"
		if strings.Contains(goal, "↔") {
			cRule = "↔I"
		}
		n := b.newNode(parentID, branchLabel, path, goal, txt, cRule, "structural", "proven", hyps, nil, depth, cur.lineNo)
		if len(bullets) >= 2 {
			p1 := b.buildBlock(bullets[0], hyps, g1, n.ID, "left", path+"_0", depth+1, cur.lineNo)
			p2 := b.buildBlock(bullets[1], hyps, g2, n.ID, "right", path+"_1", depth+1, cur.lineNo)
			n.PremiseIDs = []string{p1, p2}
		} else {
			mid := len(rest) / 2
			if mid == 0 && len(rest) > 0 {
				mid = 1
			}
			var b1, b2 []tacticLine
			if len(rest) > 0 {
				b1 = rest[:mid]
				b2 = rest[mid:]
			}
			p1 := b.buildBlock(b1, hyps, g1, n.ID, "left", path+"_0", depth+1, cur.lineNo)
			p2 := b.buildBlock(b2, hyps, g2, n.ID, "right", path+"_1", depth+1, cur.lineNo)
			n.PremiseIDs = []string{p1, p2}
		}
		return n.ID
	}

	// 8. `left` / `right` (Disjunction introduction ∨I₁ / ∨I₂)
	if txt == "left" || txt == "right" {
		lGoal, rGoal := splitBinaryOp(goal, "∨")
		nextGoal := goal
		ruleName := "∨I₁"
		if txt == "left" && lGoal != "" {
			nextGoal = lGoal
		} else if txt == "right" {
			ruleName = "∨I₂"
			if rGoal != "" {
				nextGoal = rGoal
			}
		}
		n := b.newNode(parentID, branchLabel, path, goal, txt, ruleName, "structural", "proven", hyps, nil, depth, cur.lineNo)
		childID := b.buildBlock(rest, hyps, nextGoal, n.ID, "", path+"_0", depth+1, cur.lineNo)
		n.PremiseIDs = []string{childID}
		return n.ID
	}

	// 9. `apply ...` -> Backward inference rule (1 or N premises, supports coupled metavariables!)
	if strings.HasPrefix(txt, "apply ") {
		arg := strings.TrimSpace(strings.TrimPrefix(txt, "apply "))
		headIdent := strings.Fields(arg)[0]
		premises := b.inferApplyPremises(headIdent, hyps, goal)
		n := b.newNode(parentID, branchLabel, path, goal, txt, "App ("+prettifyMath(arg)+")", "apply", "proven", hyps, nil, depth, cur.lineNo)

		if len(premises) == 0 && len(rest) == 0 {
			return n.ID
		}
		if len(premises) <= 1 {
			nextG := goal
			if len(premises) == 1 {
				nextG = premises[0]
			}
			childID := b.buildBlock(rest, hyps, nextG, n.ID, "", path+"_0", depth+1, cur.lineNo)
			n.PremiseIDs = []string{childID}
		} else {
			bullets := splitBulletSubblocks(rest)
			if (headIdent == "Exists.intro" || headIdent == "Exists.imp") && len(bullets) == 0 && len(premises) == 2 {
				cBody := b.buildBlock(rest, hyps, premises[1], n.ID, "", path+"_0", depth+1, cur.lineNo)
				uNode := b.newNode(n.ID, "", path+"_1", premises[0], "-- unified witness", "unify (?w)", "axiom", "proven", hyps, nil, depth+1, cur.lineNo)
				n.PremiseIDs = []string{cBody, uNode.ID}
				return n.ID
			}
			for pIdx, pg := range premises {
				var sub []tacticLine
				if pIdx < len(bullets) {
					sub = bullets[pIdx]
				} else if pIdx == 0 && len(bullets) == 0 {
					sub = rest
				}
				cID := b.buildBlock(sub, hyps, pg, n.ID, fmt.Sprintf("subgoal %d", pIdx+1), fmt.Sprintf("%s_%d", path, pIdx), depth+1, cur.lineNo)
				n.PremiseIDs = append(n.PremiseIDs, cID)
			}
		}
		return n.ID
	}

	// 10. `rw [...]` or intermediate rewrite / unfold / dsimp / calc step
	ruleKind := "rewrite"
	ruleName := truncateStr(prettifyMath(txt), 28)
	nextGoal := applyRewriteHint(txt, hyps, goal)
	if len(rest) == 0 {
		n := b.newNode(parentID, branchLabel, path, goal, txt, ruleName, ruleKind, "proven", hyps, nil, depth, cur.lineNo)
		return n.ID
	}
	n := b.newNode(parentID, branchLabel, path, goal, txt, ruleName, ruleKind, "proven", hyps, nil, depth, cur.lineNo)
	childID := b.buildBlock(rest, hyps, nextGoal, n.ID, "", path+"_0", depth+1, cur.lineNo)
	n.PremiseIDs = []string{childID}
	return n.ID
}

func (b *treeBuilder) syncStatusFromPremises(n *DerivationNode) {
	nodeMap := make(map[string]*DerivationNode, len(b.nodes))
	for _, item := range b.nodes {
		nodeMap[item.ID] = item
	}
	for _, pid := range n.PremiseIDs {
		if ch, ok := nodeMap[pid]; ok && ch.Status == "open" {
			n.Status = "open"
			return
		}
	}
}

func (b *treeBuilder) inferApplyPremises(ruleIdent string, hyps []Hypothesis, goal string) []string {
	if ruleIdent == "Exists.intro" || ruleIdent == "Exists.imp" {
		b.metaSeq++
		mv := fmt.Sprintf("?w_%d", b.metaSeq)
		if v, body, ok := peelExists(goal); ok {
			return []string{mv + " : term", replaceIdent(body, v, mv)}
		}
		return []string{mv + " : witness", "P " + mv}
	}
	if ruleIdent == "And.intro" {
		g1, g2 := splitConjunctionOrIff(goal)
		return []string{g1, g2}
	}

	typ := lookupHypType(hyps, ruleIdent)
	if typ == "" {
		typ = b.knownTheorems[ruleIdent]
	}
	if typ == "" {
		return []string{"Premise of " + ruleIdent}
	}

	// Peel quantifier prefix if any: `∀ x, A → B → C`
	work := typ
	if strings.HasPrefix(work, "∀ ") {
		if comma := strings.Index(work, ","); comma > 0 {
			b.metaSeq++
			mv := fmt.Sprintf("?m_%d", b.metaSeq)
			varsPart := strings.TrimSpace(strings.TrimPrefix(work[:comma], "∀"))
			if colon := strings.Index(varsPart, ":"); colon > 0 {
				varsPart = strings.TrimSpace(varsPart[:colon])
			}
			firstVar := strings.Fields(varsPart)[0]
			work = replaceIdent(strings.TrimSpace(work[comma+1:]), firstVar, mv)
		}
	}

	chain := splitTopLevelArrows(work)
	if len(chain) <= 1 {
		return nil
	}
	return chain[:len(chain)-1]
}

type caseBranch struct {
	tag    string
	vars   []string
	lineNo int
	body   []tacticLine
}

func splitCaseBranches(lines []tacticLine, parentIndent int) []caseBranch {
	var branches []caseBranch
	var cur *caseBranch
	for _, l := range lines {
		t := strings.TrimSpace(l.text)
		if strings.HasPrefix(t, "| ") || strings.HasPrefix(t, "|") {
			if cur != nil {
				branches = append(branches, *cur)
			}
			rest := strings.TrimSpace(strings.TrimPrefix(t, "|"))
			arrowIdx := strings.Index(rest, "=>")
			if arrowIdx < 0 {
				arrowIdx = strings.Index(rest, "↦")
			}
			header := rest
			inlineBody := ""
			if arrowIdx >= 0 {
				header = strings.TrimSpace(rest[:arrowIdx])
				inlineBody = strings.TrimSpace(rest[arrowIdx+2:])
			}
			fields := strings.Fields(header)
			tag := "case"
			var vars []string
			if len(fields) > 0 {
				tag = fields[0]
				vars = fields[1:]
			}
			cur = &caseBranch{tag: tag, vars: vars, lineNo: l.lineNo}
			if inlineBody != "" {
				cur.body = append(cur.body, tacticLine{lineNo: l.lineNo, indent: l.indent + 2, text: inlineBody})
			}
		} else if cur != nil && l.indent > parentIndent {
			cur.body = append(cur.body, l)
		}
	}
	if cur != nil {
		branches = append(branches, *cur)
	}
	return branches
}

func splitBulletSubblocks(lines []tacticLine) [][]tacticLine {
	if len(lines) == 0 {
		return nil
	}
	if lines[0].isBullet {
		targetCol := lines[0].bulletCol
		var groups [][]tacticLine
		var cur []tacticLine
		for i, l := range lines {
			if i > 0 && l.isBullet && l.bulletCol == targetCol {
				groups = append(groups, cur)
				cur = nil
			}
			cur = append(cur, l)
		}
		if len(cur) > 0 {
			groups = append(groups, cur)
		}
		if len(groups) > 1 {
			return groups
		}
		return nil
	}

	// Fallback when subgoals are written sequentially without explicit `·` bullets
	minInd := lines[0].indent
	for _, l := range lines {
		if l.indent < minInd {
			minInd = l.indent
		}
	}
	var groups [][]tacticLine
	var cur []tacticLine
	for i, l := range lines {
		prev := ""
		prevInd := 0
		if len(cur) > 0 {
			prev = cur[len(cur)-1].text
			prevInd = cur[len(cur)-1].indent
		}
		isClosingPrev := i > 0 && l.indent == minInd && prevInd == minInd && isTerminalTactic(prev)
		if isClosingPrev {
			groups = append(groups, cur)
			cur = nil
		}
		cur = append(cur, l)
	}
	if len(cur) > 0 {
		groups = append(groups, cur)
	}
	if len(groups) <= 1 {
		return nil
	}
	return groups
}

func isTerminalTactic(t string) bool {
	t = strings.TrimSpace(t)
	return strings.HasPrefix(t, "exact ") ||
		t == "assumption" ||
		t == "rfl" ||
		t == "trivial" ||
		t == "contradiction" ||
		t == "sorry" ||
		t == "admit" ||
		isMacroTactic(t)
}

func isMacroTactic(t string) bool {
	fields := strings.Fields(t)
	if len(fields) == 0 {
		return false
	}
	switch fields[0] {
	case "simp", "omega", "aesop", "linarith", "ring", "tauto", "decide", "norm_num":
		return true
	}
	return false
}

func estimateMacroKernelSteps(head, goal string) int {
	base := len(goal)*2 + 18
	switch head {
	case "omega":
		return base + 64
	case "aesop":
		return base + 92
	case "linarith":
		return base + 78
	case "simp":
		return base + 36
	default:
		return base + 24
	}
}

func parseHaveHeader(txt string) (name, typ, inlineTerm string, isBy bool) {
	rest := strings.TrimSpace(strings.TrimPrefix(txt, "have "))
	name = "h"
	typ = "Prop"
	if byIdx := findByAssign(rest); byIdx >= 0 {
		isBy = true
		rest = strings.TrimSpace(rest[:byIdx])
	} else if assignIdx := strings.Index(rest, ":="); assignIdx >= 0 {
		inlineTerm = strings.TrimSpace(rest[assignIdx+2:])
		rest = strings.TrimSpace(rest[:assignIdx])
	}
	if colon := strings.Index(rest, ":"); colon >= 0 {
		n := strings.TrimSpace(rest[:colon])
		if n != "" {
			name = n
		}
		typ = prettifyMath(strings.TrimSpace(rest[colon+1:]))
	}
	return name, typ, inlineTerm, isBy
}

func peelGoalBinder(goal, introName string) (lhs, rhs string, isForall, ok bool) {
	g := strings.TrimSpace(goal)
	if strings.HasPrefix(g, "∀ ") || strings.HasPrefix(g, "∀(") {
		if comma := strings.Index(g, ","); comma > 0 {
			binderStr := strings.TrimSpace(strings.TrimPrefix(g[:comma], "∀"))
			binderStr = strings.Trim(binderStr, "()")
			body := strings.TrimSpace(g[comma+1:])
			vType := "Type"
			origVar := introName
			if colon := strings.Index(binderStr, ":"); colon > 0 {
				vars := strings.Fields(strings.TrimSpace(binderStr[:colon]))
				vType = strings.TrimSpace(binderStr[colon+1:])
				if len(vars) > 0 {
					origVar = vars[0]
					if len(vars) > 1 {
						rem := "∀ (" + strings.Join(vars[1:], " ") + " : " + vType + "), " + body
						return vType, replaceIdent(rem, origVar, introName), true, true
					}
				}
			} else if fields := strings.Fields(binderStr); len(fields) > 0 {
				origVar = fields[0]
				if len(fields) > 1 {
					rem := "∀ " + strings.Join(fields[1:], " ") + ", " + body
					return "term", replaceIdent(rem, origVar, introName), true, true
				}
			}
			return vType, replaceIdent(body, origVar, introName), true, true
		}
	}

	chain := splitTopLevelArrows(g)
	if len(chain) >= 2 {
		return stripOuterParens(chain[0]), strings.Join(chain[1:], " → "), false, true
	}
	if strings.HasPrefix(g, "¬") {
		inner := strings.TrimSpace(strings.TrimPrefix(g, "¬"))
		return stripOuterParens(inner), "False", false, true
	}
	return "", g, false, false
}

func peelExists(goal string) (varName, body string, ok bool) {
	g := strings.TrimSpace(goal)
	if !strings.HasPrefix(g, "∃") {
		return "", g, false
	}
	comma := strings.Index(g, ",")
	if comma < 0 {
		return "", g, false
	}
	head := strings.TrimSpace(strings.TrimPrefix(g[:comma], "∃"))
	head = strings.Trim(head, "()")
	if colon := strings.Index(head, ":"); colon > 0 {
		head = strings.TrimSpace(head[:colon])
	}
	fields := strings.Fields(head)
	v := "x"
	if len(fields) > 0 {
		v = fields[0]
	}
	return v, strings.TrimSpace(g[comma+1:]), true
}

func splitTopLevelArrows(s string) []string {
	runes := []rune(s)
	depth := 0
	var parts []string
	start := 0
	for i := 0; i < len(runes); i++ {
		switch runes[i] {
		case '(', '[', '{', '⟨':
			depth++
		case ')', ']', '}', '⟩':
			if depth > 0 {
				depth--
			}
		case '→':
			if depth == 0 {
				parts = append(parts, strings.TrimSpace(string(runes[start:i])))
				start = i + 1
			}
		}
	}
	parts = append(parts, strings.TrimSpace(string(runes[start:])))
	return parts
}

func splitConjunctionOrIff(goal string) (string, string) {
	if l, r := splitBinaryOp(goal, "∧"); l != "" && r != "" {
		return l, r
	}
	if l, r := splitBinaryOp(goal, "↔"); l != "" && r != "" {
		return l + " → " + r, r + " → " + l
	}
	return goal + " (left)", goal + " (right)"
}

func splitBinaryOp(s, op string) (string, string) {
	g := stripOuterParens(strings.TrimSpace(s))
	runes := []rune(g)
	opRunes := []rune(op)
	depth := 0
	for i := 0; i <= len(runes)-len(opRunes); i++ {
		switch runes[i] {
		case '(', '[', '{', '⟨':
			depth++
		case ')', ']', '}', '⟩':
			if depth > 0 {
				depth--
			}
		default:
			if depth == 0 && string(runes[i:i+len(opRunes)]) == op {
				left := strings.TrimSpace(string(runes[:i]))
				right := strings.TrimSpace(string(runes[i+len(opRunes):]))
				return stripOuterParens(left), stripOuterParens(right)
			}
		}
	}
	return "", ""
}

func applyRewriteHint(tac string, hyps []Hypothesis, goal string) string {
	lb := strings.Index(tac, "[")
	rb := strings.Index(tac, "]")
	if lb < 0 || rb <= lb {
		return goal
	}
	items := strings.Split(tac[lb+1:rb], ",")
	cur := goal
	for _, rawItem := range items {
		item := strings.TrimSpace(rawItem)
		rev := false
		if strings.HasPrefix(item, "←") || strings.HasPrefix(item, "<-") {
			rev = true
			item = strings.TrimSpace(strings.TrimPrefix(strings.TrimPrefix(item, "←"), "<-"))
		}
		ht := lookupHypType(hyps, item)
		if eqIdx := strings.Index(ht, "="); eqIdx > 0 {
			lhs := strings.TrimSpace(ht[:eqIdx])
			rhs := strings.TrimSpace(ht[eqIdx+1:])
			if rev {
				lhs, rhs = rhs, lhs
			}
			cur = strings.ReplaceAll(cur, lhs, rhs)
		} else if item == "Nat.add_zero" {
			cur = strings.ReplaceAll(cur, " + 0", "")
		} else if item == "Nat.add_succ" {
			cur = strings.ReplaceAll(cur, "n + (k + 1)", "(n + k) + 1")
		}
	}
	return prettifyMath(cur)
}

func lookupHypType(hyps []Hypothesis, name string) string {
	for i := len(hyps) - 1; i >= 0; i-- {
		if hyps[i].Name == name {
			return hyps[i].Type
		}
	}
	return ""
}

func extractCasesTarget(tac string) string {
	rest := tac
	for _, kw := range []string{"cases ", "rcases ", "induction "} {
		rest = strings.TrimPrefix(rest, kw)
	}
	if wIdx := strings.Index(rest, " with"); wIdx > 0 {
		rest = rest[:wIdx]
	}
	fields := strings.Fields(rest)
	if len(fields) > 0 {
		return fields[len(fields)-1]
	}
	return "h"
}

func prettifyMath(s string) string {
	replacer := strings.NewReplacer(
		"<->", "↔",
		"->", "→",
		"\\to", "→",
		"\\iff", "↔",
		"/\\", "∧",
		"\\and", "∧",
		"\\/", "∨",
		"\\or", "∨",
		"forall ", "∀ ",
		"\\forall ", "∀ ",
		"exists ", "∃ ",
		"\\exists ", "∃ ",
		"\\neg ", "¬",
		"Nat", "ℕ",
		"Int", "ℤ",
		"Real", "ℝ",
		"<=", "≤",
		">=", "≥",
		"!=", "≠",
		"\\in", "∈",
		"\\subseteq", "⊆",
		"\\cap", "∩",
		"\\cup", "∪",
	)
	return strings.TrimSpace(replacer.Replace(s))
}

func stripOuterParens(s string) string {
	s = strings.TrimSpace(s)
	runes := []rune(s)
	if len(runes) >= 2 && runes[0] == '(' && runes[len(runes)-1] == ')' {
		depth := 0
		for i, r := range runes {
			if r == '(' {
				depth++
			} else if r == ')' {
				depth--
				if depth == 0 && i < len(runes)-1 {
					return s
				}
			}
		}
		return strings.TrimSpace(string(runes[1 : len(runes)-1]))
	}
	return s
}

func replaceIdent(expr, oldIdent, newVal string) string {
	re := regexp.MustCompile(`\b` + regexp.QuoteMeta(oldIdent) + `\b`)
	return re.ReplaceAllString(expr, newVal)
}

func containsIdentifier(haystack, ident string) bool {
	if ident == "" || !strings.Contains(haystack, ident) {
		return false
	}
	idx := 0
	for {
		pos := strings.Index(haystack[idx:], ident)
		if pos < 0 {
			return false
		}
		start := idx + pos
		end := start + len(ident)
		leftOK := start == 0 || !isIdentByte(haystack[start-1])
		rightOK := end == len(haystack) || !isIdentByte(haystack[end])
		if leftOK && rightOK {
			return true
		}
		idx = start + 1
	}
}

func isIdentByte(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_' || b == '\'' || b >= 0x80
}

func sanitizeID(s string) string {
	var b strings.Builder
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteRune('_')
		}
	}
	if b.Len() == 0 {
		return "anon"
	}
	return b.String()
}

func appendUnique(slice []string, item string) []string {
	for _, v := range slice {
		if v == item {
			return slice
		}
	}
	return append(slice, item)
}

func truncateStr(s string, maxLen int) string {
	r := []rune(s)
	if len(r) <= maxLen {
		return s
	}
	return string(r[:maxLen-1]) + "…"
}
