package lean

import (
	"errors"
	"fmt"
	"regexp"
	"runtime"
	"strings"
)

var leanIdentRe = regexp.MustCompile(`^[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'₀-₉α-ωΑ-Ω]*$`)

// MutateLeanProof executes an interactive GUI proof mutation against a Lean 4 file,
// preserving layout metadata and verifying the result via the active Lean 4 kernel (or fallback).
func MutateLeanProof(req MutateRequest) (*MutateResponse, error) {
	filename := strings.TrimSpace(req.Filename)
	if filename == "" {
		filename = "Scratchpad.lean"
	}

	layout := req.Layout
	if layout == nil {
		layout = ExtractEmbeddedLayout(req.Source)
	}
	if layout == nil {
		layout = &SidecarLayout{Version: 1}
	}
	if layout.TreeOffsets == nil {
		layout.TreeOffsets = map[string]Vec2{}
	}

	cleanSource := StripEmbeddedLayout(req.Source)

	switch req.Operation {
	case "apply_tactic":
		return applyTacticMutation(filename, cleanSource, layout, req)
	case "connect_lemma":
		return connectLemmaMutation(filename, cleanSource, layout, req)
	case "prune_node":
		return pruneNodeMutation(filename, cleanSource, layout, req)
	case "add_theorem":
		return addTheoremMutation(filename, cleanSource, layout, req)
	case "extract_lemma":
		return extractLemmaMutation(filename, cleanSource, layout, req)
	default:
		return nil, fmt.Errorf("unsupported proof mutation operation: %q", req.Operation)
	}
}

func connectLemmaMutation(filename, cleanSource string, layout *SidecarLayout, req MutateRequest) (*MutateResponse, error) {
	lemmaName := strings.TrimSpace(req.DeclName)
	if lemmaName == "" {
		return nil, errors.New("source theorem name is required for connect_lemma")
	}
	curForest := ElaborateLeanSourceWithWorkspace(filename, cleanSource, layout, req.WorkspaceFiles)
	var lemmaTree *DerivationTree
	for i := range curForest.Trees {
		if curForest.Trees[i].Name == lemmaName {
			lemmaTree = &curForest.Trees[i]
			break
		}
	}
	if lemmaTree == nil && len(req.WorkspaceFiles) > 0 {
		wsRes := ResolveWorkspaceImports(filename, cleanSource, req.WorkspaceFiles)
		for i := range wsRes.ImportedTheorems {
			if wsRes.ImportedTheorems[i].Name == lemmaName {
				lemmaTree = &wsRes.ImportedTheorems[i]
				break
			}
		}
	}
	if lemmaTree == nil {
		return nil, fmt.Errorf("theorem %q not found in proof forest", lemmaName)
	}

	tac := "apply " + lemmaName
	if !hasLiveLeanKernel() {
		arity, _ := inspectTheoremForApply(*lemmaTree)
		tac = buildApplyScaffold(lemmaName, arity)
	}
	req.Operation = "apply_tactic"
	req.ActionID = "lemma_" + lemmaName
	req.Tactic = tac
	res, err := applyTacticMutation(filename, cleanSource, layout, req)
	if err != nil {
		return nil, err
	}
	res.Summary = fmt.Sprintf("Connected `theorem %s` via `apply %s`", lemmaName, lemmaName)
	return res, nil
}

func applyTacticMutation(filename, cleanSource string, layout *SidecarLayout, req MutateRequest) (*MutateResponse, error) {
	curForest := ElaborateLeanSourceWithWorkspace(filename, cleanSource, layout, req.WorkspaceFiles)
	tree, node := findNodeInForest(curForest, req.NodeID)
	if tree == nil || node == nil {
		return nil, fmt.Errorf("target node %q not found in proof forest", req.NodeID)
	}
	if node.RuleKind != "open" && node.Status != "open" && !node.HasError {
		return nil, errors.New("selected sequent is already justified; prune it to `sorry` first to replace its proof")
	}
	if node.HasError && node.RuleKind != "open" {
		if pruned, pErr := pruneSubtreeToSorry(cleanSource, tree.StartLine, tree.EndLine, node.SourceLine); pErr == nil {
			cleanSource = pruned
			curForest = ElaborateLeanSourceWithWorkspace(filename, cleanSource, layout, req.WorkspaceFiles)
			tree, node = findNodeInForest(curForest, req.NodeID)
			if tree == nil || node == nil {
				return nil, fmt.Errorf("target node %q not found after resetting errored tactic", req.NodeID)
			}
		}
	}

	lines, summary, isStructured, err := resolveTacticTemplate(node, req)
	if err != nil {
		return nil, err
	}

	// Automatically hoist any referenced theorem that currently sits below `tree.Name` in `.lean`
	// so bottom-up whiteboard theorems work regardless of creation order!
	reorderedSource, reordered, hErr := ensureReferencedTheoremsPrecede(cleanSource, tree.Name, strings.Join(lines, "\n"))
	if hErr != nil {
		return nil, hErr
	}
	if reordered {
		cleanSource = reorderedSource
		curForest = ElaborateLeanSourceWithWorkspace(filename, cleanSource, layout, req.WorkspaceFiles)
		tree, node = findNodeInForest(curForest, req.NodeID)
		if tree == nil || node == nil {
			return nil, fmt.Errorf("target node %q lost after declaration reorder", req.NodeID)
		}
	}

	patched, _, err := spliceLinesAtOpenGoal(cleanSource, tree.StartLine, tree.EndLine, node.SourceLine, lines)
	if err != nil {
		return nil, err
	}

	nextForest := ElaborateLeanSourceWithWorkspace(filename, patched, layout, req.WorkspaceFiles)

	// Kernel-guided subgoal scaffolding:
	// When the user enters a single-line or custom tactic (e.g. `apply h`, `constructor`, `rw [...]`, `simp`, `exists t`)
	// and a live Lean 4 kernel is active, inspect whether the tactic closed the goal (0 unsolved subgoals),
	// left 1 subgoal (`\nsorry`), or split into k >= 2 subgoals (`\n· sorry` x k)!
	if !isStructured && hasLiveLeanKernel() && !hasSyntaxErrors(nextForest.Diagnostics) {
		unsolved := countUnsolvedDescendants(nextForest, node.ID)
		if unsolved == 1 {
			withOne, _, sErr := spliceLinesAtOpenGoal(cleanSource, tree.StartLine, tree.EndLine, node.SourceLine, append(append([]string{}, lines...), "sorry"))
			if sErr == nil {
				nextForest = ElaborateLeanSourceWithWorkspace(filename, withOne, layout, req.WorkspaceFiles)
			}
		} else if unsolved >= 2 && unsolved <= 8 {
			bullets := append([]string{}, lines...)
			for i := 0; i < unsolved; i++ {
				bullets = append(bullets, "· sorry")
			}
			withBullets, _, sErr := spliceLinesAtOpenGoal(cleanSource, tree.StartLine, tree.EndLine, node.SourceLine, bullets)
			if sErr == nil {
				nextForest = ElaborateLeanSourceWithWorkspace(filename, withBullets, layout, req.WorkspaceFiles)
			}
		}
	}

	selectedID := pickNextFocusNode(nextForest, tree.Name, node.ID)
	return &MutateResponse{
		Forest:         nextForest,
		Summary:        summary,
		SelectedNodeID: selectedID,
	}, nil
}

func pruneNodeMutation(filename, cleanSource string, layout *SidecarLayout, req MutateRequest) (*MutateResponse, error) {
	curForest := ElaborateLeanSourceWithWorkspace(filename, cleanSource, layout, req.WorkspaceFiles)
	tree, node := findNodeInForest(curForest, req.NodeID)
	if tree == nil || node == nil {
		return nil, fmt.Errorf("target node %q not found", req.NodeID)
	}
	if node.SourceLine <= 0 {
		return nil, errors.New("cannot prune node without source line")
	}

	patched, err := pruneSubtreeToSorry(cleanSource, tree.StartLine, tree.EndLine, node.SourceLine)
	if err != nil {
		return nil, err
	}

	// Clean any stale folded flag on the pruned node
	if layout.FoldedNodes != nil {
		delete(layout.FoldedNodes, node.ID)
	}

	nextForest := ElaborateLeanSourceWithWorkspace(filename, patched, layout, req.WorkspaceFiles)
	selectedID := node.ID
	if _, found := findNodeInForest(nextForest, selectedID); found == nil {
		selectedID = pickNextFocusNode(nextForest, tree.Name, "")
	}

	return &MutateResponse{
		Forest:         nextForest,
		Summary:        fmt.Sprintf("Reset `%s` back to open `sorry` goal", node.RuleName),
		SelectedNodeID: selectedID,
	}, nil
}

func addTheoremMutation(filename, cleanSource string, layout *SidecarLayout, req MutateRequest) (*MutateResponse, error) {
	kind := strings.TrimSpace(req.DeclKind)
	if kind != "example" {
		kind = "theorem"
	}

	name := strings.TrimSpace(req.DeclName)
	if kind == "theorem" {
		if name == "" {
			return nil, errors.New("theorem name is required")
		}
		if !leanIdentRe.MatchString(name) {
			return nil, fmt.Errorf("invalid Lean 4 identifier %q", name)
		}
	}

	goal := strings.TrimSpace(req.Goal)
	if goal == "" {
		return nil, errors.New("goal proposition is required")
	}
	binders := strings.TrimSpace(req.Binders)

	var decl strings.Builder
	decl.WriteString(kind)
	if kind == "theorem" {
		decl.WriteString(" ")
		decl.WriteString(name)
	}
	if binders != "" {
		decl.WriteString(" ")
		decl.WriteString(binders)
	}
	decl.WriteString(" : ")
	decl.WriteString(goal)
	decl.WriteString(" := by\n  sorry\n")

	patched := strings.TrimRight(cleanSource, " \t\n") + "\n\n" + decl.String()

	if req.Position != nil && name != "" {
		layout.TreeOffsets[name] = *req.Position
	}

	nextForest := ElaborateLeanSourceWithWorkspace(filename, patched, layout, req.WorkspaceFiles)
	var createdTreeID, selectedID string
	if len(nextForest.Trees) > 0 {
		last := nextForest.Trees[len(nextForest.Trees)-1]
		createdTreeID = last.ID
		selectedID = last.RootID
		if req.Position != nil && last.Name != "" {
			layout.TreeOffsets[last.Name] = *req.Position
			ApplySidecarLayout(nextForest, layout)
		}
	}

	label := name
	if label == "" {
		label = "example"
	}
	return &MutateResponse{
		Forest:         nextForest,
		Summary:        fmt.Sprintf("Created %s `%s` on whiteboard", kind, label),
		SelectedNodeID: selectedID,
		CreatedTreeID:  createdTreeID,
	}, nil
}

func extractLemmaMutation(filename, cleanSource string, layout *SidecarLayout, req MutateRequest) (*MutateResponse, error) {
	curForest := ElaborateLeanSourceWithWorkspace(filename, cleanSource, layout, req.WorkspaceFiles)
	tree, node := findNodeInForest(curForest, req.NodeID)
	if tree == nil || node == nil {
		return nil, fmt.Errorf("target node %q not found", req.NodeID)
	}
	if node.RuleKind != "open" && node.Status != "open" {
		return nil, errors.New("only open subgoals can be extracted as a standalone lemma")
	}

	lemmaName := strings.TrimSpace(req.DeclName)
	if lemmaName == "" {
		lemmaName = suggestExtractedLemmaName(curForest, tree.Name)
	}
	if !leanIdentRe.MatchString(lemmaName) {
		return nil, fmt.Errorf("invalid lemma identifier %q", lemmaName)
	}
	for _, existing := range curForest.Trees {
		if existing.Name == lemmaName {
			return nil, fmt.Errorf("a theorem named %q already exists in this file", lemmaName)
		}
	}

	// Collect explicit context hypotheses in Γ with clean names
	explicitBinders := []string{}
	argNames := []string{}
	typeCorpus := node.Goal
	for _, h := range node.Hypotheses {
		if isUsableIdent(h.Name) {
			explicitBinders = append(explicitBinders, fmt.Sprintf("(%s : %s)", h.Name, h.Type))
			argNames = append(argNames, h.Name)
			typeCorpus += " " + h.Type
		}
	}

	// Collect implicit Sort/Type parameters from parent theorem header that appear in `typeCorpus`
	implicitBinders := extractNeededSortBinders(cleanSource, tree.Name, typeCorpus, argNames)

	var sigParts []string
	sigParts = append(sigParts, implicitBinders...)
	sigParts = append(sigParts, explicitBinders...)

	var lemmaDecl strings.Builder
	lemmaDecl.WriteString("theorem ")
	lemmaDecl.WriteString(lemmaName)
	if len(sigParts) > 0 {
		lemmaDecl.WriteString(" ")
		lemmaDecl.WriteString(strings.Join(sigParts, " "))
	}
	lemmaDecl.WriteString(" : ")
	lemmaDecl.WriteString(node.Goal)
	lemmaDecl.WriteString(" := by\n  sorry")

	exactCall := "exact " + lemmaName
	if len(argNames) > 0 {
		exactCall += " " + strings.Join(argNames, " ")
	}

	// 1. Replace the open goal inside `tree` with `exact <lemmaName> <args...>`
	stepSource, _, err := spliceLinesAtOpenGoal(cleanSource, tree.StartLine, tree.EndLine, node.SourceLine, []string{exactCall})
	if err != nil {
		return nil, err
	}

	// 2. Insert `lemmaDecl` immediately above `tree.StartLine` so Lean 4 can reference it in `tree`!
	srcLines := strings.Split(stepSource, "\n")
	insertIdx := tree.StartLine - 1
	if insertIdx < 0 {
		insertIdx = 0
	}
	if insertIdx > len(srcLines) {
		insertIdx = len(srcLines)
	}

	lemmaLines := strings.Split(lemmaDecl.String(), "\n")
	lemmaLines = append(lemmaLines, "")

	combined := make([]string, 0, len(srcLines)+len(lemmaLines))
	combined = append(combined, srcLines[:insertIdx]...)
	combined = append(combined, lemmaLines...)
	combined = append(combined, srcLines[insertIdx:]...)
	finalSource := strings.TrimRight(strings.Join(combined, "\n"), " \t\n") + "\n"

	if req.Position != nil {
		layout.TreeOffsets[lemmaName] = *req.Position
	}

	nextForest := ElaborateLeanSourceWithWorkspace(filename, finalSource, layout, req.WorkspaceFiles)
	createdTreeID := "tree_" + sanitizeID(lemmaName)
	selectedID := createdTreeID + "_r"
	for _, t := range nextForest.Trees {
		if t.Name == lemmaName {
			createdTreeID = t.ID
			selectedID = t.RootID
			break
		}
	}

	return &MutateResponse{
		Forest:         nextForest,
		Summary:        fmt.Sprintf("Extracted subgoal into `theorem %s` and linked via `%s`", lemmaName, exactCall),
		SelectedNodeID: selectedID,
		CreatedTreeID:  createdTreeID,
	}, nil
}

func resolveTacticTemplate(node *DerivationNode, req MutateRequest) (lines []string, summary string, isStructured bool, err error) {
	actID := strings.TrimSpace(req.ActionID)
	rawTac := strings.TrimSpace(req.Tactic)
	input := strings.TrimSpace(req.UserInput)

	if actID == "have_cut" {
		if input == "" {
			return nil, "", false, errors.New("intermediate cut proposition is required (e.g. `hq : Q`)")
		}
		used := map[string]bool{}
		for _, h := range node.Hypotheses {
			used[h.Name] = true
		}
		hName := freshIdent("h_cut", used)
		hProp := input
		if colon := strings.Index(input, ":"); colon > 0 {
			candName := strings.TrimSpace(input[:colon])
			candProp := strings.TrimSpace(input[colon+1:])
			if candName != "" && candProp != "" {
				hName = candName
				hProp = candProp
			}
		}
		return []string{
			fmt.Sprintf("have %s : %s := by", hName, hProp),
			"  sorry",
			"sorry",
		}, fmt.Sprintf("Introduced forward cut `have %s : %s`", hName, hProp), true, nil
	}

	if actID == "exists_witness" {
		if input == "" {
			return nil, "", false, errors.New("witness term is required (e.g. `a₀` or `0`)")
		}
		if hasLiveLeanKernel() {
			return []string{"exists " + input}, fmt.Sprintf("Applied existential witness `exists %s`", input), false, nil
		}
		return []string{"exists " + input, "sorry"}, fmt.Sprintf("Applied existential witness `exists %s`", input), true, nil
	}

	if rawTac == "" {
		return nil, "", false, errors.New("tactic cannot be empty")
	}

	if strings.Contains(rawTac, "\n") {
		parts := strings.Split(rawTac, "\n")
		first := strings.TrimSpace(parts[0])
		return parts, fmt.Sprintf("Applied `%s`", first), true, nil
	}

	// Single-line tactic (either from palette or custom input)
	head := strings.Fields(rawTac)[0]
	if head == "intro" || head == "intros" || head == "left" || head == "right" {
		return []string{rawTac, "sorry"}, fmt.Sprintf("Applied `%s`", rawTac), true, nil
	}

	if hasLiveLeanKernel() {
		return []string{rawTac}, fmt.Sprintf("Applied `%s`", rawTac), false, nil
	}

	// Portable AST fallback static expansion
	if isTerminalTactic(rawTac) {
		return []string{rawTac}, fmt.Sprintf("Closed goal with `%s`", rawTac), true, nil
	}
	if rawTac == "constructor" {
		return []string{"constructor", "· sorry", "· sorry"}, "Applied `constructor`", true, nil
	}
	return []string{rawTac, "sorry"}, fmt.Sprintf("Applied `%s`", rawTac), true, nil
}

// spliceLinesAtOpenGoal replaces an open `sorry` / `admit` (or appends under an unsolved header)
// while respecting Lean 4 indentation, `:= by`, `| tag =>`, and `· ` bullet alignment.
func spliceLinesAtOpenGoal(cleanSource string, declStart, declEnd, targetLine int, newLines []string) (string, int, error) {
	if len(newLines) == 0 {
		return cleanSource, targetLine, errors.New("empty replacement lines")
	}
	srcLines := strings.Split(cleanSource, "\n")
	if targetLine < 1 || targetLine > len(srcLines) {
		return "", 0, fmt.Errorf("source line %d out of range (1..%d)", targetLine, len(srcLines))
	}

	idx := targetLine - 1
	raw := srcLines[idx]
	codePart, _ := splitCodeAndLineComment(raw)
	trimmed := strings.TrimSpace(codePart)
	indent := countVisualIndent(raw)

	var replacement []string
	insertedFirstLine := targetLine

	switch {
	case findByAssign(codePart) >= 0 && (strings.HasSuffix(trimmed, "sorry") || strings.HasSuffix(trimmed, "admit") || strings.HasSuffix(trimmed, "by")):
		// Shape 1: `theorem foo : P := by sorry` or `theorem foo : P := by`
		byIdx := findByAssign(codePart)
		byEnd := byIdx + len(":= by")
		headerLine := strings.TrimRight(codePart[:byEnd], " \t")
		subPad := strings.Repeat(" ", indent+2)
		replacement = append(replacement, headerLine)
		for _, nl := range newLines {
			replacement = append(replacement, subPad+nl)
		}
		insertedFirstLine = targetLine + 1

	case strings.HasPrefix(trimmed, "|") && (strings.Contains(trimmed, "=>") || strings.Contains(trimmed, "↦")):
		// Shape 2: `| inr hq => sorry` or `| inr hq =>`
		arrowIdx := strings.Index(codePart, "=>")
		arrowLen := 2
		if arrowIdx < 0 {
			arrowIdx = strings.Index(codePart, "↦")
			arrowLen = len("↦")
		}
		branchHead := strings.TrimRight(codePart[:arrowIdx+arrowLen], " \t")
		subPad := strings.Repeat(" ", indent+2)
		replacement = append(replacement, branchHead)
		for _, nl := range newLines {
			replacement = append(replacement, subPad+nl)
		}
		insertedFirstLine = targetLine + 1

	case hasLeadingBullet(trimmed) && (isSorryAfterBullet(trimmed)):
		// Shape 3: `  · sorry` -> keep `  · ` on line 0 and align subsequent lines at `indent + 2`!
		bulletPad := strings.Repeat(" ", indent)
		contPad := strings.Repeat(" ", indent+2)
		replacement = append(replacement, bulletPad+"· "+newLines[0])
		for _, nl := range newLines[1:] {
			replacement = append(replacement, contPad+nl)
		}

	case trimmed == "sorry" || trimmed == "admit":
		// Shape 4: Plain indented `sorry` line
		pad := strings.Repeat(" ", indent)
		for _, nl := range newLines {
			replacement = append(replacement, pad+nl)
		}

	default:
		// Shape 5: Unsolved goal beneath an existing tactic line at `targetLine`
		subIndent := indent
		if hasLeadingBullet(trimmed) {
			subIndent = indent + 2
		}
		pad := strings.Repeat(" ", subIndent)
		replacement = append(replacement, raw)
		for _, nl := range newLines {
			replacement = append(replacement, pad+nl)
		}
		insertedFirstLine = targetLine + 1
	}

	out := make([]string, 0, len(srcLines)-1+len(replacement))
	out = append(out, srcLines[:idx]...)
	out = append(out, replacement...)
	out = append(out, srcLines[idx+1:]...)
	return strings.Join(out, "\n"), insertedFirstLine, nil
}

// pruneSubtreeToSorry replaces a tactic at `targetLine` and its enclosed sub-derivation block
// with `sorry`, keeping sibling `·` bullets and sibling `| tag =>` case branches intact.
func pruneSubtreeToSorry(cleanSource string, declStart, declEnd, targetLine int) (string, error) {
	srcLines := strings.Split(cleanSource, "\n")
	if targetLine < 1 || targetLine > len(srcLines) {
		return "", fmt.Errorf("line %d out of range", targetLine)
	}
	maxIdx := len(srcLines) - 1
	if declEnd > 0 && declEnd-1 < maxIdx {
		maxIdx = declEnd - 1
	}

	idx := targetLine - 1
	raw := srcLines[idx]
	codePart, _ := splitCodeAndLineComment(raw)
	trimmed := strings.TrimSpace(codePart)
	indent := countVisualIndent(raw)

	// Case A: Inline `:= by <tactic>` on declaration header line
	if byIdx := findByAssign(codePart); byIdx >= 0 && countVisualIndent(raw) == 0 {
		byEnd := byIdx + len(":= by")
		headerLine := strings.TrimRight(codePart[:byEnd], " \t")
		replacement := []string{headerLine, "  sorry"}
		out := make([]string, 0, len(srcLines))
		out = append(out, srcLines[:idx]...)
		out = append(out, replacement...)
		out = append(out, srcLines[maxIdx+1:]...)
		return strings.Join(out, "\n"), nil
	}

	// Case B: Focused bullet `  · <tactic>` -> replace everything inside this bullet block with `  · sorry`
	if hasLeadingBullet(trimmed) {
		endIdx := idx
		for j := idx + 1; j <= maxIdx; j++ {
			jCode, _ := splitCodeAndLineComment(srcLines[j])
			jTrim := strings.TrimSpace(jCode)
			if jTrim == "" {
				continue
			}
			jInd := countVisualIndent(srcLines[j])
			if jInd > indent {
				endIdx = j
			} else {
				break
			}
		}
		sorryLine := strings.Repeat(" ", indent) + "· sorry"
		out := make([]string, 0, len(srcLines))
		out = append(out, srcLines[:idx]...)
		out = append(out, sorryLine)
		out = append(out, srcLines[endIdx+1:]...)
		return strings.Join(out, "\n"), nil
	}

	// Case C: Standard tactic line inside `by`, `have := by`, `· `, or `| tag =>`
	endIdx := idx
	for j := idx + 1; j <= maxIdx; j++ {
		jCode, _ := splitCodeAndLineComment(srcLines[j])
		jTrim := strings.TrimSpace(jCode)
		if jTrim == "" {
			continue
		}
		jInd := countVisualIndent(srcLines[j])
		if jInd < indent {
			break
		}
		if jInd == indent && (strings.HasPrefix(jTrim, "|") || hasLeadingBullet(jTrim)) {
			break
		}
		endIdx = j
	}

	sorryLine := strings.Repeat(" ", indent) + "sorry"
	out := make([]string, 0, len(srcLines))
	out = append(out, srcLines[:idx]...)
	out = append(out, sorryLine)
	out = append(out, srcLines[endIdx+1:]...)
	return strings.Join(out, "\n"), nil
}

func findNodeInForest(forest *ProofForest, nodeID string) (*DerivationTree, *DerivationNode) {
	if forest == nil || nodeID == "" {
		return nil, nil
	}
	for i := range forest.Trees {
		t := &forest.Trees[i]
		for _, n := range t.Nodes {
			if n.ID == nodeID {
				return t, n
			}
		}
	}
	return nil, nil
}

func countUnsolvedDescendants(forest *ProofForest, ancestorID string) int {
	if forest == nil {
		return 0
	}
	for i := range forest.Trees {
		t := &forest.Trees[i]
		byID := make(map[string]*DerivationNode, len(t.Nodes))
		for _, n := range t.Nodes {
			byID[n.ID] = n
		}
		root, ok := byID[ancestorID]
		if !ok {
			continue
		}
		count := 0
		var walk func(n *DerivationNode)
		walk = func(n *DerivationNode) {
			if n.Tactic == "unsolved" || n.RawTactic == "-- unsolved goal" {
				count++
			}
			for _, pid := range n.PremiseIDs {
				if ch, ok := byID[pid]; ok {
					walk(ch)
				}
			}
		}
		walk(root)
		return count
	}
	return 0
}

func pickNextFocusNode(forest *ProofForest, treeName, editedNodeID string) string {
	if forest == nil {
		return ""
	}
	for i := range forest.Trees {
		t := &forest.Trees[i]
		if t.Name != treeName {
			continue
		}
		byID := make(map[string]*DerivationNode, len(t.Nodes))
		for _, n := range t.Nodes {
			byID[n.ID] = n
		}
		// 0. If the edited step (or a descendant) triggered a Lean kernel error, keep focus right there!
		if edited, ok := byID[editedNodeID]; ok {
			if errNode := findFirstErrorInSubtree(edited, byID); errNode != "" {
				return errNode
			}
			// 1. Prefer the first open descendant spawned under `editedNodeID`
			if openDesc := findFirstOpenInSubtree(edited, byID); openDesc != "" {
				return openDesc
			}
		}
		// If the theorem itself has an error attached to another node, focus that error node
		for _, n := range t.Nodes {
			if n.HasError {
				return n.ID
			}
		}
		// 2. Otherwise step automatically to the next open goal anywhere in the same theorem!
		if root, ok := byID[t.RootID]; ok {
			if nextOpen := findFirstOpenInSubtree(root, byID); nextOpen != "" {
				return nextOpen
			}
		}
		// 3. Theorem is completely proven! Keep focus on `editedNodeID` (or `t.RootID`).
		if _, ok := byID[editedNodeID]; ok {
			return editedNodeID
		}
		return t.RootID
	}
	return editedNodeID
}

func findFirstErrorInSubtree(cur *DerivationNode, byID map[string]*DerivationNode) string {
	if cur == nil {
		return ""
	}
	if cur.HasError {
		return cur.ID
	}
	for _, pid := range cur.PremiseIDs {
		if ch, ok := byID[pid]; ok {
			if found := findFirstErrorInSubtree(ch, byID); found != "" {
				return found
			}
		}
	}
	return ""
}

// ensureReferencedTheoremsPrecede checks if `tacticSnippet` inside `targetThmName` references
// any theorem declared later in `cleanSource`. If no dependency cycle exists, it hoists those
// theorem declaration blocks (and any transitive dependencies also below `targetThmName`)
// cleanly above `targetThmName` so Lean 4 accepts the bottom-up proof without forward-ref errors.
func ensureReferencedTheoremsPrecede(cleanSource, targetThmName, tacticSnippet string) (string, bool, error) {
	decls := scanDeclarations(cleanSource)
	if len(decls) <= 1 {
		return cleanSource, false, nil
	}

	srcLines := strings.Split(cleanSource, "\n")
	declIdxByName := map[string]int{}
	for i, d := range decls {
		if d.name != "" && !strings.HasPrefix(d.name, "example_") {
			declIdxByName[d.name] = i
		}
	}

	targetIdx, ok := declIdxByName[targetThmName]
	if !ok {
		return cleanSource, false, nil
	}

	// Build full identifier dependency graph across declarations: `a` -> theorems referenced inside `a`
	deps := map[string][]string{}
	for _, d := range decls {
		if d.name == "" {
			continue
		}
		s := d.startLine - 1
		e := d.endLine
		if s < 0 {
			s = 0
		}
		if e > len(srcLines) {
			e = len(srcLines)
		}
		bodyText := strings.Join(srcLines[s:e], "\n")
		for candName := range declIdxByName {
			if candName != d.name && containsIdentifier(bodyText, candName) {
				deps[d.name] = appendUnique(deps[d.name], candName)
			}
		}
	}

	// Identify theorems referenced by `tacticSnippet`
	directRefs := []string{}
	for candName := range declIdxByName {
		if candName == targetThmName {
			if containsIdentifier(tacticSnippet, candName) {
				return "", false, fmt.Errorf("cannot apply %q recursively inside its own proof", candName)
			}
			continue
		}
		if containsIdentifier(tacticSnippet, candName) {
			if treeTransitivelyCalls(candName, targetThmName, deps) {
				return "", false, fmt.Errorf("cannot connect %q → %q: circular dependency (%s already depends on %s)", candName, targetThmName, candName, targetThmName)
			}
			directRefs = append(directRefs, candName)
		}
	}

	if len(directRefs) == 0 {
		return cleanSource, false, nil
	}

	// Collect all declarations currently after `targetIdx` that must precede `targetThmName`,
	// ordered topologically (dependencies first).
	needHoist := map[string]bool{}
	var orderedHoist []int
	visited := map[string]bool{}
	var collectDFS func(name string)
	collectDFS = func(name string) {
		if visited[name] {
			return
		}
		visited[name] = true
		idx, exists := declIdxByName[name]
		if !exists || idx <= targetIdx {
			return
		}
		for _, dep := range deps[name] {
			collectDFS(dep)
		}
		if !needHoist[name] {
			needHoist[name] = true
			orderedHoist = append(orderedHoist, idx)
		}
	}
	for _, ref := range directRefs {
		collectDFS(ref)
	}

	if len(orderedHoist) == 0 {
		return cleanSource, false, nil
	}

	// Compute exact line slices `[spanStart, spanEnd]` (0-indexed inclusive) including leading `--` comments
	spanStart := func(d declBlock) int {
		s := d.startLine - 1
		for s > 0 {
			prev := strings.TrimSpace(srcLines[s-1])
			if strings.HasPrefix(prev, "--") {
				s--
			} else {
				break
			}
		}
		return s
	}

	removedLine := make([]bool, len(srcLines))
	var hoistedBlocks []string
	for _, dIdx := range orderedHoist {
		d := decls[dIdx]
		s := spanStart(d)
		e := d.endLine - 1
		if e >= len(srcLines) {
			e = len(srcLines) - 1
		}
		hoistedBlocks = append(hoistedBlocks, strings.Join(srcLines[s:e+1], "\n"))
		for k := s; k <= e; k++ {
			removedLine[k] = true
		}
		// Also strip a single trailing blank line to avoid double gaps
		if e+1 < len(srcLines) && strings.TrimSpace(srcLines[e+1]) == "" {
			removedLine[e+1] = true
		}
	}

	targetInsertLine := spanStart(decls[targetIdx])
	var outLines []string
	for i := 0; i < len(srcLines); i++ {
		if i == targetInsertLine {
			for _, blk := range hoistedBlocks {
				outLines = append(outLines, blk, "")
			}
		}
		if !removedLine[i] {
			outLines = append(outLines, srcLines[i])
		}
	}

	rebuilt := strings.TrimRight(strings.Join(outLines, "\n"), " \t\n") + "\n"
	return rebuilt, true, nil
}

func findFirstOpenInSubtree(cur *DerivationNode, byID map[string]*DerivationNode) string {
	if cur == nil {
		return ""
	}
	if cur.RuleKind == "open" || cur.Status == "open" {
		return cur.ID
	}
	for _, pid := range cur.PremiseIDs {
		if ch, ok := byID[pid]; ok {
			if found := findFirstOpenInSubtree(ch, byID); found != "" {
				return found
			}
		}
	}
	return ""
}

func suggestExtractedLemmaName(forest *ProofForest, baseTheorem string) string {
	existing := map[string]bool{}
	for _, t := range forest.Trees {
		existing[t.Name] = true
	}
	base := sanitizeID(baseTheorem) + "_lem"
	if !existing[base] {
		return base
	}
	for i := 2; i < 100; i++ {
		cand := fmt.Sprintf("%s_%d", base, i)
		if !existing[cand] {
			return cand
		}
	}
	return base + "_sub"
}

func extractNeededSortBinders(cleanSource, theoremName, typeCorpus string, explicitArgNames []string) []string {
	explicitSet := map[string]bool{}
	for _, a := range explicitArgNames {
		explicitSet[a] = true
	}
	decls := scanDeclarations(cleanSource)
	for _, d := range decls {
		if d.name != theoremName {
			continue
		}
		params, _, _ := parseSignature(d.header)
		if len(params) == 0 {
			return nil
		}
		var out []string
		for _, p := range params {
			if explicitSet[p.Name] {
				continue
			}
			if containsIdentifier(typeCorpus, p.Name) {
				out = append(out, fmt.Sprintf("{%s : %s}", p.Name, unprettifyLeanSort(p.Type)))
			}
		}
		return out
	}
	return nil
}

func unprettifyLeanSort(t string) string {
	s := strings.ReplaceAll(t, "ℕ", "Nat")
	s = strings.ReplaceAll(s, "ℤ", "Int")
	return s
}

func hasLiveLeanKernel() bool {
	st := DetectLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
	return st.LeanDetected && st.EngineMode != "portable-ast-fallback"
}

func hasSyntaxErrors(diags []Diagnostic) bool {
	for _, d := range diags {
		if d.Severity == "error" && (strings.Contains(d.Message, "unexpected") || strings.Contains(d.Message, "expected")) {
			return true
		}
	}
	return false
}

func splitCodeAndLineComment(raw string) (code, comment string) {
	if idx := strings.Index(raw, "--"); idx >= 0 {
		return raw[:idx], raw[idx:]
	}
	return raw, ""
}

func countVisualIndent(s string) int {
	cols := 0
	for _, r := range s {
		if r == ' ' {
			cols++
		} else if r == '\t' {
			cols += 2
		} else {
			break
		}
	}
	return cols
}

func hasLeadingBullet(trimmed string) bool {
	return strings.HasPrefix(trimmed, "· ") || trimmed == "·" || strings.HasPrefix(trimmed, ". ")
}

func isSorryAfterBullet(trimmed string) bool {
	rest := strings.TrimSpace(strings.TrimPrefix(strings.TrimPrefix(strings.TrimPrefix(trimmed, "·"), "."), " "))
	return rest == "sorry" || rest == "admit" || rest == ""
}
