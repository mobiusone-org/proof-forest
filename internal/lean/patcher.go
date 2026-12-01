package lean

import (
	"errors"
	"fmt"
	"regexp"
	"sort"
	"strings"
)

var leanIdentRe = regexp.MustCompile(`^[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'₀-₉α-ωΑ-Ω]*$`)

// ErrStaleSourceHash indicates the client attempted to mutate an outdated ProofForest
// whose source no longer matches the un-elaborated editor text.
var ErrStaleSourceHash = errors.New("proof board is out of sync with un-elaborated source edits; press Elaborate (⌘↵) first")

// MutateLeanProof executes a span-based proof mutation against a Lean 4 file
// using only two edit primitives (`replaceByteRange` and `scaffoldHole`) backed by kernel spans.
func MutateLeanProof(req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error) {
	filename := strings.TrimSpace(req.Filename)
	if filename == "" {
		filename = "Scratchpad.lean"
	}

	cleanSource := StripEmbeddedLayout(req.Source)
	if strings.TrimSpace(req.SourceHash) != "" {
		actualHash := ComputeSourceHash(cleanSource)
		if req.SourceHash != actualHash {
			return nil, ErrStaleSourceHash
		}
	}

	switch req.Operation {
	case "apply_tactic":
		return applyTacticMutation(filename, cleanSource, req, workspaceFiles)
	case "connect_lemma":
		return connectLemmaMutation(filename, cleanSource, req, workspaceFiles)
	case "prune_node":
		return pruneNodeMutation(filename, cleanSource, req, workspaceFiles)
	case "add_theorem":
		return addTheoremMutation(filename, cleanSource, req, workspaceFiles)
	case "extract_lemma":
		return extractLemmaMutation(filename, cleanSource, req, workspaceFiles)
	default:
		return nil, fmt.Errorf("unsupported proof mutation operation: %q", req.Operation)
	}
}

// replaceByteRange replaces `[startByte, endByte)` in `cleanSource` with `text`,
// indenting lines 2..N to `indent` (the 0-based visual column of the replaced span).
func replaceByteRange(cleanSource string, startByte, endByte, indent int, text string) (string, error) {
	if startByte < 0 || endByte < startByte || endByte > len(cleanSource) {
		return "", fmt.Errorf("invalid syntax byte range [%d..%d] (len=%d)", startByte, endByte, len(cleanSource))
	}
	if indent < 0 {
		indent = 0
	}
	lines := strings.Split(strings.TrimRight(text, "\n"), "\n")
	if len(lines) == 0 {
		return "", errors.New("empty replacement text")
	}
	pad := strings.Repeat(" ", indent)
	var b strings.Builder
	b.WriteString(lines[0])
	for _, ln := range lines[1:] {
		b.WriteByte('\n')
		if strings.TrimSpace(ln) != "" {
			b.WriteString(pad)
			b.WriteString(ln)
		}
	}
	return cleanSource[:startByte] + b.String() + cleanSource[endByte:], nil
}

type sorrySpan struct {
	startByte int
	endByte   int
	indent    int
}

// scaffoldHole ensures an open GoalHole has a concrete `sorry` token in `cleanSource`
// and returns the patched source together with the target `sorry` token's byte span and indent.
func scaffoldHole(cleanSource string, hole *GoalHole) (string, sorrySpan, error) {
	if hole == nil {
		return "", sorrySpan{}, errors.New("target goal has no editable syntax hole")
	}
	if hole.Kind == "sorry" {
		if hole.StartByte < 0 || hole.EndByte < hole.StartByte || hole.EndByte > len(cleanSource) {
			return "", sorrySpan{}, fmt.Errorf("invalid sorry byte range [%d..%d]", hole.StartByte, hole.EndByte)
		}
		return cleanSource, sorrySpan{
			startByte: hole.StartByte,
			endByte:   hole.EndByte,
			indent:    hole.Indent,
		}, nil
	}

	if hole.EndByte < 0 || hole.EndByte > len(cleanSource) {
		return "", sorrySpan{}, fmt.Errorf("invalid block tail position %d", hole.EndByte)
	}
	count := hole.GoalCount
	if count <= 0 {
		count = 1
	}
	targetIdx := hole.GoalIndex
	if targetIdx < 0 || targetIdx >= count {
		targetIdx = 0
	}

	indent := hole.Indent
	if indent < 0 {
		indent = 0
	}
	useBullets := hole.UseBullets || count >= 2
	pad := strings.Repeat(" ", indent)

	var ins strings.Builder
	var chosen sorrySpan
	for i := 0; i < count; i++ {
		ins.WriteByte('\n')
		ins.WriteString(pad)
		lineIndent := indent
		if useBullets {
			ins.WriteString("· ")
			lineIndent = indent + 2
		}
		sStart := hole.EndByte + ins.Len()
		ins.WriteString("sorry")
		sEnd := hole.EndByte + ins.Len()
		if i == targetIdx {
			chosen = sorrySpan{
				startByte: sStart,
				endByte:   sEnd,
				indent:    lineIndent,
			}
		}
	}

	patched := cleanSource[:hole.EndByte] + ins.String() + cleanSource[hole.EndByte:]
	return patched, chosen, nil
}

func connectLemmaMutation(filename, cleanSource string, req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error) {
	lemmaName := strings.TrimSpace(req.DeclName)
	if lemmaName == "" {
		return nil, errors.New("source theorem name is required for connect_lemma")
	}
	curForest := ElaborateLeanSourceWithWorkspace(filename, cleanSource, workspaceFiles)
	found := false
	for i := range curForest.Trees {
		if curForest.Trees[i].Name == lemmaName {
			found = true
			break
		}
	}
	if !found && len(workspaceFiles) > 0 {
		wsRes := ResolveWorkspaceImports(filename, cleanSource, workspaceFiles)
		for i := range wsRes.ImportedTheorems {
			if wsRes.ImportedTheorems[i].Name == lemmaName {
				found = true
				break
			}
		}
	}
	if !found {
		return nil, fmt.Errorf("theorem %q not found in proof forest", lemmaName)
	}

	req.Operation = "apply_tactic"
	req.ActionID = "lemma_" + lemmaName
	req.Tactic = "apply " + lemmaName
	res, err := applyTacticMutation(filename, cleanSource, req, workspaceFiles)
	if err != nil {
		return nil, err
	}
	res.Summary = fmt.Sprintf("Connected `theorem %s` via `apply %s`", lemmaName, lemmaName)
	return res, nil
}

func applyTacticMutation(filename, cleanSource string, req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error) {
	curForest := ElaborateLeanSourceWithWorkspace(filename, cleanSource, workspaceFiles)
	if curForest.EngineMode == "no-kernel" {
		return nil, errors.New("Lean 4 kernel is required for interactive proof editing")
	}

	tree, node := findNodeInForest(curForest, req.NodeID)
	if tree == nil || node == nil {
		return nil, fmt.Errorf("target node %q not found in proof forest", req.NodeID)
	}
	if node.RuleKind != "open" && node.Status != "open" && !node.HasError {
		return nil, errors.New("selected sequent is already closed; reset it to `sorry` first to replace its proof")
	}

	// If replacing an errored tactic step, first replace its subtree span with `sorry`
	if node.HasError && node.RuleKind != "open" {
		subRange, ok := ComputeSubtreeRange(tree, node)
		if !ok || subRange == nil {
			return nil, errors.New("cannot replace errored tactic without a distinct syntax span")
		}
		resetSrc, rErr := replaceByteRange(cleanSource, subRange.StartByte, subRange.EndByte, subRange.StartCol-1, "sorry")
		if rErr != nil {
			return nil, rErr
		}
		cleanSource = resetSrc
		curForest = ElaborateLeanSourceWithWorkspace(filename, cleanSource, workspaceFiles)
		tree, node = findNodeInForest(curForest, req.NodeID)
		if tree == nil || node == nil {
			return nil, fmt.Errorf("target node %q not found after resetting errored tactic", req.NodeID)
		}
	}

	tacticText, summary, err := resolveTacticTemplate(node, req)
	if err != nil {
		return nil, err
	}

	// Automatically hoist any referenced theorem that currently sits below `tree.Name` in `.lean`
	reorderedSource, reordered, hErr := ensureReferencedTheoremsPrecede(cleanSource, tree.Name, tacticText)
	if hErr != nil {
		return nil, hErr
	}
	if reordered {
		cleanSource = reorderedSource
		curForest = ElaborateLeanSourceWithWorkspace(filename, cleanSource, workspaceFiles)
		tree, node = findNodeInForest(curForest, req.NodeID)
		if tree == nil || node == nil {
			return nil, fmt.Errorf("target node %q lost after declaration reorder", req.NodeID)
		}
	}

	srcWithHole, span, err := scaffoldHole(cleanSource, node.Hole)
	if err != nil {
		return nil, err
	}

	patched, err := replaceByteRange(srcWithHole, span.startByte, span.endByte, span.indent, tacticText)
	if err != nil {
		return nil, err
	}

	nextForest := ElaborateLeanSourceWithWorkspace(filename, patched, workspaceFiles)

	// If the tactic succeeded without errors and left unsolved goals (without `sorry` tokens),
	// scaffold explicit `sorry` / `· sorry` placeholders at each enclosing block tail.
	if !treeHasError(nextForest, tree.Name) {
		if scaffolded, changed := scaffoldUnsolvedDescendants(patched, nextForest, node.ID); changed {
			nextForest = ElaborateLeanSourceWithWorkspace(filename, scaffolded, workspaceFiles)
		}
	}

	selectedID := pickNextFocusNode(nextForest, tree.Name, node.ID)
	return &MutateResponse{
		Forest:         nextForest,
		Summary:        summary,
		SelectedNodeID: selectedID,
	}, nil
}

func scaffoldUnsolvedDescendants(cleanSource string, forest *ProofForest, ancestorID string) (string, bool) {
	if forest == nil {
		return cleanSource, false
	}
	var holes []*GoalHole
	seenEnd := map[int]bool{}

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
		var walk func(n *DerivationNode)
		walk = func(n *DerivationNode) {
			if n.Hole != nil && n.Hole.Kind == "unsolved" && !seenEnd[n.Hole.EndByte] {
				seenEnd[n.Hole.EndByte] = true
				holes = append(holes, n.Hole)
			}
			for _, pid := range n.PremiseIDs {
				if ch, ok := byID[pid]; ok {
					walk(ch)
				}
			}
		}
		walk(root)
		break
	}

	if len(holes) == 0 {
		return cleanSource, false
	}

	// Apply from largest EndByte to smallest so earlier byte offsets remain untouched
	sort.Slice(holes, func(i, j int) bool {
		return holes[i].EndByte > holes[j].EndByte
	})

	cur := cleanSource
	changed := false
	for _, h := range holes {
		next, _, err := scaffoldHole(cur, h)
		if err == nil && next != cur {
			cur = next
			changed = true
		}
	}
	return cur, changed
}

func treeHasError(forest *ProofForest, treeName string) bool {
	if forest == nil {
		return false
	}
	for _, t := range forest.Trees {
		if t.Name == treeName {
			return t.Verdict == "error"
		}
	}
	return false
}

func pruneNodeMutation(filename, cleanSource string, req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error) {
	curForest := ElaborateLeanSourceWithWorkspace(filename, cleanSource, workspaceFiles)
	if curForest.EngineMode == "no-kernel" {
		return nil, errors.New("Lean 4 kernel is required for interactive proof editing")
	}

	tree, node := findNodeInForest(curForest, req.NodeID)
	if tree == nil || node == nil {
		return nil, fmt.Errorf("target node %q not found", req.NodeID)
	}

	subRange, ok := ComputeSubtreeRange(tree, node)
	if !ok || subRange == nil {
		return nil, errors.New("cannot reset tactic whose syntax overlaps another branch")
	}

	patched, err := replaceByteRange(cleanSource, subRange.StartByte, subRange.EndByte, subRange.StartCol-1, "sorry")
	if err != nil {
		return nil, err
	}

	nextForest := ElaborateLeanSourceWithWorkspace(filename, patched, workspaceFiles)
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

func addTheoremMutation(filename, cleanSource string, req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error) {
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

	nextForest := ElaborateLeanSourceWithWorkspace(filename, patched, workspaceFiles)
	var createdTreeID, selectedID string
	if len(nextForest.Trees) > 0 {
		last := nextForest.Trees[len(nextForest.Trees)-1]
		createdTreeID = last.ID
		selectedID = last.RootID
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

func extractLemmaMutation(filename, cleanSource string, req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error) {
	curForest := ElaborateLeanSourceWithWorkspace(filename, cleanSource, workspaceFiles)
	if curForest.EngineMode == "no-kernel" {
		return nil, errors.New("Lean 4 kernel is required for interactive proof editing")
	}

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
	lemmaDecl.WriteString(" := by\n  sorry\n\n")

	exactCall := "exact " + lemmaName
	if len(argNames) > 0 {
		exactCall += " " + strings.Join(argNames, " ")
	}

	// 1. Replace the open goal inside `tree` with `exact <lemmaName> <args...>`
	srcWithHole, span, err := scaffoldHole(cleanSource, node.Hole)
	if err != nil {
		return nil, err
	}
	stepSource, err := replaceByteRange(srcWithHole, span.startByte, span.endByte, span.indent, exactCall)
	if err != nil {
		return nil, err
	}

	// 2. Insert `lemmaDecl` immediately before `tree`'s declaration start byte
	insertByte := 0
	if tree.Range != nil && tree.Range.StartByte >= 0 && tree.Range.StartByte <= len(stepSource) {
		insertByte = tree.Range.StartByte
		// Step back to line start so indentation/preceding newline stays clean
		for insertByte > 0 && stepSource[insertByte-1] != '\n' {
			insertByte--
		}
	}
	finalSource := strings.TrimRight(stepSource[:insertByte]+lemmaDecl.String()+stepSource[insertByte:], " \t\n") + "\n"

	nextForest := ElaborateLeanSourceWithWorkspace(filename, finalSource, workspaceFiles)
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

func resolveTacticTemplate(node *DerivationNode, req MutateRequest) (tacticText string, summary string, err error) {
	actID := strings.TrimSpace(req.ActionID)
	rawTac := strings.TrimSpace(req.Tactic)
	input := strings.TrimSpace(req.UserInput)

	if actID == "have_cut" {
		if input == "" {
			return "", "", errors.New("intermediate cut proposition is required (e.g. `hq : Q`)")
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
		return fmt.Sprintf("have %s : %s := by\n  sorry\nsorry", hName, hProp),
			fmt.Sprintf("Introduced forward cut `have %s : %s`", hName, hProp), nil
	}

	if actID == "exists_witness" {
		if input == "" {
			return "", "", errors.New("witness term is required (e.g. `a₀` or `0`)")
		}
		return "exists " + input, fmt.Sprintf("Applied existential witness `exists %s`", input), nil
	}

	if rawTac == "" {
		return "", "", errors.New("tactic cannot be empty")
	}

	firstLine := strings.TrimSpace(strings.Split(rawTac, "\n")[0])
	return rawTac, fmt.Sprintf("Applied `%s`", firstLine), nil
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
		if edited, ok := byID[editedNodeID]; ok {
			if errNode := findFirstErrorInSubtree(edited, byID); errNode != "" {
				return errNode
			}
			if openDesc := findFirstOpenInSubtree(edited, byID); openDesc != "" {
				return openDesc
			}
		}
		for _, n := range t.Nodes {
			if n.HasError {
				return n.ID
			}
		}
		if root, ok := byID[t.RootID]; ok {
			if nextOpen := findFirstOpenInSubtree(root, byID); nextOpen != "" {
				return nextOpen
			}
		}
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
				out = append(out, fmt.Sprintf("{%s : %s}", p.Name, p.Type))
			}
		}
		return out
	}
	return nil
}
