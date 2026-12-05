package lean

import (
	"context"
	"errors"
	"fmt"
	"sort"
	"strings"
)

// ErrStaleSourceHash indicates the client attempted to mutate an outdated ProofForest
// whose source no longer matches the un-elaborated editor text.
var ErrStaleSourceHash = errors.New("proof board is out of sync with un-elaborated source edits; press Elaborate (⌘↵) first")

type elaborateSourceFunc func(cleanSource string) (*ProofForest, error)

// MutateLeanProof executes a span-based proof mutation against a Lean 4 file
// using the default worker dispatcher.
func MutateLeanProof(req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error) {
	return MutateLeanProofWithDispatcher(
		context.Background(),
		DispatchContext{WorkspaceID: strings.TrimSpace(req.WorkspaceID)},
		DefaultWorkerDispatcher(),
		req,
		workspaceFiles,
	)
}

// MutateLeanProofWithDispatcher executes a span-based proof mutation against a Lean 4 file
// using `dispatcher` so queue fairness, waiting cancellation, and workspace soft affinity apply consistently.
func MutateLeanProofWithDispatcher(ctx context.Context, meta DispatchContext, dispatcher WorkerDispatcher, req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if dispatcher == nil {
		dispatcher = DefaultWorkerDispatcher()
	}
	if meta.WorkspaceID == "" {
		meta.WorkspaceID = strings.TrimSpace(req.WorkspaceID)
	}

	filename := strings.TrimSpace(req.Filename)
	if filename == "" {
		filename = DefaultLeanFilename
	}

	cleanSource := StripEmbeddedLayout(req.Source)
	if strings.TrimSpace(req.SourceHash) != "" {
		actualHash := ComputeSourceHash(cleanSource)
		if req.SourceHash != actualHash {
			return nil, ErrStaleSourceHash
		}
	}

	elabFn := func(src string) (*ProofForest, error) {
		return ElaborateLeanSourceWithDispatcher(ctx, meta, dispatcher, filename, src, workspaceFiles)
	}

	switch req.Operation {
	case "apply_tactic":
		return applyTacticMutation(elabFn, cleanSource, req)
	case "connect_lemma":
		return connectLemmaMutation(elabFn, filename, cleanSource, req, workspaceFiles)
	case "prune_node":
		return pruneNodeMutation(elabFn, cleanSource, req)
	case "add_theorem":
		return addTheoremMutation(elabFn, cleanSource, req)
	case "extract_lemma":
		return extractLemmaMutation(elabFn, cleanSource, req)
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

func connectLemmaMutation(elabFn elaborateSourceFunc, filename, cleanSource string, req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error) {
	lemmaName := strings.TrimSpace(req.DeclName)
	if lemmaName == "" {
		return nil, errors.New("source theorem name is required for connect_lemma")
	}
	curForest, err := elabFn(cleanSource)
	if err != nil {
		return nil, err
	}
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
	res, err := applyTacticMutationWithForest(elabFn, cleanSource, req, curForest)
	if err != nil {
		return nil, err
	}
	res.Summary = fmt.Sprintf("Connected `theorem %s` via `apply %s`", lemmaName, lemmaName)
	return res, nil
}

func applyTacticMutation(elabFn elaborateSourceFunc, cleanSource string, req MutateRequest) (*MutateResponse, error) {
	curForest, err := elabFn(cleanSource)
	if err != nil {
		return nil, err
	}
	return applyTacticMutationWithForest(elabFn, cleanSource, req, curForest)
}

func applyTacticMutationWithForest(elabFn elaborateSourceFunc, cleanSource string, req MutateRequest, curForest *ProofForest) (*MutateResponse, error) {
	var err error
	if curForest == nil {
		curForest, err = elabFn(cleanSource)
		if err != nil {
			return nil, err
		}
	}
	if curForest.EngineMode == "no-kernel" {
		return nil, errors.New("Lean 4 kernel is required for interactive proof editing")
	}

	tree, node := curForest.FindNode(req.NodeID)
	if tree == nil || node == nil {
		return nil, fmt.Errorf("target node %q not found in proof forest", req.NodeID)
	}
	if node.Status != "open" && node.Status != "error" {
		return nil, errors.New("selected sequent is already closed; reset it to `sorry` first to replace its proof")
	}

	tacticText, summary, err := resolveTacticTemplate(node, req)
	if err != nil {
		return nil, err
	}

	var directSpan *sorrySpan
	wasErrorNode := node.Status == "error"
	if wasErrorNode {
		subRange, ok := ComputeSubtreeRange(tree, node)
		if !ok || subRange == nil {
			return nil, errors.New("cannot replace errored tactic without a distinct syntax span")
		}
		resetIndent := subRange.StartCol - 1
		if resetIndent < 0 {
			resetIndent = 0
		}
		resetSrc, rErr := replaceByteRange(cleanSource, subRange.StartByte, subRange.EndByte, resetIndent, "sorry")
		if rErr != nil {
			return nil, rErr
		}
		cleanSource = resetSrc
		directSpan = &sorrySpan{
			startByte: subRange.StartByte,
			endByte:   subRange.StartByte + len("sorry"),
			indent:    resetIndent,
		}
	}

	// Automatically hoist any referenced theorem that currently sits below `tree` in `.lean`
	reorderedSource, reordered, hErr := ensureReferencedTheoremsPrecede(cleanSource, tree.Name, tree.StartLine, tacticText)
	if hErr != nil {
		return nil, hErr
	}
	if reordered {
		if wasErrorNode {
			curForest, err = elabFn(cleanSource)
			if err != nil {
				return nil, err
			}
		}
		reorderedForest, rErr := elabFn(reorderedSource)
		if rErr != nil {
			return nil, rErr
		}
		if countForestErrorDiagnostics(reorderedForest) > countForestErrorDiagnostics(curForest) {
			return nil, errors.New("cannot automatically reorder declarations without introducing scope or dependency errors; reorder declarations manually")
		}
		cleanSource = reorderedSource
		curForest = reorderedForest
		directSpan = nil
		tree, node = curForest.FindNode(req.NodeID)
		if tree == nil || node == nil {
			return nil, fmt.Errorf("target node %q lost after declaration reorder", req.NodeID)
		}
	}

	var srcWithHole string
	var span sorrySpan
	if directSpan != nil {
		srcWithHole = cleanSource
		span = *directSpan
	} else {
		srcWithHole, span, err = scaffoldHole(cleanSource, node.Hole)
		if err != nil {
			return nil, err
		}
	}

	candidateTactic, usedPreScaffold := maybePreScaffoldSubgoals(srcWithHole, span, node, req, tacticText)
	patched, err := replaceByteRange(srcWithHole, span.startByte, span.endByte, span.indent, candidateTactic)
	if err != nil {
		return nil, err
	}

	nextForest, err := elabFn(patched)
	if err != nil {
		return nil, err
	}

	if usedPreScaffold && treeHasError(nextForest, tree.Name) {
		rawPatched, rErr := replaceByteRange(srcWithHole, span.startByte, span.endByte, span.indent, tacticText)
		if rErr == nil {
			fallbackForest, fErr := elabFn(rawPatched)
			if fErr != nil {
				return nil, fErr
			}
			patched = rawPatched
			nextForest = fallbackForest
		}
	}

	// If the tactic succeeded without errors and left unsolved goals (without `sorry` tokens),
	// scaffold explicit `sorry` / `· sorry` placeholders at each enclosing block tail.
	if !treeHasError(nextForest, tree.Name) {
		if scaffolded, changed := scaffoldUnsolvedDescendants(patched, nextForest, node.ID); changed {
			nextForest, err = elabFn(scaffolded)
			if err != nil {
				return nil, err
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

func isStandaloneSorryLine(src string, span sorrySpan) bool {
	if span.startByte < 0 || span.endByte > len(src) || span.startByte > span.endByte {
		return false
	}
	lineStart := strings.LastIndexByte(src[:span.startByte], '\n') + 1
	lineEnd := len(src)
	if nl := strings.IndexByte(src[span.endByte:], '\n'); nl >= 0 {
		lineEnd = span.endByte + nl
	}
	prefix := strings.TrimSpace(src[lineStart:span.startByte])
	if prefix != "" && prefix != "·" && prefix != "." {
		return false
	}
	suffix := strings.TrimSpace(src[span.endByte:lineEnd])
	return suffix == "" || strings.HasPrefix(suffix, "--")
}

// maybePreScaffoldSubgoals appends explicit `sorry` / `· sorry` placeholders before elaboration
// for built-in rules whose remaining subgoal count is statically determined, avoiding a second
// kernel round-trip on typical whiteboard clicks (`intro`, `left`, `right`, `constructor`).
func maybePreScaffoldSubgoals(srcWithHole string, span sorrySpan, node *DerivationNode, req MutateRequest, tacticText string) (string, bool) {
	if node == nil || strings.ContainsAny(tacticText, "\n;") || !isStandaloneSorryLine(srcWithHole, span) {
		return tacticText, false
	}
	goalNorm := normalizeFormula(node.Goal)
	actID := strings.TrimSpace(req.ActionID)

	switch actID {
	case "intro", "intro_forall", "intro_neg":
		if strings.HasPrefix(tacticText, "intro ") &&
			(strings.HasPrefix(goalNorm, "∀") || strings.HasPrefix(goalNorm, "¬") || len(splitTopLevelArrows(goalNorm)) >= 2) {
			return tacticText + "\nsorry", true
		}
	case "left", "right":
		if tacticText == "left" || tacticText == "right" {
			if l, r := splitBinaryOp(goalNorm, "∨"); l != "" && r != "" {
				return tacticText + "\nsorry", true
			}
		}
	case "constructor_and":
		if tacticText == "constructor" {
			if l, r := splitBinaryOp(goalNorm, "∧"); l != "" && r != "" {
				return "constructor\n· sorry\n· sorry", true
			}
		}
	case "constructor_iff":
		if tacticText == "constructor" {
			if l, r := splitBinaryOp(goalNorm, "↔"); l != "" && r != "" {
				return "constructor\n· sorry\n· sorry", true
			}
		}
	}
	return tacticText, false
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

func countForestErrorDiagnostics(forest *ProofForest) int {
	if forest == nil {
		return 0
	}
	n := 0
	for _, d := range forest.Diagnostics {
		if d.Severity == "error" {
			n++
		}
	}
	return n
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

func pruneNodeMutation(elabFn elaborateSourceFunc, cleanSource string, req MutateRequest) (*MutateResponse, error) {
	curForest, err := elabFn(cleanSource)
	if err != nil {
		return nil, err
	}
	if curForest.EngineMode == "no-kernel" {
		return nil, errors.New("Lean 4 kernel is required for interactive proof editing")
	}

	tree, node := curForest.FindNode(req.NodeID)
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

	nextForest, err := elabFn(patched)
	if err != nil {
		return nil, err
	}
	selectedID := node.ID
	if _, found := nextForest.FindNode(selectedID); found == nil {
		selectedID = pickNextFocusNode(nextForest, tree.Name, "")
	}

	return &MutateResponse{
		Forest:         nextForest,
		Summary:        fmt.Sprintf("Reset `%s` back to open `sorry` goal", node.RuleName),
		SelectedNodeID: selectedID,
	}, nil
}

func addTheoremMutation(elabFn elaborateSourceFunc, cleanSource string, req MutateRequest) (*MutateResponse, error) {
	kind := strings.TrimSpace(req.DeclKind)
	if kind != "example" {
		kind = "theorem"
	}

	name := strings.TrimSpace(req.DeclName)
	if kind == "theorem" {
		if name == "" {
			return nil, errors.New("theorem name is required")
		}
		if !isValidLeanIdent(name) {
			return nil, fmt.Errorf("invalid Lean 4 identifier %q", name)
		}
		for _, existing := range scanScopedDeclarations(cleanSource, true, true) {
			if existing.nsPrefix == "" && existing.name == name {
				return nil, fmt.Errorf("a declaration named %q already exists in this file", name)
			}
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

	nextForest, err := elabFn(patched)
	if err != nil {
		return nil, err
	}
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

func extractLemmaMutation(elabFn elaborateSourceFunc, cleanSource string, req MutateRequest) (*MutateResponse, error) {
	curForest, err := elabFn(cleanSource)
	if err != nil {
		return nil, err
	}
	if curForest.EngineMode == "no-kernel" {
		return nil, errors.New("Lean 4 kernel is required for interactive proof editing")
	}

	tree, node := curForest.FindNode(req.NodeID)
	if tree == nil || node == nil {
		return nil, fmt.Errorf("target node %q not found", req.NodeID)
	}
	if node.Status != "open" {
		return nil, errors.New("only open subgoals can be extracted as a standalone lemma")
	}

	lemmaName := strings.TrimSpace(req.DeclName)
	if lemmaName == "" {
		lemmaName = suggestExtractedLemmaName(curForest, tree.Name)
	}
	if !isValidLeanIdent(lemmaName) {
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

	nextForest, err := elabFn(finalSource)
	if err != nil {
		return nil, err
	}
	createdTreeID := "tree_" + sanitizeTreeID(lemmaName)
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
			if isValidLeanIdent(candName) && candProp != "" {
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

func pickNextFocusNode(forest *ProofForest, treeName, editedNodeID string) string {
	if forest == nil {
		return ""
	}
	isErr := func(n *DerivationNode) bool { return n.Status == "error" }
	isOpen := func(n *DerivationNode) bool { return n.Status == "open" }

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
			if errNode := findFirstInSubtree(edited, byID, isErr); errNode != "" {
				return errNode
			}
			if openDesc := findFirstInSubtree(edited, byID, isOpen); openDesc != "" {
				return openDesc
			}
		}
		for _, n := range t.Nodes {
			if n.Status == "error" {
				return n.ID
			}
		}
		if root, ok := byID[t.RootID]; ok {
			if nextOpen := findFirstInSubtree(root, byID, isOpen); nextOpen != "" {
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

func findFirstInSubtree(cur *DerivationNode, byID map[string]*DerivationNode, pred func(*DerivationNode) bool) string {
	if cur == nil {
		return ""
	}
	if pred(cur) {
		return cur.ID
	}
	for _, pid := range cur.PremiseIDs {
		if ch, ok := byID[pid]; ok {
			if found := findFirstInSubtree(ch, byID, pred); found != "" {
				return found
			}
		}
	}
	return ""
}

func ensureReferencedTheoremsPrecede(cleanSource, targetThmName string, targetStartLine int, tacticSnippet string) (string, bool, error) {
	decls := scanScopedDeclarations(cleanSource, true, true)
	if len(decls) <= 1 {
		return cleanSource, false, nil
	}

	srcLines := strings.Split(cleanSource, "\n")
	targetIdx := -1
	for i, d := range decls {
		if d.kind != "theorem" && d.kind != "lemma" && d.kind != "example" {
			continue
		}
		if targetStartLine > 0 && targetStartLine >= d.startLine && targetStartLine <= d.endLine &&
			(d.name == targetThmName || d.qualName() == targetThmName || strings.HasPrefix(d.name, "example_")) {
			targetIdx = i
			break
		}
		if targetIdx < 0 && (d.name == targetThmName || d.qualName() == targetThmName) {
			targetIdx = i
		}
	}
	if targetIdx < 0 {
		return cleanSource, false, nil
	}

	targetDecl := decls[targetIdx]
	targetScope := targetDecl.scopeKey
	targetNs := targetDecl.nsPrefix
	targetQual := targetDecl.qualName()

	declSliceText := func(d declBlock) string {
		s := d.startLine - 1
		e := d.endLine
		if s < 0 {
			s = 0
		}
		if e > len(srcLines) {
			e = len(srcLines)
		}
		return strings.Join(srcLines[s:e], "\n")
	}

	// Symbols owned by each declaration index, scoped cleanly by namespace
	declSymbols := func(d declBlock) (qualSyms, localSyms []string) {
		q := d.qualName()
		if q != "" {
			qualSyms = append(qualSyms, q)
		}
		if d.name != "" {
			localSyms = append(localSyms, d.name)
			if short := shortDeclName(d.name); short != "" && short != d.name {
				localSyms = append(localSyms, short)
			}
		}
		for _, ctor := range d.ctorNames {
			localSyms = append(localSyms, ctor)
			if d.nsPrefix != "" {
				qualSyms = append(qualSyms, d.nsPrefix+"."+ctor)
			}
		}
		return qualSyms, localSyms
	}

	depsByIdx := map[int][]int{}
	depsByQual := map[string][]string{}
	for i, d := range decls {
		if d.name == "" || strings.HasPrefix(d.name, "example_") {
			continue
		}
		bodyText := declSliceText(d)
		seenDep := map[int]bool{}
		for j, other := range decls {
			if j == i || other.name == "" || strings.HasPrefix(other.name, "example_") {
				continue
			}
			qualSyms, localSyms := declSymbols(other)
			matched := false
			for _, qs := range qualSyms {
				if containsIdentifier(bodyText, qs) {
					matched = true
					break
				}
			}
			if !matched && (other.nsPrefix == d.nsPrefix || other.nsPrefix == "") {
				for _, ls := range localSyms {
					if containsIdentifier(bodyText, ls) {
						matched = true
						break
					}
				}
			}
			if matched {
				if !seenDep[j] {
					seenDep[j] = true
					depsByIdx[i] = append(depsByIdx[i], j)
				}
				if oq := other.qualName(); oq != "" && oq != d.qualName() {
					depsByQual[d.qualName()] = appendUnique(depsByQual[d.qualName()], oq)
				}
			}
		}
		sort.Ints(depsByIdx[i])
	}

	// Short names already declared above `targetIdx` in `targetNs` (or root) resolve upward without hoisting
	definedAboveInScope := map[string]bool{}
	for k := 0; k < targetIdx; k++ {
		if decls[k].nsPrefix == targetNs || decls[k].nsPrefix == "" {
			if decls[k].name != "" {
				definedAboveInScope[decls[k].name] = true
			}
		}
	}

	var directRefIdxs []int
	for i, d := range decls {
		if d.name == "" || strings.HasPrefix(d.name, "example_") {
			continue
		}
		candQual := d.qualName()
		if i == targetIdx {
			if containsIdentifier(tacticSnippet, candQual) || containsIdentifier(tacticSnippet, d.name) || containsIdentifier(tacticSnippet, shortDeclName(d.name)) {
				return "", false, fmt.Errorf("cannot apply %q recursively inside its own proof", d.name)
			}
			continue
		}

		matchedByQual := candQual != "" && containsIdentifier(tacticSnippet, candQual)
		matchedByLocal := !matchedByQual &&
			(d.nsPrefix == targetNs || d.nsPrefix == "") &&
			!(i > targetIdx && definedAboveInScope[d.name]) &&
			(containsIdentifier(tacticSnippet, d.name) || containsIdentifier(tacticSnippet, shortDeclName(d.name)))

		if matchedByQual || matchedByLocal {
			if treeTransitivelyCalls(candQual, targetQual, depsByQual) {
				return "", false, fmt.Errorf("cannot connect %q → %q: circular dependency (%s already depends on %s)", candQual, targetQual, candQual, targetQual)
			}
			directRefIdxs = append(directRefIdxs, i)
		}
	}
	sort.Ints(directRefIdxs)

	if len(directRefIdxs) == 0 {
		return cleanSource, false, nil
	}

	needHoist := map[int]bool{}
	var orderedHoist []int
	visited := map[int]bool{}
	var collectDFS func(idx int) error
	collectDFS = func(idx int) error {
		if visited[idx] || idx <= targetIdx {
			return nil
		}
		visited[idx] = true
		if decls[idx].scopeKey != targetScope {
			return fmt.Errorf("cannot automatically hoist %q across namespace/section boundary to precede %q; reorder declarations manually", decls[idx].qualName(), targetThmName)
		}
		for _, depIdx := range depsByIdx[idx] {
			if err := collectDFS(depIdx); err != nil {
				return err
			}
		}
		if !needHoist[idx] {
			needHoist[idx] = true
			orderedHoist = append(orderedHoist, idx)
		}
		return nil
	}
	for _, refIdx := range directRefIdxs {
		if err := collectDFS(refIdx); err != nil {
			return "", false, err
		}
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
	base := sanitizeLeanIdentFragment(baseTheorem) + "_lem"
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
	decls := scanDeclarationsWithOptions(cleanSource, true)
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
