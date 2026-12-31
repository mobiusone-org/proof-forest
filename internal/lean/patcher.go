// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package lean

import (
	"context"
	"errors"
	"fmt"
	"sort"
	"strings"
	"unicode/utf8"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

func isASCIIWhitespace(b byte) bool {
	return b == ' ' || b == '\t' || b == '\r' || b == '\n'
}

func runeIndentAtByte(cleanSource string, byteOffset int) int {
	if byteOffset <= 0 {
		return 0
	}
	if byteOffset > len(cleanSource) {
		byteOffset = len(cleanSource)
	}
	lineStart := strings.LastIndexByte(cleanSource[:byteOffset], '\n') + 1
	return utf8.RuneCountInString(cleanSource[lineStart:byteOffset])
}

func canonicalTreeIdentity(tree *DerivationTree) string {
	if tree == nil {
		return ""
	}
	if tree.QualifiedName != "" {
		return tree.QualifiedName
	}
	return tree.Name
}

func findMatchingTree(forest *ProofForest, ref *DerivationTree) *DerivationTree {
	if forest == nil || ref == nil {
		return nil
	}
	for i := range forest.Trees {
		if ref.ID != "" && forest.Trees[i].ID == ref.ID {
			return &forest.Trees[i]
		}
	}
	if ref.QualifiedName != "" {
		for i := range forest.Trees {
			if forest.Trees[i].QualifiedName == ref.QualifiedName {
				return &forest.Trees[i]
			}
		}
	}
	for i := range forest.Trees {
		if forest.Trees[i].Name == ref.Name {
			return &forest.Trees[i]
		}
	}
	return nil
}

// ErrStaleSourceHash indicates the client attempted to mutate an outdated ProofForest
// whose source no longer matches the un-elaborated editor text.
var ErrStaleSourceHash = prover.ErrStaleSourceHash

type elaborateSourceFunc func(cleanSource string) (*ProofForest, error)

// MutateLeanProof executes a span-based proof mutation against a Lean 4 file
// using `dispatcher` so queue fairness, waiting cancellation, and workspace soft affinity apply consistently.
func MutateLeanProof(ctx context.Context, meta DispatchContext, dispatcher WorkerDispatcher, req MutateRequest, workspaceFiles map[string]string, leanOpts ...prover.LakeOptionEntry) (*MutateResponse, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if dispatcher == nil {
		dispatcher = DefaultWorkerDispatcher()
	}
	if meta.WorkspaceID == "" {
		meta.WorkspaceID = strings.TrimSpace(req.WorkspaceID)
	}
	if len(leanOpts) == 0 {
		leanOpts = req.LeanOptions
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

	firstCall := true
	elabFn := func(src string) (*ProofForest, error) {
		useBaseCache := firstCall && src == cleanSource
		firstCall = false
		var (
			forest *ProofForest
			err    error
		)
		if useBaseCache {
			forest, err = elaborateLeanSourceForMutateBase(ctx, meta, dispatcher, filename, src, workspaceFiles, leanOpts...)
		} else {
			forest, err = elaborateLeanSourceStrict(ctx, meta, dispatcher, filename, src, workspaceFiles, leanOpts...)
		}
		if err != nil {
			return nil, err
		}
		if forest == nil || forest.EngineMode == "no-kernel" {
			return nil, fmt.Errorf("%w: Lean 4 kernel is required for interactive proof editing", ErrLeanToolchainNotFound)
		}
		return forest, nil
	}

	switch req.Operation {
	case "apply_tactic":
		return applyTacticMutation(elabFn, cleanSource, req)
	case "connect_lemma":
		return connectLemmaMutation(elabFn, cleanSource, req)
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

func lineLeadingSpacesIndent(cleanSource string, byteOffset int) int {
	if byteOffset < 0 {
		byteOffset = 0
	}
	if byteOffset > len(cleanSource) {
		byteOffset = len(cleanSource)
	}
	lineStart := strings.LastIndexByte(cleanSource[:byteOffset], '\n') + 1
	cols := 0
	for i := lineStart; i < len(cleanSource); i++ {
		if cleanSource[i] == ' ' {
			cols++
		} else if cleanSource[i] == '\t' {
			cols += 2
		} else {
			break
		}
	}
	return cols
}

// isDirectDeclValTermSpan reports whether `startByte` is the direct RHS `<term>` of a `:= <term>`
// declaration value (not yet inside a `by` block), returning the indentation to use for a `by\n  ...` block.
func isDirectDeclValTermSpan(cleanSource string, startByte int) (int, bool) {
	if startByte < 2 || startByte > len(cleanSource) {
		return 0, false
	}
	pos := startByte
	for pos > 0 {
		// Skip trailing whitespace before `pos`.
		for pos > 0 && isASCIIWhitespace(cleanSource[pos-1]) {
			pos--
		}
		// Skip trailing block comment `/- ... -/`.
		if pos >= 4 && cleanSource[pos-2:pos] == "-/" {
			depth := 1
			j := pos - 2
			for j > 0 && depth > 0 {
				if j >= 2 && cleanSource[j-2:j] == "-/" {
					depth++
					j -= 2
				} else if j >= 2 && cleanSource[j-2:j] == "/-" {
					depth--
					j -= 2
				} else {
					j--
				}
			}
			if depth == 0 {
				pos = j
				continue
			}
		}
		// Check if the line up to `pos` has a `--` line comment outside strings.
		lineStart := strings.LastIndexByte(cleanSource[:pos], '\n') + 1
		if cIdx := strings.Index(cleanSource[lineStart:pos], "--"); cIdx >= 0 {
			pos = lineStart + cIdx
			continue
		}
		break
	}
	if pos >= 2 && cleanSource[pos-2:pos] == ":=" {
		assignByte := pos - 2
		return lineLeadingSpacesIndent(cleanSource, assignByte) + 2, true
	}
	return 0, false
}

// scaffoldHole ensures an open GoalHole has a concrete tactic-mode `sorry` token in `cleanSource`
// and returns the patched source together with the target `sorry` token's byte span and indent.
func scaffoldHole(cleanSource string, hole *GoalHole) (string, sorrySpan, error) {
	if hole == nil {
		return "", sorrySpan{}, errors.New("target goal has no editable syntax hole")
	}
	if hole.Kind == "sorry" {
		if hole.StartByte < 0 || hole.EndByte < hole.StartByte || hole.EndByte > len(cleanSource) {
			return "", sorrySpan{}, fmt.Errorf("invalid sorry byte range [%d..%d]", hole.StartByte, hole.EndByte)
		}
		if tacIndent, isTermVal := isDirectDeclValTermSpan(cleanSource, hole.StartByte); isTermVal {
			pad := strings.Repeat(" ", tacIndent)
			prefix := "by\n" + pad
			patched := cleanSource[:hole.StartByte] + prefix + "sorry" + cleanSource[hole.EndByte:]
			sStart := hole.StartByte + len(prefix)
			return patched, sorrySpan{
				startByte: sStart,
				endByte:   sStart + len("sorry"),
				indent:    tacIndent,
			}, nil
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

func connectLemmaMutation(elabFn elaborateSourceFunc, cleanSource string, req MutateRequest) (*MutateResponse, error) {
	lemmaName := strings.TrimSpace(req.DeclName)
	if lemmaName == "" {
		return nil, errors.New("source theorem name is required for connect_lemma")
	}
	curForest, err := elabFn(cleanSource)
	if err != nil {
		return nil, err
	}
	targetTree, _ := curForest.FindNode(req.NodeID)
	callerNs := treeNamespace(curForest, targetTree)

	var resolvedRef string
	for i := range curForest.Trees {
		tr := &curForest.Trees[i]
		if (tr.QualifiedName != "" && tr.QualifiedName == lemmaName) || tr.Name == lemmaName || shortDeclName(tr.Name) == lemmaName {
			resolvedRef = formatScopedTheoremRef(callerNs, tr)
			break
		}
	}
	if resolvedRef == "" {
		for i := range curForest.ImportedTheorems {
			tr := &curForest.ImportedTheorems[i]
			if (tr.QualifiedName != "" && tr.QualifiedName == lemmaName) || tr.Name == lemmaName || shortDeclName(tr.Name) == lemmaName {
				resolvedRef = formatScopedTheoremRef(callerNs, tr)
				break
			}
		}
	}
	if resolvedRef == "" {
		return nil, fmt.Errorf("theorem %q not found in proof forest", lemmaName)
	}

	req.Operation = "apply_tactic"
	req.ActionID = "lemma_" + resolvedRef
	req.Tactic = "apply " + resolvedRef
	res, err := applyTacticMutationWithForest(elabFn, cleanSource, req, curForest)
	if err != nil {
		return nil, err
	}
	res.Summary = fmt.Sprintf("Connected `theorem %s` via `apply %s`", resolvedRef, resolvedRef)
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
		subRange, ok := computeSubtreeRange(tree, node)
		if !ok || subRange == nil {
			return nil, errors.New("cannot replace errored tactic without a distinct syntax span")
		}
		if tacIndent, isTermVal := isDirectDeclValTermSpan(cleanSource, subRange.StartByte); isTermVal {
			pad := strings.Repeat(" ", tacIndent)
			prefix := "by\n" + pad
			cleanSource = cleanSource[:subRange.StartByte] + prefix + "sorry" + cleanSource[subRange.EndByte:]
			sStart := subRange.StartByte + len(prefix)
			directSpan = &sorrySpan{
				startByte: sStart,
				endByte:   sStart + len("sorry"),
				indent:    tacIndent,
			}
		} else {
			resetIndent := runeIndentAtByte(cleanSource, subRange.StartByte)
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
	}

	// Automatically hoist any referenced declaration that currently sits below `tree` in `.lean`,
	// using the kernel command graph (`curForest.Commands`) returned by `ProofForestExtractor.lean`.
	targetKey := canonicalTreeIdentity(tree)
	hoistForest := curForest
	if wasErrorNode {
		if _, maybeHoist, preErr := ensureReferencedTheoremsPrecede(curForest, cleanSource, targetKey, tree.Range, tree.StartLine, tacticText); preErr != nil {
			return nil, preErr
		} else if maybeHoist {
			hoistForest, err = elabFn(cleanSource)
			if err != nil {
				return nil, err
			}
		}
	}
	reorderedSource, reordered, hErr := ensureReferencedTheoremsPrecede(hoistForest, cleanSource, targetKey, tree.Range, tree.StartLine, tacticText)
	if hErr != nil {
		return nil, hErr
	}
	if reordered {
		reorderedForest, rErr := elabFn(reorderedSource)
		if rErr != nil {
			return nil, rErr
		}
		if countForestErrorDiagnostics(reorderedForest) > countForestErrorDiagnostics(hoistForest) {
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

	if usedPreScaffold && treeHasError(nextForest, tree) {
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
	if !treeHasError(nextForest, tree) {
		if scaffolded, changed := scaffoldUnsolvedDescendants(patched, nextForest, node.ID); changed {
			nextForest, err = elabFn(scaffolded)
			if err != nil {
				return nil, err
			}
		}
	}

	selectedID := pickNextFocusNode(nextForest, tree, node.ID)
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
	actID := strings.TrimSpace(req.ActionID)
	head := strings.TrimSpace(node.GoalHead)

	switch actID {
	case "intro", "intro_neg":
		if strings.HasPrefix(tacticText, "intro ") &&
			(head == "∀" || head == "→" || head == "Not" || head == "Ne") {
			return tacticText + "\nsorry", true
		}
	case "exfalso":
		if tacticText == "exfalso" && head != "False" {
			return "exfalso\nsorry", true
		}
	case "left", "right":
		if (tacticText == "left" || tacticText == "right") && head == "Or" {
			return tacticText + "\nsorry", true
		}
	case "constructor_and":
		if tacticText == "constructor" && head == "And" {
			return "constructor\n· sorry\n· sorry", true
		}
	case "constructor_iff":
		if tacticText == "constructor" && head == "Iff" {
			return "constructor\n· sorry\n· sorry", true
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

func treeHasError(forest *ProofForest, ref *DerivationTree) bool {
	if t := findMatchingTree(forest, ref); t != nil {
		return t.Verdict == "error"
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

	subRange, ok := computeSubtreeRange(tree, node)
	if !ok || subRange == nil {
		return nil, errors.New("cannot reset tactic whose syntax overlaps another branch")
	}

	var patched string
	if tacIndent, isTermVal := isDirectDeclValTermSpan(cleanSource, subRange.StartByte); isTermVal {
		pad := strings.Repeat(" ", tacIndent)
		patched = cleanSource[:subRange.StartByte] + "by\n" + pad + "sorry" + cleanSource[subRange.EndByte:]
	} else {
		patched, err = replaceByteRange(cleanSource, subRange.StartByte, subRange.EndByte, runeIndentAtByte(cleanSource, subRange.StartByte), "sorry")
		if err != nil {
			return nil, err
		}
	}

	nextForest, err := elabFn(patched)
	if err != nil {
		return nil, err
	}
	selectedID := node.ID
	if _, found := nextForest.FindNode(selectedID); found == nil {
		selectedID = pickNextFocusNode(nextForest, tree, "")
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
	prevTreeIDs := map[string]bool{}
	if strings.TrimSpace(cleanSource) != "" {
		curForest, cErr := elabFn(cleanSource)
		if cErr != nil {
			return nil, cErr
		}
		for _, tr := range curForest.Trees {
			prevTreeIDs[tr.ID] = true
		}
		if kind == "theorem" {
			eofNs := activeNamespaceAtEOF(cleanSource)
			if hasDeclarationInNamespace(curForest, eofNs, name) {
				return nil, fmt.Errorf("a declaration named %q already exists in this file", qualifyInNamespace(eofNs, name))
			}
		}
	}

	if kind == "theorem" {
		if name == "" {
			return nil, errors.New("theorem name is required")
		}
		if !isValidLeanIdent(name) {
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

	nextForest, err := elabFn(patched)
	if err != nil {
		return nil, err
	}
	var createdTreeID, selectedID string
	for i := len(nextForest.Trees) - 1; i >= 0; i-- {
		cand := nextForest.Trees[i]
		if !prevTreeIDs[cand.ID] && (kind == "example" || cand.Name == name) {
			createdTreeID = cand.ID
			selectedID = cand.RootID
			break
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

	targetNs := treeNamespace(curForest, tree)
	lemmaName := strings.TrimSpace(req.DeclName)
	if lemmaName == "" {
		lemmaName = suggestExtractedLemmaName(curForest, targetNs, tree.Name)
	}
	if !isValidLeanIdent(lemmaName) {
		return nil, fmt.Errorf("invalid lemma identifier %q", lemmaName)
	}
	if hasDeclarationInNamespace(curForest, targetNs, lemmaName) {
		return nil, fmt.Errorf("a theorem or declaration named %q already exists in this file", qualifyInNamespace(targetNs, lemmaName))
	}

	if strings.Contains(node.Goal, "✝") {
		return nil, errors.New("cannot extract subgoal referencing inaccessible binder (✝); give the binder an explicit name first")
	}

	explicitBinders := []string{}
	argNames := []string{}
	skippedNames := []string{}
	usedBinderNames := map[string]bool{}
	for _, h := range node.Hypotheses {
		usedBinderNames[h.Name] = true
	}
	for _, tp := range node.TypeParams {
		usedBinderNames[tp.Name] = true
	}
	referencesSkipped := func(expr string) bool {
		for _, sk := range skippedNames {
			if containsIdentifier(expr, sk) {
				return true
			}
		}
		return false
	}

	typeCorpus := node.Goal
	for _, h := range node.Hypotheses {
		if !isUsableIdent(h.Name) {
			continue
		}
		if strings.Contains(h.Type, "✝") || strings.Contains(h.Value, "✝") || referencesSkipped(h.Type) || (h.Value != "" && referencesSkipped(h.Value)) {
			if containsIdentifier(node.Goal, h.Name) {
				return nil, errors.New("cannot extract subgoal referencing inaccessible binder (✝); give the binder an explicit name first")
			}
			skippedNames = append(skippedNames, h.Name)
			continue
		}
		explicitBinders = append(explicitBinders, fmt.Sprintf("(%s : %s)", h.Name, h.Type))
		argNames = append(argNames, h.Name)
		typeCorpus += " " + h.Type
		if h.Value != "" {
			eqHyp := h.Name + "_def"
			for seq := 1; usedBinderNames[eqHyp]; seq++ {
				eqHyp = fmt.Sprintf("%s_def_%d", h.Name, seq)
			}
			usedBinderNames[eqHyp] = true
			explicitBinders = append(explicitBinders, fmt.Sprintf("(%s : %s = (%s))", eqHyp, h.Name, h.Value))
			argNames = append(argNames, "rfl")
			typeCorpus += " " + h.Value
		}
	}
	if referencesSkipped(node.Goal) {
		return nil, errors.New("cannot extract subgoal referencing inaccessible binder (✝); give the binder an explicit name first")
	}

	explicitSet := make(map[string]bool, len(argNames))
	for _, a := range argNames {
		explicitSet[a] = true
	}
	var implicitBinders []string
	for _, tp := range node.TypeParams {
		if !explicitSet[tp.Name] && containsIdentifier(typeCorpus, tp.Name) {
			if !isUsableIdent(tp.Name) || strings.Contains(tp.Type, "✝") {
				return nil, errors.New("cannot extract subgoal referencing inaccessible binder (✝); give the binder an explicit name first")
			}
			implicitBinders = append(implicitBinders, fmt.Sprintf("{%s : %s}", tp.Name, tp.Type))
		}
	}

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
	if strings.Contains(lemmaDecl.String(), "✝") {
		return nil, errors.New("cannot extract subgoal referencing inaccessible binder (✝); give the binder an explicit name first")
	}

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

	// 2. Insert `lemmaDecl` immediately before `tree`'s full outer command start byte
	//    (including any preceding `set_option ... in` or docstring modifier).
	insertByte := 0
	if tree.Range != nil && tree.Range.StartByte >= 0 && tree.Range.StartByte <= len(stepSource) {
		insertByte = tree.Range.StartByte
	}
	if cmd := enclosingCommandForTree(curForest, tree); cmd != nil && cmd.Range.StartByte >= 0 && cmd.Range.StartByte < insertByte {
		insertByte = cmd.Range.StartByte
	}
	insertByte = stepBackOverSetOptionIn(stepSource, insertByte)

	lineStart := 0
	if insertByte > 0 {
		lineStart = strings.LastIndexByte(stepSource[:insertByte], '\n') + 1
	}
	insertedText := lemmaDecl.String()
	if strings.TrimSpace(stepSource[lineStart:insertByte]) == "" {
		insertByte = lineStart
	} else {
		insertedText = "\n" + insertedText
	}
	finalSource := strings.TrimRight(stepSource[:insertByte]+insertedText+stepSource[insertByte:], " \t\n") + "\n"

	nextForest, err := elabFn(finalSource)
	if err != nil {
		return nil, err
	}
	qualLemma := qualifyInNamespace(targetNs, lemmaName)
	var createdTreeID, selectedID string
	for _, t := range nextForest.Trees {
		if (t.QualifiedName != "" && t.QualifiedName == qualLemma) || (t.QualifiedName == "" && t.Name == lemmaName) {
			createdTreeID = t.ID
			selectedID = t.RootID
			break
		}
	}
	if createdTreeID == "" {
		for _, t := range nextForest.Trees {
			if t.Name == lemmaName {
				createdTreeID = t.ID
				selectedID = t.RootID
				break
			}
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

func pickNextFocusNode(forest *ProofForest, ref *DerivationTree, editedNodeID string) string {
	if forest == nil {
		return ""
	}
	isErr := func(n *DerivationNode) bool { return n.Status == "error" }
	isOpen := func(n *DerivationNode) bool { return n.Status == "open" }

	t := findMatchingTree(forest, ref)
	if t == nil {
		return editedNodeID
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

func qualifyInNamespace(nsPrefix, shortName string) string {
	if nsPrefix == "" {
		return shortName
	}
	return nsPrefix + "." + shortName
}

func enclosingCommandForTree(forest *ProofForest, tree *DerivationTree) *CommandUnit {
	if forest == nil || tree == nil {
		return nil
	}
	if tree.Range != nil && tree.Range.EndByte > 0 {
		for i := range forest.Commands {
			c := &forest.Commands[i]
			if c.Range.EndByte > 0 && tree.Range.StartByte >= c.Range.StartByte && tree.Range.StartByte < c.Range.EndByte {
				return c
			}
		}
	}
	wantQual := tree.QualifiedName
	if wantQual == "" {
		wantQual = tree.Name
	}
	for i := range forest.Commands {
		c := &forest.Commands[i]
		for _, dn := range c.DeclNames {
			if dn == wantQual {
				return c
			}
		}
	}
	return nil
}

func treeNamespace(forest *ProofForest, tree *DerivationTree) string {
	if cmd := enclosingCommandForTree(forest, tree); cmd != nil {
		return cmd.NsPrefix
	}
	if tree != nil && tree.QualifiedName != "" && tree.Name != "" && strings.HasSuffix(tree.QualifiedName, "."+tree.Name) {
		return strings.TrimSuffix(tree.QualifiedName, "."+tree.Name)
	}
	return ""
}

func hasDeclarationInNamespace(forest *ProofForest, nsPrefix, shortName string) bool {
	if forest == nil || shortName == "" {
		return false
	}
	qualName := qualifyInNamespace(nsPrefix, shortName)
	for _, cmd := range forest.Commands {
		for _, dn := range cmd.DeclNames {
			if dn == qualName {
				return true
			}
		}
		if cmd.NsPrefix == nsPrefix {
			for _, sn := range cmd.ShortNames {
				if sn == shortName {
					return true
				}
			}
		}
	}
	for _, t := range forest.Trees {
		if t.QualifiedName != "" {
			if t.QualifiedName == qualName {
				return true
			}
		} else if nsPrefix == "" && t.Name == shortName {
			return true
		}
	}
	return false
}

// activeNamespaceAtEOF scans top-level `namespace`, `section`, and `end` commands to determine
// the open namespace prefix at the end of `cleanSource` where `addTheoremMutation` appends.
func activeNamespaceAtEOF(cleanSource string) string {
	type scopeFrame struct {
		isNamespace bool
		name        string
	}
	var stack []scopeFrame
	stripped := prover.StripCommentsForScan(DefaultLeanFilename, cleanSource)
	for _, rawLine := range strings.Split(stripped, "\n") {
		cleanLine := strings.TrimSpace(rawLine)
		if cleanLine == "" {
			continue
		}
		fields := strings.Fields(cleanLine)
		for i := 0; i < len(fields); i++ {
			switch fields[i] {
			case "namespace":
				if i+1 < len(fields) && !strings.HasPrefix(fields[i+1], "\"") {
					for _, seg := range strings.Split(fields[i+1], ".") {
						if seg != "" && isValidLeanIdent(seg) {
							stack = append(stack, scopeFrame{isNamespace: true, name: seg})
						}
					}
					i++
				}
			case "section":
				secName := ""
				if i+1 < len(fields) && isValidLeanIdent(fields[i+1]) && !leanHeaderStopKeywords[fields[i+1]] {
					secName = fields[i+1]
					i++
				}
				stack = append(stack, scopeFrame{isNamespace: false, name: secName})
			case "end":
				if i+1 < len(fields) && !leanHeaderStopKeywords[fields[i+1]] && !strings.HasPrefix(fields[i+1], "\"") {
					segs := strings.Split(fields[i+1], ".")
					for k := len(segs) - 1; k >= 0; k-- {
						if len(stack) > 0 && stack[len(stack)-1].name == segs[k] {
							stack = stack[:len(stack)-1]
						}
					}
					i++
				} else if len(stack) > 0 && !stack[len(stack)-1].isNamespace && stack[len(stack)-1].name == "" {
					stack = stack[:len(stack)-1]
				}
			}
		}
	}
	var nsParts []string
	for _, fr := range stack {
		if fr.isNamespace && fr.name != "" {
			nsParts = append(nsParts, fr.name)
		}
	}
	return strings.Join(nsParts, ".")
}

// stepBackOverSetOptionIn steps `insertByte` backward across any immediately preceding
// `set_option <opt> <val> in` modifier clauses (same-line or multi-line) when `Commands` is absent
// or `tree.Range.StartByte` points at the inner declaration keyword.
func stepBackOverSetOptionIn(src string, insertByte int) int {
	cur := insertByte
	for cur > 0 {
		endPrev := cur
		for endPrev > 0 && isASCIIWhitespace(src[endPrev-1]) {
			endPrev--
		}
		if endPrev < len("set_option x y in") || !strings.HasSuffix(src[:endPrev], " in") {
			break
		}
		// Walk back to the start of the line containing `set_option`
		lineStart := strings.LastIndexByte(src[:endPrev], '\n') + 1
		segment := src[lineStart:endPrev]
		idx := strings.LastIndex(segment, "set_option ")
		if idx < 0 {
			break
		}
		fields := strings.Fields(segment[idx:])
		// `set_option` <optionName> <optionVal> `in` (4 tokens, or quoted string value ending in `in`)
		if len(fields) < 4 || fields[0] != "set_option" || fields[len(fields)-1] != "in" {
			break
		}
		cur = lineStart + idx
	}
	return cur
}

func commandsHaveValidByteRanges(cmds []CommandUnit, srcLen int) bool {
	if len(cmds) == 0 {
		return false
	}
	prevEnd := 0
	for _, c := range cmds {
		if c.Range.StartByte < prevEnd || c.Range.EndByte <= c.Range.StartByte || c.Range.EndByte > srcLen {
			return false
		}
		prevEnd = c.Range.EndByte
	}
	return true
}

func findTargetCommandIndex(cmds []CommandUnit, targetThmName string, targetRange *SyntaxRange, targetStartLine int) int {
	if targetRange != nil && targetRange.EndByte > 0 {
		for i, c := range cmds {
			if c.Range.EndByte > 0 && targetRange.StartByte >= c.Range.StartByte && targetRange.StartByte < c.Range.EndByte {
				return i
			}
		}
	}
	if targetThmName != "" {
		fallbackByName := -1
		for i, c := range cmds {
			matched := false
			for _, dn := range c.DeclNames {
				if dn == targetThmName || shortDeclName(dn) == targetThmName {
					matched = true
					break
				}
			}
			if !matched {
				continue
			}
			if targetStartLine > 0 && targetStartLine >= c.Range.StartLine && targetStartLine <= c.Range.EndLine {
				return i
			}
			if fallbackByName < 0 {
				fallbackByName = i
			}
		}
		if fallbackByName >= 0 {
			return fallbackByName
		}
	}
	if targetStartLine > 0 {
		for i, c := range cmds {
			if targetStartLine >= c.Range.StartLine && targetStartLine <= c.Range.EndLine {
				return i
			}
		}
	}
	return -1
}

func ensureReferencedTheoremsPrecede(forest *ProofForest, cleanSource, targetThmName string, targetRange *SyntaxRange, targetStartLine int, tacticSnippet string) (string, bool, error) {
	if forest == nil || len(forest.Commands) <= 1 {
		return cleanSource, false, nil
	}
	cmds := forest.Commands

	targetIdx := findTargetCommandIndex(cmds, targetThmName, targetRange, targetStartLine)
	if targetIdx < 0 {
		return cleanSource, false, nil
	}

	targetCmd := cmds[targetIdx]
	cmdDependsOn := func(startIdx, goalIdx int) bool {
		visited := map[int]bool{}
		var dfs func(cur int) bool
		dfs = func(cur int) bool {
			if cur == goalIdx {
				return true
			}
			if visited[cur] || cur < 0 || cur >= len(cmds) {
				return false
			}
			visited[cur] = true
			for _, dep := range cmds[cur].Deps {
				if dfs(dep) {
					return true
				}
			}
			return false
		}
		return dfs(startIdx)
	}

	// Names already declared above `targetIdx` in `targetCmd.NsPrefix` (or root) resolve upward without hoisting.
	definedAboveInScope := map[string]bool{}
	for k := 0; k < targetIdx; k++ {
		if cmds[k].NsPrefix == targetCmd.NsPrefix || cmds[k].NsPrefix == "" {
			for _, dn := range cmds[k].DeclNames {
				definedAboveInScope[dn] = true
			}
			for _, sn := range cmds[k].ShortNames {
				definedAboveInScope[sn] = true
			}
		}
	}

	var directRefIdxs []int
	for i, c := range cmds {
		if i == targetIdx {
			for _, dn := range c.DeclNames {
				if containsIdentifier(tacticSnippet, dn) {
					return "", false, fmt.Errorf("cannot apply %q recursively inside its own proof", targetThmName)
				}
			}
			for _, sn := range c.ShortNames {
				if containsIdentifier(tacticSnippet, sn) {
					return "", false, fmt.Errorf("cannot apply %q recursively inside its own proof", targetThmName)
				}
			}
			continue
		}

		matchedByQual := false
		for _, dn := range c.DeclNames {
			if !(i > targetIdx && definedAboveInScope[dn]) && containsIdentifier(tacticSnippet, dn) {
				matchedByQual = true
				break
			}
		}
		matchedByShort := false
		if !matchedByQual && (c.NsPrefix == targetCmd.NsPrefix || c.NsPrefix == "") {
			for _, sn := range c.ShortNames {
				if !(i > targetIdx && definedAboveInScope[sn]) && containsIdentifier(tacticSnippet, sn) {
					matchedByShort = true
					break
				}
			}
		}

		if matchedByQual || matchedByShort {
			if i > targetIdx && cmdDependsOn(i, targetIdx) {
				candLabel := targetThmName
				if len(c.DeclNames) > 0 {
					candLabel = c.DeclNames[0]
				}
				return "", false, fmt.Errorf("cannot connect %q → %q: circular dependency (%s already depends on %s)", candLabel, targetThmName, candLabel, targetThmName)
			}
			if i > targetIdx {
				directRefIdxs = append(directRefIdxs, i)
			}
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
		c := cmds[idx]
		candLabel := fmt.Sprintf("line %d", c.Range.StartLine)
		if len(c.DeclNames) > 0 {
			candLabel = c.DeclNames[0]
		}
		if !c.IsMovable || c.ScopeKey != targetCmd.ScopeKey {
			return fmt.Errorf("cannot automatically hoist %q across namespace/section boundary to precede %q; reorder declarations manually", candLabel, targetThmName)
		}
		for _, depIdx := range c.Deps {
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

	if len(orderedHoist) == 0 || !commandsHaveValidByteRanges(cmds, len(cleanSource)) {
		return cleanSource, false, nil
	}
	return reorderCommandsByByteRanges(cleanSource, cmds, targetIdx, orderedHoist), true, nil
}

// reorderCommandsByByteRanges hoists `orderedHoist` commands above `targetIdx` using exact byte spans,
// preserving dedicated preceding `--` comment lines when commands occupy their own lines while safely
// slicing sub-line ranges whenever multiple commands share a line.
func reorderCommandsByByteRanges(cleanSource string, cmds []CommandUnit, targetIdx int, orderedHoist []int) string {
	type byteSpan struct {
		start int
		end   int
	}
	commandFullSpan := func(cmdIdx int) (blockText string, rem byteSpan, ownsStartLine bool) {
		c := cmds[cmdIdx]
		prevEnd := 0
		if cmdIdx > 0 {
			prevEnd = cmds[cmdIdx-1].Range.EndByte
		}
		nextStart := len(cleanSource)
		if cmdIdx+1 < len(cmds) {
			nextStart = cmds[cmdIdx+1].Range.StartByte
		}

		s := c.Range.StartByte
		lineStart := strings.LastIndexByte(cleanSource[:s], '\n') + 1
		ownsStart := lineStart >= prevEnd && strings.TrimSpace(cleanSource[lineStart:s]) == ""
		if ownsStart {
			s = lineStart
			// Include dedicated preceding `--` comment lines belonging to this command
			for s > prevEnd {
				prevNL := strings.LastIndexByte(cleanSource[:s-1], '\n')
				prevLineStart := prevNL + 1
				if prevLineStart < prevEnd {
					break
				}
				trimmedPrev := strings.TrimSpace(cleanSource[prevLineStart : s-1])
				if strings.HasPrefix(trimmedPrev, "--") {
					s = prevLineStart
				} else {
					break
				}
			}
		}

		e := c.Range.EndByte
		lineEnd := len(cleanSource)
		if nl := strings.IndexByte(cleanSource[e:], '\n'); nl >= 0 {
			lineEnd = e + nl
		}
		tailOnLine := ""
		if lineEnd <= nextStart {
			tailOnLine = strings.TrimSpace(cleanSource[e:lineEnd])
		}
		ownsEnd := lineEnd <= nextStart && (tailOnLine == "" || strings.HasPrefix(tailOnLine, "--"))

		if ownsStart && ownsEnd {
			blk := cleanSource[s:lineEnd]
			remEnd := lineEnd
			if remEnd < len(cleanSource) && cleanSource[remEnd] == '\n' {
				remEnd++
			}
			// Swallow at most one trailing blank line if it does not cross `nextStart`
			if remEnd < nextStart {
				nextNL := strings.IndexByte(cleanSource[remEnd:], '\n')
				blankEnd := len(cleanSource)
				if nextNL >= 0 {
					blankEnd = remEnd + nextNL + 1
				}
				if blankEnd <= nextStart && strings.TrimSpace(cleanSource[remEnd:blankEnd]) == "" {
					remEnd = blankEnd
				}
			}
			return blk, byteSpan{start: s, end: remEnd}, true
		}

		// Sub-line command sharing its start or end line with another command
		blk := strings.TrimRight(cleanSource[s:e], " \t")
		remStart := c.Range.StartByte
		if ownsStart {
			remStart = s
		} else {
			for remStart > prevEnd && (cleanSource[remStart-1] == ' ' || cleanSource[remStart-1] == '\t') {
				remStart--
			}
		}
		remEnd := e
		if ownsEnd {
			remEnd = lineEnd
		} else if ownsStart {
			for remEnd < nextStart && (cleanSource[remEnd] == ' ' || cleanSource[remEnd] == '\t') {
				remEnd++
			}
		}
		return blk, byteSpan{start: remStart, end: remEnd}, ownsStart
	}

	hoistedBlocks := make([]string, 0, len(orderedHoist))
	removals := make([]byteSpan, 0, len(orderedHoist))
	for _, cIdx := range orderedHoist {
		blk, rem, _ := commandFullSpan(cIdx)
		hoistedBlocks = append(hoistedBlocks, blk)
		removals = append(removals, rem)
	}

	sort.Slice(removals, func(i, j int) bool {
		return removals[i].start < removals[j].start
	})
	// Merge overlapping or adjacent removal spans
	merged := removals[:0]
	for _, r := range removals {
		if len(merged) > 0 && r.start <= merged[len(merged)-1].end {
			if r.end > merged[len(merged)-1].end {
				merged[len(merged)-1].end = r.end
			}
		} else {
			merged = append(merged, r)
		}
	}

	_, targetRem, targetOwnsStart := commandFullSpan(targetIdx)
	insertAt := cmds[targetIdx].Range.StartByte
	if targetOwnsStart {
		insertAt = targetRem.start
	}

	var insertBuf strings.Builder
	if !targetOwnsStart {
		insertBuf.WriteByte('\n')
	}
	for _, blk := range hoistedBlocks {
		insertBuf.WriteString(blk)
		insertBuf.WriteString("\n\n")
	}

	var out strings.Builder
	out.Grow(len(cleanSource) + insertBuf.Len())
	cursor := 0
	inserted := false
	for _, rem := range merged {
		if !inserted && insertAt <= rem.start {
			out.WriteString(cleanSource[cursor:insertAt])
			out.WriteString(insertBuf.String())
			cursor = insertAt
			inserted = true
		}
		if rem.start > cursor {
			out.WriteString(cleanSource[cursor:rem.start])
		}
		if rem.end > cursor {
			cursor = rem.end
		}
	}
	if !inserted {
		out.WriteString(cleanSource[cursor:insertAt])
		out.WriteString(insertBuf.String())
		cursor = insertAt
	}
	out.WriteString(cleanSource[cursor:])
	return strings.TrimRight(out.String(), " \t\n") + "\n"
}

func suggestExtractedLemmaName(forest *ProofForest, nsPrefix, baseTheorem string) string {
	existing := map[string]bool{}
	if forest != nil {
		for _, t := range forest.Trees {
			existing[t.Name] = true
			if t.QualifiedName != "" {
				existing[t.QualifiedName] = true
			}
		}
		for _, cmd := range forest.Commands {
			for _, dn := range cmd.DeclNames {
				existing[dn] = true
			}
			for _, sn := range cmd.ShortNames {
				existing[sn] = true
			}
		}
	}
	isTaken := func(cand string) bool {
		return existing[cand] || existing[qualifyInNamespace(nsPrefix, cand)] || hasDeclarationInNamespace(forest, nsPrefix, cand)
	}
	base := sanitizeLeanIdentFragment(baseTheorem) + "_lem"
	if !isTaken(base) {
		return base
	}
	for i := 2; i < 100; i++ {
		cand := fmt.Sprintf("%s_%d", base, i)
		if !isTaken(cand) {
			return cand
		}
	}
	return base + "_sub"
}
