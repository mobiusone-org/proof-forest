// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package lean

import (
	"fmt"
	"sort"
	"strings"
	"unicode/utf8"
)

// enrichForestForEditing annotates a ProofForest with editability flags,
// cross-theorem `LemmaLinks`/`LemmaRefs`, and context-aware rule suggestions while surfacing
// theorems imported from sibling `.lean` files in the same workspace.
func enrichForestForEditing(forest *ProofForest) {
	if forest == nil {
		return
	}
	imported := forest.ImportedTheorems
	if forest.Language == "" {
		forest.Language = "lean4"
	}
	if forest.FileExt == "" {
		forest.FileExt = ".lean"
	}

	attachDiagnosticsToNodes(forest)

	lemmaLinks := make([]LemmaLink, 0)
	callees := map[string][]string{}
	for tIdx := range forest.Trees {
		tree := &forest.Trees[tIdx]
		for _, n := range tree.Nodes {
			n.LemmaRefs = collectNodeLemmaRefs(n, tree, forest.Trees, imported)
			for _, ref := range n.LemmaRefs {
				if ref.TreeID != "" && ref.TreeID != tree.ID {
					lemmaLinks = append(lemmaLinks, LemmaLink{
						ID:         "lem_" + ref.TreeID + "_" + n.ID,
						FromTreeID: ref.TreeID,
						ToTreeID:   tree.ID,
						ToNodeID:   n.ID,
						LemmaName:  ref.Name,
					})
					callees[tree.ID] = appendUnique(callees[tree.ID], ref.TreeID)
				}
			}
		}
	}
	forest.LemmaLinks = lemmaLinks

	for tIdx := range forest.Trees {
		tree := &forest.Trees[tIdx]
		if tree.Verdict == "" {
			if forest.EngineMode == "no-kernel" {
				tree.Verdict = "unchecked"
			} else {
				hasOpen := false
				for _, n := range tree.Nodes {
					if n.Status == "open" {
						hasOpen = true
						break
					}
				}
				if hasOpen {
					tree.Verdict = "incomplete"
				} else {
					tree.Verdict = "verified"
				}
			}
		}

		callableTheorems := collectAcyclicCallableTheorems(forest.Trees, tree.ID, callees)
		if len(imported) > 0 {
			callableTheorems = append(callableTheorems, imported...)
		}
		for _, n := range tree.Nodes {
			_, subtreeOK := computeSubtreeRange(tree, n)
			if n.Status == "open" || n.Status == "error" {
				n.CanEdit = (n.Hole != nil) || (n.Status == "error" && subtreeOK)
				n.CanPrune = n.Status == "error" && subtreeOK
				if n.CanEdit {
					n.Actions = synthesizeLeanActions(tree, n, callableTheorems)
				}
			} else {
				n.CanEdit = false
				n.CanPrune = subtreeOK
			}
		}
	}
}

// computeSubtreeRange computes the contiguous byte span [minStart, maxEnd) covering `node`
// and all of its descendants, returning (_, false) if `node` lacks a syntax range or if
// any sibling/unrelated node's syntax range overlaps `[minStart, maxEnd)` (e.g. `<;>` / `all_goals`).
func computeSubtreeRange(tree *DerivationTree, node *DerivationNode) (*SyntaxRange, bool) {
	if tree == nil || node == nil || node.Range == nil {
		return nil, false
	}

	byID := make(map[string]*DerivationNode, len(tree.Nodes))
	for _, n := range tree.Nodes {
		byID[n.ID] = n
	}

	descendants := map[string]bool{node.ID: true}
	outRange := *node.Range

	var expand func(cur *DerivationNode)
	expand = func(cur *DerivationNode) {
		if cur.Range != nil {
			if cur.Range.StartByte < outRange.StartByte {
				outRange.StartByte = cur.Range.StartByte
				outRange.StartLine = cur.Range.StartLine
				outRange.StartCol = cur.Range.StartCol
			}
			if cur.Range.EndByte > outRange.EndByte {
				outRange.EndByte = cur.Range.EndByte
				outRange.EndLine = cur.Range.EndLine
				outRange.EndCol = cur.Range.EndCol
			}
		}
		if cur.Hole != nil && cur.Hole.Kind == "sorry" && cur.Hole.EndByte > outRange.EndByte {
			outRange.EndByte = cur.Hole.EndByte
		}
		for _, pid := range cur.PremiseIDs {
			if ch, ok := byID[pid]; ok && !descendants[ch.ID] {
				descendants[ch.ID] = true
				expand(ch)
			}
		}
	}
	expand(node)

	ancestors := map[string]bool{}
	curParent := node.ParentID
	for curParent != "" && !ancestors[curParent] {
		ancestors[curParent] = true
		if pNode, ok := byID[curParent]; ok {
			curParent = pNode.ParentID
		} else {
			break
		}
	}

	for _, other := range tree.Nodes {
		if descendants[other.ID] || ancestors[other.ID] || other.Range == nil {
			continue
		}
		if other.Range.StartByte < outRange.EndByte && other.Range.EndByte > outRange.StartByte {
			return nil, false
		}
	}

	return &outRange, outRange.EndByte >= outRange.StartByte
}

func treeNamespaceFromQualified(tree *DerivationTree) string {
	if tree == nil {
		return ""
	}
	if tree.QualifiedName != "" && tree.Name != "" && strings.HasSuffix(tree.QualifiedName, "."+tree.Name) {
		return strings.TrimSuffix(tree.QualifiedName, "."+tree.Name)
	}
	return ""
}

func formatScopedTheoremRef(callerNs string, target *DerivationTree) string {
	if target == nil {
		return ""
	}
	if target.OriginModule != "" {
		if target.QualifiedName != "" {
			return target.QualifiedName
		}
		return target.Name
	}
	targetNs := treeNamespaceFromQualified(target)
	if target.QualifiedName != "" && targetNs != "" && targetNs != callerNs && !strings.HasPrefix(callerNs, targetNs+".") {
		return target.QualifiedName
	}
	return target.Name
}

func collectNodeLemmaRefs(node *DerivationNode, ownerTree *DerivationTree, localTrees []DerivationTree, imported []DerivationTree) []TheoremRefTarget {
	raw := strings.TrimSpace(node.RawTactic)
	if raw == "" {
		raw = strings.TrimSpace(node.Tactic)
	}
	if raw == "" || node.Status == "open" {
		return nil
	}

	words := extractTacticIdentTokens(raw)
	if len(words) == 0 {
		return nil
	}

	ownerNs := treeNamespaceFromQualified(ownerTree)
	seen := map[string]bool{}
	var out []TheoremRefTarget

	for _, w := range words {
		if ownerTree != nil && (w == ownerTree.QualifiedName || (w == ownerTree.Name && !strings.Contains(w, "."))) {
			continue
		}
		matchedExactQual := false
		for _, loc := range localTrees {
			if (ownerTree != nil && loc.ID == ownerTree.ID) || loc.Name == "" || strings.HasPrefix(loc.Name, "example") {
				continue
			}
			if loc.QualifiedName != "" && w == loc.QualifiedName {
				matchedExactQual = true
				key := "local:" + loc.ID
				if !seen[key] {
					seen[key] = true
					out = append(out, TheoremRefTarget{
						Name:      loc.QualifiedName,
						TreeID:    loc.ID,
						StartLine: loc.StartLine,
					})
				}
			}
		}
		if matchedExactQual {
			continue
		}
		for _, loc := range localTrees {
			if (ownerTree != nil && loc.ID == ownerTree.ID) || loc.Name == "" || strings.HasPrefix(loc.Name, "example") {
				continue
			}
			locNs := treeNamespaceFromQualified(&loc)
			inVisibleScope := locNs == "" || locNs == ownerNs || strings.HasPrefix(ownerNs, locNs+".")
			shortLoc := shortDeclName(loc.Name)
			if inVisibleScope && (w == loc.Name || w == shortLoc) {
				key := "local:" + loc.ID
				if !seen[key] {
					seen[key] = true
					disp := loc.Name
					if loc.QualifiedName != "" && locNs != ownerNs {
						disp = loc.QualifiedName
					}
					out = append(out, TheoremRefTarget{
						Name:      disp,
						TreeID:    loc.ID,
						StartLine: loc.StartLine,
					})
				}
			}
		}
		for _, ext := range imported {
			if ext.Name == "" || ext.OriginFile == "" {
				continue
			}
			shortExt := shortDeclName(ext.Name)
			if (ext.QualifiedName != "" && w == ext.QualifiedName) || w == ext.Name || w == shortExt {
				key := "ext:" + ext.OriginFile + ":" + ext.Name
				if !seen[key] {
					seen[key] = true
					out = append(out, TheoremRefTarget{
						Name:      ext.Name,
						FilePath:  ext.OriginFile,
						StartLine: ext.StartLine,
					})
				}
			}
		}
	}
	return out
}

func extractTacticIdentTokens(s string) []string {
	var out []string
	runes := []rune(s)
	n := len(runes)
	for i := 0; i < n; {
		if isLeanIdentStart(runes[i]) {
			start := i
			i++
			for i < n {
				if isLeanIdentPart(runes[i]) {
					i++
				} else if runes[i] == '.' && i+1 < n && isLeanIdentStart(runes[i+1]) {
					i++
				} else {
					break
				}
			}
			out = append(out, string(runes[start:i]))
		} else {
			i++
		}
	}
	return out
}

func collectAcyclicCallableTheorems(allTrees []DerivationTree, consumerTreeID string, callees map[string][]string) []DerivationTree {
	out := make([]DerivationTree, 0, len(allTrees))
	for _, cand := range allTrees {
		if cand.ID == consumerTreeID || cand.Name == "" || strings.HasPrefix(cand.Name, "example") {
			continue
		}
		if !treeTransitivelyCalls(cand.ID, consumerTreeID, callees) {
			out = append(out, cand)
		}
	}
	return out
}

func treeTransitivelyCalls(startID, targetID string, callees map[string][]string) bool {
	visited := map[string]bool{}
	var dfs func(cur string) bool
	dfs = func(cur string) bool {
		if cur == targetID {
			return true
		}
		if visited[cur] {
			return false
		}
		visited[cur] = true
		for _, next := range callees[cur] {
			if dfs(next) {
				return true
			}
		}
		return false
	}
	return dfs(startID)
}

func diagOverlapsRange(d Diagnostic, r *SyntaxRange) bool {
	if r == nil {
		return false
	}
	if d.EndByte > 0 || d.StartByte > 0 {
		dEnd := d.EndByte
		if dEnd <= d.StartByte {
			dEnd = d.StartByte + 1
		}
		rEnd := r.EndByte
		if rEnd <= r.StartByte {
			rEnd = r.StartByte + 1
		}
		return d.StartByte < rEnd && dEnd > r.StartByte
	}
	return d.Line >= r.StartLine && d.Line <= r.EndLine
}

// attachDiagnosticsToNodes maps rejected-step kernel errors (`Severity == "error"`) onto the
// innermost attempted tactic node whose byte span overlaps the diagnostic.
// Open proof obligations (`Status == "open"` / `RuleKind == "open"`) represent unattempted subgoals
// rather than rejected tactic steps, so they are never overwritten with `Status = "error"`.
func attachDiagnosticsToNodes(forest *ProofForest) {
	if forest == nil || len(forest.Diagnostics) == 0 {
		return
	}
	for _, d := range forest.Diagnostics {
		if d.Severity != "error" {
			continue
		}
		for tIdx := range forest.Trees {
			tr := &forest.Trees[tIdx]
			inTree := false
			if tr.Range != nil && (d.StartByte > 0 || d.EndByte > 0) {
				inTree = diagOverlapsRange(d, tr.Range)
				// Only attach trailing inter-declaration errors (after `tr.Range.EndByte`) when the kernel
				// itself marked `tr` as errored (e.g. an unclosed tactic at declaration tail), so skipped
				// non-theorem commands (`#eval`, rejected declarations) between theorems never taint `tr`.
				if !inTree && (tr.Verdict == "error" || tr.Verdict == "") && d.StartByte >= tr.Range.StartByte {
					upperByte := len(forest.Source) + 1
					if tIdx+1 < len(forest.Trees) && forest.Trees[tIdx+1].Range != nil {
						upperByte = forest.Trees[tIdx+1].Range.StartByte
					}
					if d.StartByte < upperByte || (d.StartByte == upperByte && tr.Verdict == "error") {
						inTree = true
					}
				}
			} else {
				upperLine := tr.EndLine
				if tr.Verdict == "error" || tr.Verdict == "" {
					upperLine = tr.EndLine + 1
					if tIdx+1 < len(forest.Trees) && forest.Trees[tIdx+1].StartLine > 0 {
						upperLine = forest.Trees[tIdx+1].StartLine - 1
					}
				}
				inTree = d.Line >= tr.StartLine && d.Line <= upperLine
			}
			if !inTree {
				continue
			}

			tr.Verdict = "error"
			var best *DerivationNode
			bestSpanLen := int(^uint(0) >> 1)

			isAttemptedStep := func(n *DerivationNode) bool {
				return n != nil && n.Status != "open"
			}

			for _, n := range tr.Nodes {
				if !isAttemptedStep(n) {
					continue
				}
				if n.Range != nil && diagOverlapsRange(d, n.Range) {
					spanLen := n.Range.EndByte - n.Range.StartByte
					if spanLen <= bestSpanLen {
						bestSpanLen = spanLen
						best = n
					}
				}
			}
			// Fallback to line proximity among attempted steps if diagnostic fell outside tactic sub-ranges
			if best == nil {
				for _, n := range tr.Nodes {
					if !isAttemptedStep(n) {
						continue
					}
					if n.SourceLine == d.Line {
						best = n
						break
					}
					if n.SourceLine <= d.Line && (best == nil || n.SourceLine >= best.SourceLine) {
						best = n
					}
				}
			}
			if best != nil {
				best.Status = "error"
				best.HasError = true
				best.Errors = append(best.Errors, d)
			}
			break
		}
	}
}

type prepHyp struct {
	h      Hypothesis
	norm   string
	head   string
	usable bool
}

func synthesizeLeanActions(tree *DerivationTree, node *DerivationNode, priorTheorems []DerivationTree) []RuleAction {
	actions := make([]RuleAction, 0, 14)
	goalNorm := normalizeFormula(node.Goal)
	effGoalHead := effectiveFormulaHead(node.GoalHead, goalNorm)
	isFalseGoal := effGoalHead == "False" || goalNorm == "False" || goalNorm == "⊥"
	isPropGoal := isNodePropGoal(node, effGoalHead, goalNorm)
	goalCanonKey := canonicalPropKey(goalNorm, effGoalHead)

	usedNames := make(map[string]bool, len(node.Hypotheses))
	hyps := make([]prepHyp, len(node.Hypotheses))
	hasInaccessibleHyp := false
	hasUneliminatedExists := false
	for i, h := range node.Hypotheses {
		usedNames[h.Name] = true
		norm := normalizeFormula(h.Type)
		head := effectiveFormulaHead(h.TypeHead, norm)
		usable := isUsableIdent(h.Name)
		hyps[i] = prepHyp{h: h, norm: norm, head: head, usable: usable}
		if !usable {
			hasInaccessibleHyp = true
		} else if isPropGoal && head == "Exists" {
			hasUneliminatedExists = true
		}
	}

	// 1. Direct Axiom / Exact Hypothesis Closers & Context Contradiction
	exactMatched := false
	hasUsableFalse := false
	for _, ph := range hyps {
		if !ph.usable {
			continue
		}
		directExact := ph.norm == goalNorm || (goalCanonKey != "" && canonicalPropKey(ph.norm, ph.head) == goalCanonKey)
		metaExact := !directExact && len(node.MetaVars) > 0 && matchesMetaVarGoalPattern(goalNorm, ph.norm, node.MetaVars)
		if directExact || metaExact {
			if directExact {
				exactMatched = true
			}
			actions = append(actions, RuleAction{
				ID:          "exact_" + ph.h.Name,
				RuleSymbol:  "Ax",
				Label:       "exact " + ph.h.Name,
				Category:    "close",
				Tactic:      "exact " + ph.h.Name,
				Description: fmt.Sprintf("Close goal directly using %s : %s", ph.h.Name, ph.h.Type),
				Recommended: true,
			})
		}
		if ph.head == "False" || ph.norm == "False" || ph.norm == "⊥" {
			hasUsableFalse = true
			actions = append(actions, RuleAction{
				ID:          "cases_false_" + ph.h.Name,
				RuleSymbol:  "⊥E",
				Label:       "cases " + ph.h.Name,
				Category:    "close",
				Tactic:      "cases " + ph.h.Name,
				Description: "Ex falso elimination from False hypothesis " + ph.h.Name,
				Recommended: true,
			})
		}
	}

	contradictionMatched := false
	if !hasUsableFalse && hasContextContradiction(hyps) {
		contradictionMatched = true
		actions = append(actions, RuleAction{
			ID:          "contradiction",
			RuleSymbol:  "⊥E",
			Label:       "⊥E (contradiction)",
			Category:    "close",
			Tactic:      "contradiction",
			Description: "Close goal from contradictory hypotheses in context Γ",
			Recommended: true,
		})
	}
	canRecommend := !exactMatched && !contradictionMatched

	if effGoalHead == "True" || goalNorm == "True" || goalNorm == "⊤" {
		actions = append(actions, RuleAction{
			ID:          "trivial",
			RuleSymbol:  "⊤I",
			Label:       "trivial",
			Category:    "close",
			Tactic:      "trivial",
			Description: "Close True goal immediately",
			Recommended: true,
		})
	}

	if effGoalHead == "Eq" {
		lhs, rhs := splitBinaryOp(goalNorm, "=")
		actions = append(actions, RuleAction{
			ID:          "rfl",
			RuleSymbol:  "=I",
			Label:       "rfl",
			Category:    "close",
			Tactic:      "rfl",
			Description: "Prove definitional/reflexive equality",
			Recommended: lhs != "" && lhs == rhs,
		})
	}

	// 2. Goal-Directed Introduction Rules (∀I, →I, ¬I, ∧I, ↔I, ∨I₁/₂, ∃I)
	introHead := effGoalHead
	if introHead == "→" {
		if _, _, isForall := peelForall(goalNorm); isForall {
			introHead = "∀"
		}
	}
	switch introHead {
	case "∀":
		vName := suggestBinderName(goalNorm, usedNames, "x")
		actions = append(actions, RuleAction{
			ID:          "intro",
			RuleSymbol:  "∀I",
			Label:       fmt.Sprintf("∀I (intro %s)", vName),
			Category:    "intro",
			Tactic:      "intro " + vName,
			Description: "Introduce universal quantifier binder into context Γ",
			Recommended: true,
		})
	case "→":
		if parts := splitTopLevelArrows(goalNorm); len(parts) >= 2 {
			hName := suggestArrowIntroName(parts[0], usedNames)
			actions = append(actions, RuleAction{
				ID:          "intro",
				RuleSymbol:  "→I",
				Label:       fmt.Sprintf("→I (intro %s)", hName),
				Category:    "intro",
				Tactic:      "intro " + hName,
				Description: fmt.Sprintf("Assume %s : %s and prove %s", hName, parts[0], strings.Join(parts[1:], " → ")),
				Recommended: true,
			})
		}
	case "Not", "Ne":
		hName := suggestNegIntroName(goalNorm, effGoalHead, usedNames)
		desc := "Assume negated proposition and prove False"
		if effGoalHead == "Ne" {
			if lhs, rhs := splitBinaryOp(goalNorm, "≠"); lhs != "" && rhs != "" {
				desc = fmt.Sprintf("Assume %s : %s = %s and prove False", hName, lhs, rhs)
			}
		}
		actions = append(actions, RuleAction{
			ID:          "intro_neg",
			RuleSymbol:  "¬I",
			Label:       fmt.Sprintf("¬I (intro %s)", hName),
			Category:    "intro",
			Tactic:      "intro " + hName,
			Description: desc,
			Recommended: true,
		})
	case "And":
		desc := "Split conjunction into left and right subgoals"
		if lConj, rConj := splitBinaryOp(goalNorm, "∧"); lConj != "" && rConj != "" {
			desc = fmt.Sprintf("Split conjunction into ⊢ %s and ⊢ %s", lConj, rConj)
		}
		actions = append(actions, RuleAction{
			ID:          "constructor_and",
			RuleSymbol:  "∧I",
			Label:       "∧I (constructor)",
			Category:    "intro",
			Tactic:      "constructor",
			Description: desc,
			Recommended: true,
		})
	case "Iff":
		actions = append(actions, RuleAction{
			ID:          "constructor_iff",
			RuleSymbol:  "↔I",
			Label:       "↔I (constructor)",
			Category:    "intro",
			Tactic:      "constructor",
			Description: "Split bi-implication into forward and backward directions",
			Recommended: true,
		})
	case "Or":
		lDisj, rDisj := splitBinaryOp(goalNorm, "∨")
		lDesc, rDesc := "Prove left disjunct", "Prove right disjunct"
		if lDisj != "" && rDisj != "" {
			lDesc += ": " + lDisj
			rDesc += ": " + rDisj
		}
		actions = append(actions,
			RuleAction{
				ID:          "left",
				RuleSymbol:  "∨I₁",
				Label:       "∨I₁ (left)",
				Category:    "intro",
				Tactic:      "left",
				Description: lDesc,
			},
			RuleAction{
				ID:          "right",
				RuleSymbol:  "∨I₂",
				Label:       "∨I₂ (right)",
				Category:    "intro",
				Tactic:      "right",
				Description: rDesc,
			},
		)
	case "Exists":
		actions = append(actions,
			RuleAction{
				ID:          "exists_meta",
				RuleSymbol:  "∃I",
				Label:       "∃I (Exists.intro ?m)",
				Category:    "intro",
				Tactic:      "apply Exists.intro",
				Description: "Defer witness choice via coupled metavariable ?w",
				Recommended: !hasUneliminatedExists && canRecommend,
			},
			RuleAction{
				ID:          "exists_witness",
				RuleSymbol:  "∃I",
				Label:       "∃I (exists witness…)",
				Category:    "intro",
				Tactic:      "exists",
				Description: "Instantiate existential quantifier with a concrete term",
				NeedsInput:  true,
				InputLabel:  "Witness term",
				Placeholder: "a₀",
			},
		)
	}

	// 3. Backward Chaining (`apply h` from Context Γ and reusable Forest Theorems)
	hasNegHyp := false
	for _, ph := range hyps {
		if !ph.usable {
			continue
		}
		arity, concl := inspectArrowSignature(ph.norm)
		if effGoalHead != "Sort" && isSortConclusion(ph.h.ConclusionHead, concl) {
			continue
		}
		if isNegOrNeConclusion(ph.h.ConclusionHead, concl) || ph.h.ConclusionHead == "False" || concl == "False" || concl == "⊥" {
			hasNegHyp = true
		}

		quantVars, _ := peelAllForalls(ph.norm)
		if arity > 0 && conclusionCompatibleWithScope(ph.h.ConclusionHead, effGoalHead, concl, goalNorm, quantVars, false) {
			actions = append(actions, RuleAction{
				ID:          "apply_" + ph.h.Name,
				RuleSymbol:  "App",
				Label:       fmt.Sprintf("App (%s)", ph.h.Name),
				Category:    "apply",
				Tactic:      "apply " + ph.h.Name,
				Description: fmt.Sprintf("Backward chaining via %s : %s", ph.h.Name, ph.h.Type),
				Recommended: concl == goalNorm && canRecommend,
			})
		} else if isFalseGoal && isNegOrNeConclusion(ph.h.ConclusionHead, concl) {
			actions = append(actions, RuleAction{
				ID:          "apply_" + ph.h.Name,
				RuleSymbol:  "App",
				Label:       fmt.Sprintf("App (%s)", ph.h.Name),
				Category:    "apply",
				Tactic:      "apply " + ph.h.Name,
				Description: fmt.Sprintf("Eliminate negation via %s : %s", ph.h.Name, ph.h.Type),
				Recommended: canRecommend,
			})
		} else if ph.head == "Iff" {
			if lIff, rIff := splitBinaryOp(ph.norm, "↔"); lIff != "" && rIff != "" {
				if normalizeFormula(rIff) == goalNorm {
					actions = append(actions, RuleAction{
						ID:          "apply_mp_" + ph.h.Name,
						RuleSymbol:  "↔E₁",
						Label:       fmt.Sprintf("App (%s.mp)", ph.h.Name),
						Category:    "apply",
						Tactic:      "apply " + ph.h.Name + ".mp",
						Description: fmt.Sprintf("Prove %s from %s via %s : %s", rIff, lIff, ph.h.Name, ph.h.Type),
						Recommended: canRecommend,
					})
				}
				if normalizeFormula(lIff) == goalNorm {
					actions = append(actions, RuleAction{
						ID:          "apply_mpr_" + ph.h.Name,
						RuleSymbol:  "↔E₂",
						Label:       fmt.Sprintf("App (%s.mpr)", ph.h.Name),
						Category:    "apply",
						Tactic:      "apply " + ph.h.Name + ".mpr",
						Description: fmt.Sprintf("Prove %s from %s via %s : %s", lIff, rIff, ph.h.Name, ph.h.Type),
						Recommended: canRecommend,
					})
				}
			}
		}
	}

	callerNs := treeNamespaceFromQualified(tree)
	for _, thm := range priorTheorems {
		if thm.Name == "" || thm.ID == tree.ID || strings.HasPrefix(thm.Name, "example") {
			continue
		}
		_, concl := inspectArrowSignature(thm.Statement)
		if effGoalHead != "Sort" && isSortConclusion(thm.ConclusionHead, concl) {
			continue
		}
		quantVars, _ := peelAllForalls(thm.Statement)
		directMatch := conclusionCompatibleWithScope(thm.ConclusionHead, effGoalHead, concl, goalNorm, quantVars, true)
		negFalseMatch := !directMatch && isFalseGoal && isNegOrNeConclusion(thm.ConclusionHead, concl)
		if directMatch || negFalseMatch {
			refName := formatScopedTheoremRef(callerNs, &thm)
			desc := fmt.Sprintf("Apply theorem %s : %s", refName, thm.Statement)
			if thm.OriginModule != "" {
				desc = fmt.Sprintf("Apply imported theorem %s (from %s) : %s", refName, thm.OriginModule, thm.Statement)
			}
			actions = append(actions, RuleAction{
				ID:          "lemma_" + refName,
				RuleSymbol:  "Lem",
				Label:       fmt.Sprintf("Lem (%s)", truncateStr(refName, 20)),
				Category:    "apply",
				Tactic:      "apply " + refName,
				Description: desc,
				Recommended: directMatch && concl == goalNorm && canRecommend,
			})
		}
	}

	// 4. Context Elimination (`cases`, `induction`, `rw`, `exfalso`)
	for _, ph := range hyps {
		if !ph.usable {
			continue
		}
		h := ph.h
		switch ph.head {
		case "Or":
			if !isPropGoal {
				continue
			}
			lD, rD := splitBinaryOp(ph.norm, "∨")
			hl := suggestHypNameFromProp(lD, usedNames)
			usedTmp := cloneBoolMap(usedNames)
			usedTmp[hl] = true
			hr := suggestHypNameFromProp(rD, usedTmp)
			actions = append(actions, RuleAction{
				ID:          "cases_or_" + h.Name,
				RuleSymbol:  "∨E",
				Label:       fmt.Sprintf("∨E (cases %s)", h.Name),
				Category:    "elim",
				Tactic:      fmt.Sprintf("cases %s with\n| inl %s =>\n  sorry\n| inr %s =>\n  sorry", h.Name, hl, hr),
				Description: fmt.Sprintf("Case split on %s : %s", h.Name, h.Type),
				Recommended: canRecommend,
			})
		case "And":
			lC, rC := splitBinaryOp(ph.norm, "∧")
			h1 := suggestHypNameFromProp(lC, usedNames)
			usedTmp := cloneBoolMap(usedNames)
			usedTmp[h1] = true
			h2 := suggestHypNameFromProp(rC, usedTmp)
			actions = append(actions, RuleAction{
				ID:          "cases_and_" + h.Name,
				RuleSymbol:  "∧E",
				Label:       fmt.Sprintf("∧E (cases %s)", h.Name),
				Category:    "elim",
				Tactic:      fmt.Sprintf("cases %s with\n| intro %s %s =>\n  sorry", h.Name, h1, h2),
				Description: fmt.Sprintf("Destructure conjunction %s : %s", h.Name, h.Type),
			})
		case "Exists":
			if !isPropGoal {
				continue
			}
			exV, _, ok := peelExists(ph.norm)
			if !ok || exV == "" {
				exV = "w"
			}
			w := freshIdent(exV, usedNames)
			usedTmp := cloneBoolMap(usedNames)
			usedTmp[w] = true
			hw := freshIdent("h"+w, usedTmp)
			actions = append(actions, RuleAction{
				ID:          "cases_ex_" + h.Name,
				RuleSymbol:  "∃E",
				Label:       fmt.Sprintf("∃E (cases %s)", h.Name),
				Category:    "elim",
				Tactic:      fmt.Sprintf("cases %s with\n| intro %s %s =>\n  sorry", h.Name, w, hw),
				Description: fmt.Sprintf("Obtain witness from %s : %s", h.Name, h.Type),
				Recommended: canRecommend,
			})
		case "Nat":
			k := freshIdent("k", usedNames)
			usedTmp := cloneBoolMap(usedNames)
			usedTmp[k] = true
			ih := freshIdent("ih", usedTmp)
			actions = append(actions, RuleAction{
				ID:          "ind_" + h.Name,
				RuleSymbol:  "Ind",
				Label:       fmt.Sprintf("Ind (induction %s)", h.Name),
				Category:    "elim",
				Tactic:      fmt.Sprintf("induction %s with\n| zero =>\n  sorry\n| succ %s %s =>\n  sorry", h.Name, k, ih),
				Description: fmt.Sprintf("Structural induction on %s : Nat", h.Name),
			})
		case "List":
			hd := freshIdent("x", usedNames)
			usedTmp := cloneBoolMap(usedNames)
			usedTmp[hd] = true
			tl := freshIdent("xs", usedTmp)
			usedTmp[tl] = true
			ih := freshIdent("ih", usedTmp)
			actions = append(actions, RuleAction{
				ID:          "ind_list_" + h.Name,
				RuleSymbol:  "Ind",
				Label:       fmt.Sprintf("Ind (induction %s)", h.Name),
				Category:    "elim",
				Tactic:      fmt.Sprintf("induction %s with\n| nil =>\n  sorry\n| cons %s %s %s =>\n  sorry", h.Name, hd, tl, ih),
				Description: fmt.Sprintf("Structural induction on %s : %s", h.Name, h.Type),
			})
		case "Bool":
			actions = append(actions, RuleAction{
				ID:          "cases_bool_" + h.Name,
				RuleSymbol:  "Cases",
				Label:       fmt.Sprintf("Cases (cases %s)", h.Name),
				Category:    "elim",
				Tactic:      fmt.Sprintf("cases %s with\n| false =>\n  sorry\n| true =>\n  sorry", h.Name),
				Description: fmt.Sprintf("Case split on %s : Bool", h.Name),
			})
		case "Option":
			v := freshIdent("x", usedNames)
			actions = append(actions, RuleAction{
				ID:          "cases_option_" + h.Name,
				RuleSymbol:  "Cases",
				Label:       fmt.Sprintf("Cases (cases %s)", h.Name),
				Category:    "elim",
				Tactic:      fmt.Sprintf("cases %s with\n| none =>\n  sorry\n| some %s =>\n  sorry", h.Name, v),
				Description: fmt.Sprintf("Case split on %s : %s", h.Name, h.Type),
			})
		case "Eq", "Iff":
			actions = appendRewriteActions(actions, h.Name, ph.norm, ph.head, goalNorm, nil, canRecommend)
		case "∀":
			if quantVars, qBody := peelAllForalls(ph.norm); len(quantVars) > 0 {
				actions = appendRewriteActions(actions, h.Name, qBody, inferFormulaHead(qBody), goalNorm, quantVars, canRecommend)
			}
		}
	}

	if !isFalseGoal && effGoalHead != "True" && hasNegHyp && canRecommend {
		actions = append(actions, RuleAction{
			ID:          "exfalso",
			RuleSymbol:  "⊥E",
			Label:       "⊥E (exfalso)",
			Category:    "elim",
			Tactic:      "exfalso",
			Description: "Reduce goal to False (ex falso quodlibet) to apply negated hypotheses",
		})
	}

	// 5. Forward Cut Rule (`have h : Prop := by`)
	cutName := freshIdent("h_cut", usedNames)
	actions = append(actions, RuleAction{
		ID:          "have_cut",
		RuleSymbol:  "Cut",
		Label:       "Have (cut…)",
		Category:    "cut",
		Tactic:      "have",
		Description: "Introduce an intermediate lemma cut (Γ ⊢ ψ and Γ, ψ ⊢ φ)",
		NeedsInput:  true,
		InputLabel:  "Cut lemma (name : Prop)",
		Placeholder: cutName + " : Prop",
	})

	// 6. Kernel Automation Macros
	if offerOmega, recommendOmega := evaluateOmegaCandidate(effGoalHead, goalNorm, node.Hypotheses); offerOmega {
		actions = append(actions, RuleAction{
			ID:          "omega",
			RuleSymbol:  "Auto",
			Label:       "omega",
			Category:    "auto",
			Tactic:      "omega",
			Description: "Linear integer & natural number arithmetic solver",
			Recommended: recommendOmega && canRecommend,
		})
	}
	actions = append(actions, RuleAction{
		ID:          "simp",
		RuleSymbol:  "Auto",
		Label:       "simp",
		Category:    "auto",
		Tactic:      "simp",
		Description: "Lean 4 simplifier tactic",
	})
	if canRecommend && (len(node.MetaVars) > 0 || hasInaccessibleHyp) && len(node.Hypotheses) > 0 {
		actions = append(actions, RuleAction{
			ID:          "assumption",
			RuleSymbol:  "Ax",
			Label:       "assumption",
			Category:    "close",
			Tactic:      "assumption",
			Description: "Search context Γ for a matching hypothesis",
		})
	}

	return actions
}

func appendRewriteActions(actions []RuleAction, hypName, bodyNorm, bodyHead, goalNorm string, quantVars map[string]bool, canRecommend bool) []RuleAction {
	var op, ruleSym, idPrefix, arrowSym string
	switch bodyHead {
	case "Eq":
		op, ruleSym, idPrefix, arrowSym = "=", "=E", "rw_", "→"
	case "Iff":
		op, ruleSym, idPrefix, arrowSym = "↔", "↔E", "rw_iff_", "↔"
	default:
		return actions
	}
	lhs, rhs := splitBinaryOp(bodyNorm, op)
	if lhs == "" || rhs == "" {
		return actions
	}
	skipWholeIff := bodyHead == "Iff" && len(quantVars) == 0
	if rewriteSideMatchesGoal(lhs, goalNorm, quantVars) && (!skipWholeIff || normalizeFormula(lhs) != goalNorm) {
		actions = append(actions, RuleAction{
			ID:          idPrefix + hypName,
			RuleSymbol:  ruleSym,
			Label:       fmt.Sprintf("rw [%s]", hypName),
			Category:    "rewrite",
			Tactic:      fmt.Sprintf("rw [%s]", hypName),
			Description: fmt.Sprintf("Rewrite %s %s %s in goal", lhs, arrowSym, rhs),
			Recommended: canRecommend,
		})
	}
	if rewriteSideMatchesGoal(rhs, goalNorm, quantVars) && (!skipWholeIff || normalizeFormula(rhs) != goalNorm) {
		actions = append(actions, RuleAction{
			ID:          idPrefix + "rev_" + hypName,
			RuleSymbol:  ruleSym,
			Label:       fmt.Sprintf("rw [← %s]", hypName),
			Category:    "rewrite",
			Tactic:      fmt.Sprintf("rw [← %s]", hypName),
			Description: fmt.Sprintf("Rewrite %s %s %s in goal", rhs, arrowSym, lhs),
		})
	}
	return actions
}

func normalizeFormula(s string) string {
	return stripOuterParens(normalizeLogicalOps(strings.TrimSpace(s)))
}

// effectiveFormulaHead returns the Lean kernel AST head when available, falling back to
// precedence-accurate syntactic head inference (`∀`/`∃` < `↔`(20) < `→`(25) < `∨`(30) < `∧`(35) < `¬`(40) < `=`/`≠`(50)).
func effectiveFormulaHead(kernelHead, norm string) string {
	if kh := strings.TrimSpace(kernelHead); kh != "" {
		return kh
	}
	return inferFormulaHead(norm)
}

func inferFormulaHead(s string) string {
	norm := normalizeFormula(s)
	if norm == "" {
		return ""
	}
	if norm == "True" || norm == "⊤" {
		return "True"
	}
	if norm == "False" || norm == "⊥" {
		return "False"
	}
	if _, _, ok := peelForall(norm); ok {
		return "∀"
	}
	if _, _, ok := peelExists(norm); ok {
		return "Exists"
	}
	if l, r := splitBinaryOp(norm, "↔"); l != "" && r != "" {
		return "Iff"
	}
	if parts := splitTopLevelArrows(norm); len(parts) >= 2 {
		return "→"
	}
	if l, r := splitBinaryOp(norm, "∨"); l != "" && r != "" {
		return "Or"
	}
	if l, r := splitBinaryOp(norm, "∧"); l != "" && r != "" {
		return "And"
	}
	if strings.HasPrefix(norm, "¬") || strings.HasPrefix(norm, "Not ") {
		return "Not"
	}
	if l, r := splitBinaryOp(norm, "≠"); l != "" && r != "" {
		return "Ne"
	}
	if l, r := splitBinaryOp(norm, "="); l != "" && r != "" {
		return "Eq"
	}
	if norm == "Nat" || norm == "ℕ" {
		return "Nat"
	}
	if norm == "Bool" {
		return "Bool"
	}
	if norm == "List" || strings.HasPrefix(norm, "List ") {
		return "List"
	}
	if norm == "Option" || strings.HasPrefix(norm, "Option ") {
		return "Option"
	}
	return ""
}

func peelNegationTarget(norm string) string {
	s := normalizeFormula(norm)
	if strings.HasPrefix(s, "¬") {
		return normalizeFormula(strings.TrimPrefix(s, "¬"))
	}
	if strings.HasPrefix(s, "Not ") {
		return normalizeFormula(strings.TrimPrefix(s, "Not "))
	}
	return ""
}

func isNegOrNeConclusion(conclHead, conclNorm string) bool {
	ch := strings.TrimSpace(conclHead)
	if ch == "Not" || ch == "Ne" {
		return true
	}
	if ch != "" && ch != "*" {
		return false
	}
	inferred := inferFormulaHead(conclNorm)
	return inferred == "Not" || inferred == "Ne"
}

func extractNegatedProp(norm, effHead string) (string, bool) {
	switch effHead {
	case "Not":
		body := peelNegationTarget(norm)
		return body, body != ""
	case "Ne":
		if l, r := splitBinaryOp(norm, "≠"); l != "" && r != "" {
			return normalizeFormula(l) + " = " + normalizeFormula(r), true
		}
	case "→":
		if parts := splitTopLevelArrows(norm); len(parts) == 2 {
			if tail := normalizeFormula(parts[1]); tail == "False" || tail == "⊥" {
				body := normalizeFormula(parts[0])
				return body, body != ""
			}
		}
	}
	return "", false
}

// canonicalPropKey maps definitionally identical negation/inequality forms (`¬P`, `P → False`,
// `a ≠ b`, `¬(a = b)`, `(a = b) → False`) to a shared key so `exact` and `contradiction` match across forms.
func canonicalPropKey(norm, effHead string) string {
	if norm == "" {
		return ""
	}
	if effHead == "False" || norm == "False" || norm == "⊥" {
		return "False"
	}
	if effHead == "True" || norm == "True" || norm == "⊤" {
		return "True"
	}
	if body, ok := extractNegatedProp(norm, effHead); ok {
		return "(" + body + ") → False"
	}
	return norm
}

func negatedTargetOf(norm, effHead string) (target string, immediate bool) {
	if effHead == "False" || norm == "False" || norm == "⊥" {
		return "", true
	}
	if effHead == "Eq" {
		if l, r := splitBinaryOp(norm, "="); (l == "true" && r == "false") || (l == "false" && r == "true") {
			return "", true
		}
		return "", false
	}
	body, ok := extractNegatedProp(norm, effHead)
	if !ok {
		return "", false
	}
	if body == "True" || body == "⊤" {
		return "", true
	}
	if inferFormulaHead(body) == "Eq" {
		if l, r := splitBinaryOp(body, "="); l != "" && l == r {
			return "", true
		}
	}
	return body, false
}

func hasContextContradiction(hyps []prepHyp) bool {
	if len(hyps) == 0 {
		return false
	}
	posProps := make(map[string]bool, len(hyps)*2)
	negTargets := make([]string, 0, len(hyps))

	for _, ph := range hyps {
		if ph.norm == "" {
			continue
		}
		posProps[ph.norm] = true
		if canon := canonicalPropKey(ph.norm, ph.head); canon != "" {
			posProps[canon] = true
		}
		target, immediate := negatedTargetOf(ph.norm, ph.head)
		if immediate {
			return true
		}
		if target != "" {
			negTargets = append(negTargets, target)
			if tCanon := canonicalPropKey(target, inferFormulaHead(target)); tCanon != "" {
				negTargets = append(negTargets, tCanon)
			}
		}
	}
	for _, t := range negTargets {
		if posProps[t] {
			return true
		}
	}
	return false
}

func isUsableIdent(name string) bool {
	return !strings.Contains(name, "✝") && isValidLeanIdent(name)
}

func freshIdent(base string, used map[string]bool) string {
	clean := strings.TrimSpace(base)
	if clean == "" {
		clean = "h"
	}
	if !used[clean] {
		return clean
	}
	for _, sub := range []string{"₁", "₂", "₃", "₄", "₅", "₆"} {
		if cand := clean + sub; !used[cand] {
			return cand
		}
	}
	for i := 2; i < 100; i++ {
		if cand := fmt.Sprintf("%s_%d", clean, i); !used[cand] {
			return cand
		}
	}
	return clean + "_next"
}

func suggestBinderName(forallGoal string, used map[string]bool, fallback string) string {
	if head, _, ok := peelForall(forallGoal); ok {
		for _, v := range extractBinderVarNames(head) {
			if isUsableIdent(v) {
				return freshIdent(v, used)
			}
		}
	}
	return freshIdent(fallback, used)
}

func suggestArrowIntroName(lhs string, used map[string]bool) string {
	trimmed := strings.TrimSpace(lhs)
	if strings.HasPrefix(trimmed, "(") && strings.HasSuffix(trimmed, ")") {
		inner := strings.TrimSpace(trimmed[1 : len(trimmed)-1])
		if colon := strings.Index(inner, ":"); colon > 0 {
			fields := strings.Fields(strings.TrimSpace(inner[:colon]))
			if len(fields) == 1 && isUsableIdent(fields[0]) {
				return freshIdent(fields[0], used)
			}
		}
	}
	return suggestHypNameFromProp(lhs, used)
}

func alnumWords(s string) []string {
	return strings.FieldsFunc(s, func(r rune) bool {
		return !((r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9'))
	})
}

func suggestNegIntroName(goalNorm, effGoalHead string, used map[string]bool) string {
	if effGoalHead == "Ne" {
		return freshIdent("heq", used)
	}
	body := peelNegationTarget(goalNorm)
	if body == "" {
		return freshIdent("hn", used)
	}
	if inner := peelNegationTarget(body); inner != "" {
		if fields := alnumWords(inner); len(fields) == 1 && len(fields[0]) <= 4 {
			return freshIdent("hn"+strings.ToLower(fields[0]), used)
		}
		return freshIdent("hn", used)
	}
	if fields := alnumWords(body); len(fields) == 1 && len(fields[0]) <= 4 {
		return freshIdent("h"+strings.ToLower(fields[0]), used)
	}
	return freshIdent("hn", used)
}

func suggestHypNameFromProp(prop string, used map[string]bool) string {
	p := stripOuterParens(strings.TrimSpace(prop))
	if fields := alnumWords(p); len(fields) > 0 && len(fields[0]) <= 4 {
		return freshIdent("h"+strings.ToLower(fields[0]), used)
	}
	return freshIdent("h", used)
}

func inspectArrowSignature(typ string) (arity int, conclusion string) {
	work := normalizeFormula(typ)
	for {
		if binderHead, body, ok := peelForall(work); ok {
			if n := len(extractBinderVarNames(binderHead)); n > 0 {
				arity += n
			} else {
				arity++
			}
			work = normalizeFormula(body)
			continue
		}
		if _, _, isEx := peelExists(work); isEx {
			break
		}
		if lIff, rIff := splitBinaryOp(work, "↔"); lIff != "" && rIff != "" {
			break
		}
		parts := splitTopLevelArrows(work)
		if len(parts) <= 1 {
			break
		}
		arity += len(parts) - 1
		work = normalizeFormula(parts[len(parts)-1])
	}
	return arity, work
}

func isLogicalOrBuiltinHead(h string) bool {
	switch h {
	case "True", "False", "∀", "Exists", "Iff", "→", "Or", "And", "Not", "Ne", "Eq", "Nat", "Bool", "List", "Option", "Sort":
		return true
	}
	return false
}

func isSortConclusion(conclHead, conclNorm string) bool {
	if strings.TrimSpace(conclHead) == "Sort" {
		return true
	}
	return conclNorm == "Prop" || conclNorm == "Type" || conclNorm == "Sort" ||
		strings.HasPrefix(conclNorm, "Type ") || strings.HasPrefix(conclNorm, "Sort ")
}

func isNodePropGoal(node *DerivationNode, effGoalHead, goalNorm string) bool {
	if node == nil {
		return true
	}
	if node.NonPropGoal || isSortConclusion(effGoalHead, goalNorm) {
		return false
	}
	for _, tp := range node.TypeParams {
		if tp.Name == goalNorm && tp.Type != "Prop" {
			return false
		}
	}
	return true
}

func extractBinderVarNames(binderHead string) []string {
	var out []string
	s := strings.TrimSpace(binderHead)
	if s == "" {
		return nil
	}
	depth := 0
	groupStart := -1
	var openDelim rune
	hasGroups := false
	for i, r := range s {
		switch r {
		case '(', '{', '[':
			if depth == 0 {
				groupStart = i + len(string(r))
				openDelim = r
				hasGroups = true
			}
			depth++
		case ')', '}', ']':
			if depth > 0 {
				depth--
				if depth == 0 && groupStart >= 0 {
					inner := s[groupStart:i]
					colon := strings.Index(inner, ":")
					// Instance binders like `[DecidableEq α]` without `:` have no named variable before `:`.
					if openDelim == '[' && colon < 0 {
						groupStart = -1
						continue
					}
					if colon >= 0 {
						inner = inner[:colon]
					}
					for _, f := range strings.Fields(inner) {
						if isValidLeanIdent(f) {
							out = append(out, f)
						}
					}
					groupStart = -1
				}
			}
		}
	}
	if hasGroups {
		return out
	}
	if colon := strings.Index(s, ":"); colon >= 0 {
		s = s[:colon]
	}
	for _, f := range strings.Fields(s) {
		if isValidLeanIdent(f) {
			out = append(out, f)
		}
	}
	return out
}

func peelAllForalls(norm string) (quantVars map[string]bool, body string) {
	work := normalizeFormula(norm)
	for {
		head, rest, ok := peelForall(work)
		if !ok {
			break
		}
		if quantVars == nil {
			quantVars = map[string]bool{}
		}
		for _, v := range extractBinderVarNames(head) {
			quantVars[v] = true
		}
		work = normalizeFormula(rest)
	}
	return quantVars, work
}

func eqSideHeadCompatible(conclSide, goalSide string, quantVars map[string]bool) bool {
	cs := normalizeFormula(conclSide)
	gs := normalizeFormula(goalSide)
	if cs == "" || gs == "" || cs == gs || quantVars[cs] {
		return true
	}
	// Check top-level arithmetic/list binary operator mismatch (`f x` cannot unify with `f a + 1`)
	for _, op := range []string{"+", "-", "*", "++", "::"} {
		cl, _ := splitBinaryOp(cs, op)
		gl, _ := splitBinaryOp(gs, op)
		if (cl != "") != (gl != "") {
			return false
		}
	}
	cFields := extractTacticIdentTokens(cs)
	gFields := extractTacticIdentTokens(gs)
	if len(cFields) == 0 || len(gFields) == 0 {
		return true
	}
	if strings.Contains(cs, " ") && !strings.Contains(gs, " ") && !quantVars[cFields[0]] {
		return false
	}
	if quantVars[cFields[0]] {
		return true
	}
	return cFields[0] == gFields[0] || shortDeclName(cFields[0]) == shortDeclName(gFields[0])
}

func isShortTypeVarToken(tok string) bool {
	if tok == "" {
		return false
	}
	runes := []rune(tok)
	if len(runes) > 3 {
		return false
	}
	r0 := runes[0]
	isTypeLead := (r0 >= 'A' && r0 <= 'Z') || (r0 >= 'α' && r0 <= 'ω') || (r0 >= 'Α' && r0 <= 'Ω')
	if !isTypeLead {
		return false
	}
	for _, r := range runes[1:] {
		if !((r >= '0' && r <= '9') || (r >= '₀' && r <= '₉') || r == '\'') {
			return false
		}
	}
	return true
}

func conclusionCompatibleWithScope(conclHead, goalHead, concl, goal string, quantVars map[string]bool, isPolymorphicTheorem bool) bool {
	c := normalizeFormula(concl)
	g := normalizeFormula(goal)
	if c == "" || g == "" {
		return false
	}
	if c == g {
		return true
	}

	cInf := inferFormulaHead(c)
	gInf := inferFormulaHead(g)
	if (conclHead == "Eq" || cInf == "Eq") && (goalHead == "Eq" || gInf == "Eq") {
		cl, cr := splitBinaryOp(c, "=")
		gl, gr := splitBinaryOp(g, "=")
		if cl != "" && cr != "" && gl != "" && gr != "" {
			return eqSideHeadCompatible(cl, gl, quantVars) && eqSideHeadCompatible(cr, gr, quantVars)
		}
	}

	if conclHead != "" && goalHead != "" {
		if conclHead == "*" || goalHead == "*" {
			return true
		}
		if strings.HasPrefix(conclHead, "fvar:") {
			if isPolymorphicTheorem {
				return goalHead != "Sort"
			}
			return conclHead == goalHead
		}
		if strings.HasPrefix(goalHead, "fvar:") {
			return conclHead == goalHead
		}
		return conclHead == goalHead || shortDeclName(conclHead) == shortDeclName(goalHead)
	}

	// Syntactic fallback (when kernel AST heads are omitted)
	if isLogicalOrBuiltinHead(cInf) || isLogicalOrBuiltinHead(gInf) {
		if cInf != gInf {
			if isPolymorphicTheorem && cInf == "" {
				cToks := strings.Fields(c)
				if len(cToks) == 1 && isShortTypeVarToken(cToks[0]) {
					return true
				}
			}
			return cInf == "" && quantVars[c]
		}
		if cInf != "" {
			return true
		}
	}

	cHead := strings.Fields(c)
	gHead := strings.Fields(g)
	if len(cHead) > 0 && len(gHead) > 0 {
		if cHead[0] == gHead[0] || shortDeclName(cHead[0]) == shortDeclName(gHead[0]) {
			return len(cHead) > 1 || len(gHead) > 1
		}
		if quantVars[cHead[0]] {
			return true
		}
		if isPolymorphicTheorem && len(cHead) == 1 && isShortTypeVarToken(cHead[0]) {
			return true
		}
	}
	return false
}

func rewriteSideMatchesGoal(side, goalNorm string, quantVars map[string]bool) bool {
	s := normalizeFormula(side)
	if s == "" || goalNorm == "" {
		return false
	}
	if len(quantVars) == 0 {
		if isValidLeanIdent(s) {
			return containsIdentifier(goalNorm, s)
		}
		return strings.Contains(goalNorm, s)
	}
	idents := extractTacticIdentTokens(s)
	if len(idents) == 0 || quantVars[idents[0]] {
		return false
	}
	fixedCount := 0
	for _, id := range idents {
		if quantVars[id] || id == "True" || id == "False" || id == "Nat" || id == "Bool" || id == "List" || id == "Option" {
			continue
		}
		fixedCount++
		if !containsIdentifier(goalNorm, id) && !containsIdentifier(goalNorm, shortDeclName(id)) {
			return false
		}
	}
	return fixedCount > 0
}

func matchesMetaVarGoalPattern(goalNorm, hNorm string, metaVars []string) bool {
	if len(metaVars) == 0 || goalNorm == "" || hNorm == "" {
		return false
	}
	mvs := append([]string(nil), metaVars...)
	sort.Slice(mvs, func(i, j int) bool { return len(mvs[i]) > len(mvs[j]) })

	type seg struct {
		isMeta bool
		val    string
	}
	var segs []seg
	hasMeta := false
	for i := 0; i < len(goalNorm); {
		matchedMV := ""
		for _, mv := range mvs {
			if mv != "" && strings.HasPrefix(goalNorm[i:], mv) {
				nextIdx := i + len(mv)
				nextRune, _ := utf8.DecodeRuneInString(goalNorm[nextIdx:])
				if nextIdx == len(goalNorm) || !isLeanIdentPart(nextRune) {
					matchedMV = mv
					break
				}
			}
		}
		if matchedMV != "" {
			hasMeta = true
			segs = append(segs, seg{isMeta: true, val: matchedMV})
			i += len(matchedMV)
		} else {
			start := i
			i++
			for i < len(goalNorm) {
				hit := false
				for _, mv := range mvs {
					if mv != "" && strings.HasPrefix(goalNorm[i:], mv) {
						hit = true
						break
					}
				}
				if hit {
					break
				}
				i++
			}
			segs = append(segs, seg{isMeta: false, val: goalNorm[start:i]})
		}
	}
	if !hasMeta {
		return false
	}

	isBalancedSubterm := func(sub string) bool {
		t := strings.TrimSpace(sub)
		if t == "" {
			return false
		}
		depth := 0
		for _, r := range t {
			var underflow bool
			depth, underflow = stepBracketDepth(r, depth)
			if underflow {
				return false
			}
		}
		return depth == 0
	}

	var matchSegs func(si, pos int, bindings map[string]string) bool
	matchSegs = func(si, pos int, bindings map[string]string) bool {
		if si == len(segs) {
			return pos == len(hNorm)
		}
		cur := segs[si]
		if !cur.isMeta {
			if !strings.HasPrefix(hNorm[pos:], cur.val) {
				return false
			}
			return matchSegs(si+1, pos+len(cur.val), bindings)
		}
		if bound, ok := bindings[cur.val]; ok {
			if !strings.HasPrefix(hNorm[pos:], bound) {
				return false
			}
			return matchSegs(si+1, pos+len(bound), bindings)
		}
		if si == len(segs)-1 {
			cand := hNorm[pos:]
			if !isBalancedSubterm(cand) {
				return false
			}
			bindings[cur.val] = cand
			ok := matchSegs(si+1, len(hNorm), bindings)
			delete(bindings, cur.val)
			return ok
		}
		nextLit := ""
		if !segs[si+1].isMeta {
			nextLit = segs[si+1].val
		}
		for end := pos + 1; end <= len(hNorm); end++ {
			if end < len(hNorm) && !utf8.RuneStart(hNorm[end]) {
				continue
			}
			if nextLit != "" && !strings.HasPrefix(hNorm[end:], nextLit) {
				continue
			}
			cand := hNorm[pos:end]
			if !isBalancedSubterm(cand) {
				continue
			}
			bindings[cur.val] = cand
			if matchSegs(si+1, end, bindings) {
				return true
			}
			delete(bindings, cur.val)
		}
		return false
	}

	return matchSegs(0, 0, map[string]string{})
}

func evaluateOmegaCandidate(effGoalHead, goalNorm string, hyps []Hypothesis) (offer bool, recommend bool) {
	if !isArithmeticContext(goalNorm, hyps) {
		return false, false
	}
	goalAllowsOmega := false
	switch effGoalHead {
	case "Eq", "Ne", "LE.le", "LT.lt", "GE.ge", "GT.gt", "False", "Not", "And", "Or", "Iff":
		goalAllowsOmega = true
	default:
		if strings.ContainsAny(goalNorm, "≤≥<>=≠") || goalNorm == "False" || goalNorm == "⊥" {
			goalAllowsOmega = true
		}
	}
	if !goalAllowsOmega {
		return false, false
	}

	// Recommend `omega` (★) only when the goal itself is a pure linear arithmetic relation
	// over numeric variables/literals (no function applications `f a`, list ops `++`/`::`, projections `.length`, or `if`/`match`).
	if strings.Contains(goalNorm, "++") || strings.Contains(goalNorm, "::") || strings.Contains(goalNorm, ".") {
		return true, false
	}
	numVars := map[string]bool{}
	for _, h := range hyps {
		ht := normalizeFormula(h.Type)
		if ht == "Nat" || ht == "ℕ" || ht == "Int" || ht == "ℤ" {
			numVars[h.Name] = true
		}
	}

	hasComparisonOrArith := strings.ContainsAny(goalNorm, "+-≤≥<>")
	prevWasTermAtom := false
	runes := []rune(goalNorm)
	for i := 0; i < len(runes); {
		r := runes[i]
		if r == ' ' || r == '\t' {
			i++
			continue
		}
		if r == '(' || r == '{' || r == '[' {
			// In linear arithmetic, `(` cannot directly follow an identifier/literal (`f (x + 1)` is function app)
			if prevWasTermAtom {
				return true, false
			}
			i++
			continue
		}
		if r == ')' || r == '}' || r == ']' {
			prevWasTermAtom = true
			i++
			continue
		}
		if r >= '0' && r <= '9' {
			if prevWasTermAtom {
				return true, false
			}
			hasComparisonOrArith = true
			for i < len(runes) && runes[i] >= '0' && runes[i] <= '9' {
				i++
			}
			prevWasTermAtom = true
			continue
		}
		if isLeanIdentStart(r) {
			if prevWasTermAtom {
				// Two adjacent identifiers (`f a`, `size t`, `Even n`) indicate function/predicate application
				return true, false
			}
			start := i
			i++
			for i < len(runes) && isLeanIdentPart(runes[i]) {
				i++
			}
			tok := string(runes[start:i])
			if tok == "if" || tok == "then" || tok == "else" || tok == "match" || tok == "with" || tok == "fun" {
				return true, false
			}
			if tok == "True" || tok == "False" || tok == "Not" {
				prevWasTermAtom = false
				continue
			}
			if !numVars[tok] {
				return true, false
			}
			prevWasTermAtom = true
			continue
		}
		// Operator rune (`+`, `-`, `*`, `=`, `≠`, `≤`, `<`, `≥`, `>`, `∧`, `∨`, `¬`, `↔`, `→`)
		prevWasTermAtom = false
		i++
	}

	return true, hasComparisonOrArith
}

func isArithmeticContext(goal string, hyps []Hypothesis) bool {
	if strings.ContainsAny(goal, "ℕℤ+-*≤≥<>") || containsIdentifier(goal, "Nat") || containsIdentifier(goal, "Int") {
		return true
	}
	for _, h := range hyps {
		if h.Type == "Nat" || h.Type == "ℕ" || h.Type == "Int" || h.Type == "ℤ" {
			return true
		}
	}
	return false
}

func cloneBoolMap(src map[string]bool) map[string]bool {
	out := make(map[string]bool, len(src)+2)
	for k, v := range src {
		out[k] = v
	}
	return out
}
