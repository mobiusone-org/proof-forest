package lean

import (
	"fmt"
	"strings"
)

// EnrichForestForEditing annotates a ProofForest with prover metadata, editability flags,
// and context-aware rule suggestions for open subgoals.
func EnrichForestForEditing(forest *ProofForest) {
	EnrichForestForEditingWithImports(forest, nil)
}

// EnrichForestForEditingWithImports annotates a ProofForest while also surfacing theorems
// imported from sibling `.lean` files in the same workspace.
func EnrichForestForEditingWithImports(forest *ProofForest, imported []DerivationTree) {
	if forest == nil {
		return
	}
	if forest.Language == "" {
		forest.Language = "lean4"
	}
	if forest.FileExt == "" {
		forest.FileExt = ".lean"
	}

	// Build theorem call graph so any theorem in the Proof Forest (even one currently placed
	// later in the `.lean` file via `+ Theorem`) can be suggested if it creates no dependency cycle.
	callees := map[string][]string{} // treeID -> used lemma treeIDs
	for _, lk := range forest.LemmaLinks {
		callees[lk.ToTreeID] = appendUnique(callees[lk.ToTreeID], lk.FromTreeID)
	}

	// Map compiler error diagnostics onto their owning trees and derivation nodes
	attachDiagnosticsToNodes(forest)

	for tIdx := range forest.Trees {
		tree := &forest.Trees[tIdx]
		callableTheorems := collectAcyclicCallableTheorems(forest.Trees, tree.ID, callees)
		if len(imported) > 0 {
			callableTheorems = append(callableTheorems, imported...)
		}
		for _, n := range tree.Nodes {
			isUnifyLeaf := strings.HasPrefix(n.RuleName, "unify")
			n.LemmaRefs = collectNodeLemmaRefs(n, tree, forest.Trees, imported)
			if n.RuleKind == "open" || n.Status == "open" || n.HasError {
				n.CanEdit = n.SourceLine > 0
				n.CanPrune = n.HasError && n.RuleKind != "open" && n.SourceLine > 0 && !isUnifyLeaf
				if n.CanEdit {
					n.Actions = synthesizeLeanActions(tree, n, callableTheorems)
				}
			} else {
				n.CanEdit = false
				n.CanPrune = n.SourceLine > 0 && !isUnifyLeaf
			}
		}
	}
}

func collectNodeLemmaRefs(node *DerivationNode, ownerTree *DerivationTree, localTrees []DerivationTree, imported []DerivationTree) []TheoremRefTarget {
	raw := strings.TrimSpace(node.RawTactic)
	if raw == "" {
		raw = strings.TrimSpace(node.Tactic)
	}
	if raw == "" || node.RuleKind == "open" {
		return nil
	}

	words := extractTacticIdentTokens(raw)
	if len(words) == 0 {
		return nil
	}

	seen := map[string]bool{}
	var out []TheoremRefTarget

	for _, w := range words {
		if ownerTree != nil && w == ownerTree.Name {
			continue
		}
		for _, loc := range localTrees {
			if loc.ID == ownerTree.ID || loc.Name == "" || strings.HasPrefix(loc.Name, "example") {
				continue
			}
			shortLoc := loc.Name
			if dot := strings.LastIndex(loc.Name, "."); dot >= 0 {
				shortLoc = loc.Name[dot+1:]
			}
			if w == loc.Name || w == shortLoc {
				key := "local:" + loc.ID
				if !seen[key] {
					seen[key] = true
					out = append(out, TheoremRefTarget{
						Name:      loc.Name,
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
			shortExt := ext.Name
			if dot := strings.LastIndex(ext.Name, "."); dot >= 0 {
				shortExt = ext.Name[dot+1:]
			}
			if w == ext.Name || w == shortExt {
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
	isStart := func(r rune) bool {
		return (r >= 'A' && r <= 'Z') || (r >= 'a' && r <= 'z') || r == '_' || (r >= 0x0370 && r <= 0x03FF)
	}
	isPart := func(r rune) bool {
		return isStart(r) || (r >= '0' && r <= '9') || r == '\'' || r == '?' || r == '!'
	}
	for i := 0; i < n; {
		if isStart(runes[i]) {
			start := i
			i++
			for i < n {
				if isPart(runes[i]) {
					i++
				} else if runes[i] == '.' && i+1 < n && isStart(runes[i+1]) {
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
			if d.Line < tr.StartLine || d.Line > tr.EndLine+1 {
				continue
			}
			tr.Status = "open"
			var best *DerivationNode
			for _, n := range tr.Nodes {
				if n.SourceLine == d.Line {
					best = n
					break
				}
				if n.SourceLine <= d.Line && (best == nil || n.SourceLine >= best.SourceLine) {
					best = n
				}
			}
			if best == nil && len(tr.Nodes) > 0 {
				best = tr.Nodes[0]
			}
			if best != nil {
				best.HasError = true
				best.Errors = append(best.Errors, d)
			}
			break
		}
	}
}

func synthesizeLeanActions(tree *DerivationTree, node *DerivationNode, priorTheorems []DerivationTree) []RuleAction {
	actions := make([]RuleAction, 0, 12)
	goalNorm := normalizeFormula(node.Goal)
	usedNames := map[string]bool{}
	for _, h := range node.Hypotheses {
		usedNames[h.Name] = true
	}

	// 1. Direct Axiom / Exact Hypothesis Closers
	exactMatched := false
	for _, h := range node.Hypotheses {
		if !isUsableIdent(h.Name) {
			continue
		}
		hNorm := normalizeFormula(h.Type)
		if hNorm == goalNorm {
			exactMatched = true
			actions = append(actions, RuleAction{
				ID:          "exact_" + h.Name,
				RuleSymbol:  "Ax",
				Label:       "exact " + h.Name,
				Category:    "close",
				Tactic:      "exact " + h.Name,
				Description: fmt.Sprintf("Close goal directly using %s : %s", h.Name, h.Type),
				Recommended: true,
			})
		}
		if hNorm == "False" || hNorm == "⊥" {
			actions = append(actions, RuleAction{
				ID:          "cases_false_" + h.Name,
				RuleSymbol:  "⊥E",
				Label:       "cases " + h.Name,
				Category:    "close",
				Tactic:      "cases " + h.Name,
				Description: "Ex falso elimination from False hypothesis " + h.Name,
				Recommended: true,
			})
		}
	}

	if goalNorm == "True" || goalNorm == "⊤" {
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

	if lhs, rhs := splitBinaryOp(goalNorm, "="); lhs != "" && rhs != "" {
		isRefl := lhs == rhs
		actions = append(actions, RuleAction{
			ID:          "rfl",
			RuleSymbol:  "=I",
			Label:       "rfl",
			Category:    "close",
			Tactic:      "rfl",
			Description: "Prove definitional/reflexive equality",
			Recommended: isRefl,
		})
	}

	// 2. Goal-Directed Introduction Rules (→I, ∀I, ¬I, ∧I, ↔I, ∨I₁/₂, ∃I)
	if strings.HasPrefix(goalNorm, "∀ ") || strings.HasPrefix(goalNorm, "∀(") {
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
	} else if parts := splitTopLevelArrows(goalNorm); len(parts) >= 2 {
		hName := suggestHypNameFromProp(parts[0], usedNames)
		actions = append(actions, RuleAction{
			ID:          "intro",
			RuleSymbol:  "→I",
			Label:       fmt.Sprintf("→I (intro %s)", hName),
			Category:    "intro",
			Tactic:      "intro " + hName,
			Description: fmt.Sprintf("Assume %s : %s and prove %s", hName, parts[0], strings.Join(parts[1:], " → ")),
			Recommended: true,
		})
	} else if strings.HasPrefix(goalNorm, "¬") {
		hName := freshIdent("hn", usedNames)
		actions = append(actions, RuleAction{
			ID:          "intro_neg",
			RuleSymbol:  "¬I",
			Label:       fmt.Sprintf("¬I (intro %s)", hName),
			Category:    "intro",
			Tactic:      "intro " + hName,
			Description: "Assume negated proposition and prove False",
			Recommended: true,
		})
	}

	if lConj, rConj := splitBinaryOp(goalNorm, "∧"); lConj != "" && rConj != "" {
		actions = append(actions, RuleAction{
			ID:          "constructor_and",
			RuleSymbol:  "∧I",
			Label:       "∧I (constructor)",
			Category:    "intro",
			Tactic:      "constructor\n· sorry\n· sorry",
			Description: fmt.Sprintf("Split conjunction into ⊢ %s and ⊢ %s", lConj, rConj),
			Recommended: true,
		})
	} else if lIff, rIff := splitBinaryOp(goalNorm, "↔"); lIff != "" && rIff != "" {
		actions = append(actions, RuleAction{
			ID:          "constructor_iff",
			RuleSymbol:  "↔I",
			Label:       "↔I (constructor)",
			Category:    "intro",
			Tactic:      "constructor\n· sorry\n· sorry",
			Description: "Split bi-implication into forward and backward directions",
			Recommended: true,
		})
	}

	if lDisj, rDisj := splitBinaryOp(goalNorm, "∨"); lDisj != "" && rDisj != "" {
		actions = append(actions,
			RuleAction{
				ID:          "left",
				RuleSymbol:  "∨I₁",
				Label:       "∨I₁ (left)",
				Category:    "intro",
				Tactic:      "left\nsorry",
				Description: "Prove left disjunct: " + lDisj,
			},
			RuleAction{
				ID:          "right",
				RuleSymbol:  "∨I₂",
				Label:       "∨I₂ (right)",
				Category:    "intro",
				Tactic:      "right\nsorry",
				Description: "Prove right disjunct: " + rDisj,
			},
		)
	}

	if _, _, isEx := peelExists(goalNorm); isEx {
		actions = append(actions,
			RuleAction{
				ID:          "exists_meta",
				RuleSymbol:  "∃I",
				Label:       "∃I (Exists.intro ?m)",
				Category:    "intro",
				Tactic:      "apply Exists.intro\nsorry",
				Description: "Defer witness choice via coupled metavariable ?w",
				Recommended: true,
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
	for _, h := range node.Hypotheses {
		if !isUsableIdent(h.Name) {
			continue
		}
		arity, concl := inspectArrowSignature(h.Type)
		if arity > 0 && conclusionCompatible(concl, goalNorm) {
			strict := normalizeFormula(concl) == goalNorm
			actions = append(actions, RuleAction{
				ID:          "apply_" + h.Name,
				RuleSymbol:  "App",
				Label:       fmt.Sprintf("App (%s)", h.Name),
				Category:    "apply",
				Tactic:      buildApplyScaffold(h.Name, arity),
				Description: fmt.Sprintf("Backward chaining via %s : %s", h.Name, h.Type),
				Recommended: strict && !exactMatched,
			})
		}
	}

	for _, thm := range priorTheorems {
		if thm.Name == "" || thm.Name == tree.Name || strings.HasPrefix(thm.Name, "example") {
			continue
		}
		arity, concl := inspectTheoremForApply(thm)
		if conclusionCompatible(concl, goalNorm) {
			strict := normalizeFormula(concl) == goalNorm
			desc := fmt.Sprintf("Apply theorem %s : %s", thm.Name, thm.Statement)
			if thm.OriginModule != "" {
				desc = fmt.Sprintf("Apply imported theorem %s (from %s) : %s", thm.Name, thm.OriginModule, thm.Statement)
			}
			actions = append(actions, RuleAction{
				ID:          "lemma_" + thm.Name,
				RuleSymbol:  "Lem",
				Label:       fmt.Sprintf("Lem (%s)", truncateStr(thm.Name, 20)),
				Category:    "apply",
				Tactic:      buildApplyScaffold(thm.Name, arity),
				Description: desc,
				Recommended: strict && !exactMatched,
			})
		}
	}

	// 4. Context Elimination (`cases`, `induction`, `rw`)
	for _, h := range node.Hypotheses {
		if !isUsableIdent(h.Name) {
			continue
		}
		ht := normalizeFormula(h.Type)
		if lD, rD := splitBinaryOp(ht, "∨"); lD != "" && rD != "" {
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
				Recommended: !exactMatched,
			})
		} else if lC, rC := splitBinaryOp(ht, "∧"); lC != "" && rC != "" {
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
		} else if exV, _, isEx := peelExists(ht); isEx {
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
			})
		} else if ht == "Nat" || ht == "ℕ" {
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
				Description: fmt.Sprintf("Structural induction on %s : ℕ", h.Name),
			})
		} else if lhs, rhs := splitBinaryOp(ht, "="); lhs != "" && rhs != "" {
			if strings.Contains(goalNorm, lhs) {
				actions = append(actions, RuleAction{
					ID:          "rw_" + h.Name,
					RuleSymbol:  "=E",
					Label:       fmt.Sprintf("rw [%s]", h.Name),
					Category:    "rewrite",
					Tactic:      fmt.Sprintf("rw [%s]", h.Name),
					Description: fmt.Sprintf("Rewrite %s → %s in goal", lhs, rhs),
					Recommended: true,
				})
			}
			if strings.Contains(goalNorm, rhs) {
				actions = append(actions, RuleAction{
					ID:          "rw_rev_" + h.Name,
					RuleSymbol:  "=E",
					Label:       fmt.Sprintf("rw [← %s]", h.Name),
					Category:    "rewrite",
					Tactic:      fmt.Sprintf("rw [← %s]", h.Name),
					Description: fmt.Sprintf("Rewrite %s → %s in goal", rhs, lhs),
				})
			}
		}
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
	isArith := isArithmeticContext(goalNorm, node.Hypotheses)
	if isArith {
		actions = append(actions, RuleAction{
			ID:          "omega",
			RuleSymbol:  "Auto",
			Label:       "omega",
			Category:    "auto",
			Tactic:      "omega",
			Description: "Linear integer & natural number arithmetic solver",
			Recommended: true,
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
	if !exactMatched && len(node.Hypotheses) > 0 {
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

func normalizeFormula(s string) string {
	n := prettifyMath(strings.TrimSpace(s))
	n = strings.ReplaceAll(n, "Nat", "ℕ")
	n = strings.ReplaceAll(n, "Int", "ℤ")
	return stripOuterParens(n)
}

func isUsableIdent(name string) bool {
	if name == "" || strings.Contains(name, "✝") || strings.ContainsAny(name, " ()[]{}:") {
		return false
	}
	return true
}

func freshIdent(base string, used map[string]bool) string {
	clean := strings.TrimSpace(base)
	if clean == "" {
		clean = "h"
	}
	if !used[clean] {
		return clean
	}
	subs := []string{"₁", "₂", "₃", "₄", "₅", "₆"}
	for _, sub := range subs {
		cand := clean + sub
		if !used[cand] {
			return cand
		}
	}
	for i := 2; i < 100; i++ {
		cand := fmt.Sprintf("%s_%d", clean, i)
		if !used[cand] {
			return cand
		}
	}
	return clean + "_next"
}

func suggestBinderName(forallGoal string, used map[string]bool, fallback string) string {
	if comma := strings.Index(forallGoal, ","); comma > 0 {
		head := strings.TrimSpace(strings.TrimPrefix(forallGoal[:comma], "∀"))
		head = strings.Trim(head, "(){}")
		if colon := strings.Index(head, ":"); colon > 0 {
			head = strings.TrimSpace(head[:colon])
		}
		fields := strings.Fields(head)
		if len(fields) > 0 && isUsableIdent(fields[0]) {
			return freshIdent(fields[0], used)
		}
	}
	return freshIdent(fallback, used)
}

func suggestHypNameFromProp(prop string, used map[string]bool) string {
	p := stripOuterParens(strings.TrimSpace(prop))
	fields := strings.FieldsFunc(p, func(r rune) bool {
		return !(r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9')
	})
	if len(fields) > 0 && len(fields[0]) <= 4 {
		cand := "h" + strings.ToLower(fields[0])
		return freshIdent(cand, used)
	}
	return freshIdent("h", used)
}

func inspectArrowSignature(typ string) (arity int, conclusion string) {
	work := normalizeFormula(typ)
	for strings.HasPrefix(work, "∀ ") || strings.HasPrefix(work, "∀(") {
		comma := strings.Index(work, ",")
		if comma < 0 {
			break
		}
		work = normalizeFormula(work[comma+1:])
	}
	parts := splitTopLevelArrows(work)
	if len(parts) <= 1 {
		return 0, work
	}
	return len(parts) - 1, parts[len(parts)-1]
}

func inspectTheoremForApply(thm DerivationTree) (arity int, conclusion string) {
	if len(thm.Nodes) > 0 {
		root := thm.Nodes[0]
		for _, n := range thm.Nodes {
			if n.ID == thm.RootID {
				root = n
				break
			}
		}
		explicitHyps := 0
		for _, h := range root.Hypotheses {
			if !h.IsNew {
				explicitHyps++
			}
		}
		subArity, concl := inspectArrowSignature(thm.Statement)
		return explicitHyps + subArity, concl
	}
	return inspectArrowSignature(thm.Statement)
}

func conclusionCompatible(concl, goal string) bool {
	c := normalizeFormula(concl)
	g := normalizeFormula(goal)
	if c == "" || g == "" {
		return false
	}
	if c == g {
		return true
	}
	// Head predicate match (e.g. `Q x` matches `Q a₀`, `IsOpen X ...` matches `IsOpen X ...`)
	cHead := strings.Fields(c)
	gHead := strings.Fields(g)
	if len(cHead) > 0 && len(gHead) > 0 {
		if cHead[0] == gHead[0] && len(cHead[0]) > 1 {
			return true
		}
		// Single polymorphic variable conclusion (like `R` in `imp_trans_step : ... → R`)
		if len(cHead) == 1 && len(cHead[0]) <= 2 && cHead[0][0] >= 'A' && cHead[0][0] <= 'Z' {
			return true
		}
	}
	return false
}

func buildApplyScaffold(ident string, arity int) string {
	if arity <= 0 {
		return "exact " + ident
	}
	if arity == 1 {
		return "apply " + ident + "\nsorry"
	}
	if arity > 6 {
		arity = 6
	}
	var b strings.Builder
	b.WriteString("apply ")
	b.WriteString(ident)
	for i := 0; i < arity; i++ {
		b.WriteString("\n· sorry")
	}
	return b.String()
}

func isArithmeticContext(goal string, hyps []Hypothesis) bool {
	if strings.ContainsAny(goal, "ℕℤ+-*≤≥<>") || strings.Contains(goal, "Nat") || strings.Contains(goal, "Int") {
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
