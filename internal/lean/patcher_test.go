package lean

import (
	"context"
	"errors"
	"strings"
	"testing"
)

func mustElaborateLean(t *testing.T, filename, source string, wsFiles map[string]string) *ProofForest {
	t.Helper()
	f, err := ElaborateLeanSource(context.Background(), DispatchContext{}, DefaultWorkerDispatcher(), filename, source, wsFiles)
	if err != nil {
		t.Fatalf("ElaborateLeanSource(%s): %v", filename, err)
	}
	return f
}

func mutateLean(req MutateRequest, wsFiles map[string]string) (*MutateResponse, error) {
	return MutateLeanProof(
		context.Background(),
		DispatchContext{WorkspaceID: req.WorkspaceID},
		DefaultWorkerDispatcher(),
		req,
		wsFiles,
	)
}

func mustMutateLean(t *testing.T, req MutateRequest) *MutateResponse {
	t.Helper()
	res, err := mutateLean(req, nil)
	if err != nil {
		t.Fatalf("MutateLeanProof(%s): %v", req.Operation, err)
	}
	return res
}

func TestElaborateImportsHiddenSorryAndEmbeddedLayout(t *testing.T) {
	// 1. Round-trip embedded layout comment preserves pure .lean code
	origLean := "theorem demo (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  apply hpq\n  exact hp\n"
	layout := &SidecarLayout{
		Version:     1,
		Orientation: "gentzen",
		TreeOffsets: map[string]Vec2{"demo": {X: 320, Y: -140}},
		Notes: []BoardNote{{
			ID:           "note_demo_1",
			Body:         "Apply hpq first",
			Color:        "mint",
			AnchorNodeID: "tree_demo_r_0",
			OffsetX:      164,
			OffsetY:      -28,
			X:            484,
			Y:            -168,
		}},
	}
	drv := DriverForFilename("Demo.lean")
	embedded := drv.EmbedLayoutComment(origLean, layout)
	if !strings.Contains(embedded, "/-! @proof-forest") {
		t.Fatalf("expected embedded @proof-forest doc comment")
	}
	if stripped := drv.StripEmbeddedLayout(embedded); stripped != origLean {
		t.Fatalf("round-trip strip mismatch:\ngot:  %q\nwant: %q", stripped, origLean)
	}
	extracted := drv.ExtractEmbeddedLayout(embedded)
	if extracted == nil || extracted.TreeOffsets["demo"].X != 320 {
		t.Fatalf("failed to extract embedded layout: %+v", extracted)
	}
	if len(extracted.Notes) != 1 ||
		extracted.Notes[0].AnchorNodeID != "tree_demo_r_0" ||
		extracted.Notes[0].OffsetX != 164 ||
		extracted.Notes[0].OffsetY != -28 {
		t.Fatalf("failed to preserve anchored BoardNote across embedded comment round-trip: %+v", extracted.Notes)
	}

	// 2. `import Std` elaborates cleanly and unknown imports report a single line-1 header error
	stdForest := mustElaborateLean(t, "StdCheck.lean", "import Std\n\ntheorem std_ok (n : Nat) : n = n := by\n  rfl\n", nil)
	if len(stdForest.Trees) != 1 || stdForest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected `import Std` theorem to elaborate verified, got trees=%+v diags=%+v", stdForest.Trees, stdForest.Diagnostics)
	}
	badImp := mustElaborateLean(t, "BadImport.lean", "import NoSuchModuleXYZ\n\ntheorem t : True := by\n  trivial\n", nil)
	if len(badImp.Diagnostics) != 1 || badImp.Diagnostics[0].Line != 1 || badImp.Diagnostics[0].Severity != "error" {
		t.Fatalf("expected single line-1 header error for unknown import, got %+v", badImp.Diagnostics)
	}

	// 3. Nested `sorry` inside term (`exact ⟨by sorry, hq⟩`) is marked `incomplete`, never `verified`
	hiddenSorry := mustElaborateLean(t, "HiddenSorry.lean", "theorem sneaky (P Q : Prop) (hq : Q) : P ∧ Q := by\n  exact ⟨by sorry, hq⟩\n", nil)
	if len(hiddenSorry.Trees) != 1 || hiddenSorry.Trees[0].Verdict != "incomplete" {
		t.Fatalf("expected `exact ⟨by sorry, hq⟩` verdict to be 'incomplete', got %+v", hiddenSorry.Trees)
	}
}

func TestSpanBasedPatcherLifecycleAndConnectHoisting(t *testing.T) {
	// 1. `constructor` leaving 2 unsolved goals without `sorry` -> applying rule to 2nd goal targets 2nd goal
	unsolvedSrc := "theorem pair_unsolved (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by\n  constructor\n"
	f0 := mustElaborateLean(t, "Pair.lean", unsolvedSrc, nil)
	_, secondGoal := f0.FindNode("tree_pair_unsolved_r_1")
	if secondGoal == nil || !secondGoal.CanEdit || secondGoal.Hole == nil || secondGoal.Hole.GoalIndex != 1 {
		t.Fatalf("expected 2nd unsolved goal with GoalIndex=1, got %+v", secondGoal)
	}
	afterSecond := mustMutateLean(t, MutateRequest{
		Filename:   "Pair.lean",
		Source:     f0.Source,
		SourceHash: f0.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_pair_unsolved_r_1",
		ActionID:   "exact_hq",
		Tactic:     "exact hq",
	})
	for _, d := range afterSecond.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error applying exact hq to 2nd unsolved goal: %+v\nsource:\n%s", d, afterSecond.Forest.Source)
		}
	}
	if afterSecond.Forest.Stats.OpenGoals != 1 || afterSecond.Forest.Trees[0].Verdict != "incomplete" {
		t.Fatalf("expected 1 remaining open goal (`· sorry`) and incomplete verdict, got stats=%+v verdict=%s\nsource:\n%s",
			afterSecond.Forest.Stats, afterSecond.Forest.Trees[0].Verdict, afterSecond.Forest.Source)
	}

	// 2. `by intro h; exact h` -> resetting `exact h` keeps `intro h` intact
	inlineSeq := "theorem id_inline (P : Prop) : P → P := by intro h; exact h\n"
	fInline := mustElaborateLean(t, "Inline.lean", inlineSeq, nil)
	afterResetLeaf := mustMutateLean(t, MutateRequest{
		Filename:   "Inline.lean",
		Source:     fInline.Source,
		SourceHash: fInline.SourceHash,
		Operation:  "prune_node",
		NodeID:     "tree_id_inline_r_0",
	})
	if !strings.Contains(afterResetLeaf.Forest.Source, "intro h; sorry") {
		t.Fatalf("expected `intro h; sorry` after pruning only leaf step, got:\n%s", afterResetLeaf.Forest.Source)
	}

	// 3. Stale `SourceHash` returns `ErrStaleSourceHash`
	_, staleErr := mutateLean(MutateRequest{
		Filename:   "Inline.lean",
		Source:     afterResetLeaf.Forest.Source + "-- edited\n",
		SourceHash: fInline.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_id_inline_r_0",
		Tactic:     "exact h",
	}, nil)
	if !errors.Is(staleErr, ErrStaleSourceHash) {
		t.Fatalf("expected ErrStaleSourceHash on mismatched hash, got %v", staleErr)
	}

	// 4. Interactive lifecycle (`apply`, `exact`, `prune_node`, `extract_lemma`, `add_theorem`, `have_cut`, quantified `have_cut`)
	lifecycleSrc := `theorem contrapositive {P Q : Prop} (hpq : P → Q) (hnq : ¬Q) : ¬P := by
  intro hp
  exact hnq (hpq hp)

theorem contrapositive_or (P Q R : Prop) (hpq : P ∨ Q) (hpr : P → R) (hqr : Q → R) (hnr : ¬R) : False := by
  cases hpq with
  | inl hp =>
    exact hnr (hpr hp)
  | inr hq =>
    sorry
`
	logic := mustElaborateLean(t, "Lifecycle.lean", lifecycleSrc, nil)
	openNodeID := "tree_contrapositive_or_r_1"
	siblingNodeID := "tree_contrapositive_or_r_0"

	step1 := mustMutateLean(t, MutateRequest{
		Filename:   logic.Filename,
		Source:     logic.Source,
		SourceHash: logic.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     openNodeID,
		ActionID:   "lemma_contrapositive",
		Tactic:     "apply contrapositive hqr hnr",
	})
	if step1.SelectedNodeID != "tree_contrapositive_or_r_1_0" {
		t.Fatalf("expected focus to advance to tree_contrapositive_or_r_1_0, got %q", step1.SelectedNodeID)
	}
	if _, sib := step1.Forest.FindNode(siblingNodeID); sib == nil {
		t.Fatalf("expected sibling node %s to remain stable", siblingNodeID)
	}

	step2 := mustMutateLean(t, MutateRequest{
		Filename:   step1.Forest.Filename,
		Source:     step1.Forest.Source,
		SourceHash: step1.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     step1.SelectedNodeID,
		ActionID:   "exact_hq",
		Tactic:     "exact hq",
	})
	if step2.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals, got %d\nsource:\n%s", step2.Forest.Stats.OpenGoals, step2.Forest.Source)
	}

	step3 := mustMutateLean(t, MutateRequest{
		Filename:   step2.Forest.Filename,
		Source:     step2.Forest.Source,
		SourceHash: step2.Forest.SourceHash,
		Operation:  "prune_node",
		NodeID:     openNodeID,
	})
	if step3.Forest.Stats.OpenGoals != 1 {
		t.Fatalf("expected 1 open goal after prune, got %d\nsource:\n%s", step3.Forest.Stats.OpenGoals, step3.Forest.Source)
	}

	step4 := mustMutateLean(t, MutateRequest{
		Filename:   step3.Forest.Filename,
		Source:     step3.Forest.Source,
		SourceHash: step3.Forest.SourceHash,
		Operation:  "extract_lemma",
		NodeID:     openNodeID,
		DeclName:   "glivenko_neg_lem",
	})
	if step4.CreatedTreeID != "tree_glivenko_neg_lem" {
		t.Fatalf("expected extracted tree_glivenko_neg_lem, got %q", step4.CreatedTreeID)
	}

	step5 := mustMutateLean(t, MutateRequest{
		Filename:   step4.Forest.Filename,
		Source:     step4.Forest.Source,
		SourceHash: step4.Forest.SourceHash,
		Operation:  "add_theorem",
		DeclKind:   "theorem",
		DeclName:   "fresh_board_thm",
		Binders:    "(P Q : Prop) (hp : P) (hpq : P → Q)",
		Goal:       "Q",
	})
	if step5.SelectedNodeID != "tree_fresh_board_thm_r" {
		t.Fatalf("expected selected root tree_fresh_board_thm_r, got %q", step5.SelectedNodeID)
	}

	step6 := mustMutateLean(t, MutateRequest{
		Filename:   step5.Forest.Filename,
		Source:     step5.Forest.Source,
		SourceHash: step5.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_fresh_board_thm_r",
		ActionID:   "have_cut",
		Tactic:     "have",
		UserInput:  "hq : Q",
	})
	for _, d := range step6.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after have_cut: %+v\nsource:\n%s", d, step6.Forest.Source)
		}
	}

	step7 := mustMutateLean(t, MutateRequest{
		Filename:   step6.Forest.Filename,
		Source:     step6.Forest.Source,
		SourceHash: step6.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_fresh_board_thm_r_1",
		ActionID:   "have_cut",
		Tactic:     "have",
		UserInput:  "∀ n : Nat, n = n",
	})
	for _, d := range step7.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after quantified have_cut: %+v\nsource:\n%s", d, step7.Forest.Source)
		}
	}

	// 5. Bottom-up `connect_lemma` hoisting & circular dependency rejection
	baseSrc := "theorem main_consumer (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  sorry\n"
	afterAdd := mustMutateLean(t, MutateRequest{
		Filename:  "BottomUp.lean",
		Source:    baseSrc,
		Operation: "add_theorem",
		DeclKind:  "theorem",
		DeclName:  "later_helper",
		Binders:   "{P Q : Prop} (hpq : P → Q) (hp : P)",
		Goal:      "Q",
	})
	_, consumerRoot := afterAdd.Forest.FindNode("tree_main_consumer_r")
	if consumerRoot == nil {
		t.Fatalf("missing tree_main_consumer_r")
	}
	offeredHelper := false
	for _, act := range consumerRoot.Actions {
		if act.ID == "lemma_later_helper" {
			offeredHelper = true
		}
	}
	if !offeredHelper {
		t.Fatalf("expected later_helper offered on main_consumer, got %+v", consumerRoot.Actions)
	}

	afterConn := mustMutateLean(t, MutateRequest{
		Filename:   "BottomUp.lean",
		Source:     afterAdd.Forest.Source,
		SourceHash: afterAdd.Forest.SourceHash,
		Operation:  "connect_lemma",
		DeclName:   "later_helper",
		NodeID:     "tree_main_consumer_r",
	})
	if strings.Index(afterConn.Forest.Source, "theorem later_helper") > strings.Index(afterConn.Forest.Source, "theorem main_consumer") {
		t.Fatalf("expected later_helper hoisted above main_consumer, got:\n%s", afterConn.Forest.Source)
	}

	_, cycErr := mutateLean(MutateRequest{
		Filename:   "BottomUp.lean",
		Source:     afterConn.Forest.Source,
		SourceHash: afterConn.Forest.SourceHash,
		Operation:  "connect_lemma",
		DeclName:   "main_consumer",
		NodeID:     "tree_later_helper_r",
	}, nil)
	if cycErr == nil || !strings.Contains(cycErr.Error(), "circular dependency") {
		t.Fatalf("expected circular dependency rejection, got %v", cycErr)
	}
}

func TestRangeDiagnosticsPartialObligationsAndHygiene(t *testing.T) {
	// 1. Byte-range diagnostic overlap onto errored node
	errForest := mustElaborateLean(t, "Err.lean", "theorem err_demo (P : Prop) : P := by\n  exact nonexistent_hyp\n", nil)
	if len(errForest.Trees) != 1 || errForest.Trees[0].Verdict != "error" {
		t.Fatalf("expected tree verdict 'error', got %+v", errForest.Trees)
	}
	errNode := errForest.Trees[0].Nodes[0]
	if !errNode.HasError || errNode.Status != "error" || !errNode.CanEdit || !errNode.CanPrune {
		t.Fatalf("expected errored node with HasError, Status='error', CanEdit, CanPrune; got %+v", errNode)
	}

	// 2. Valid partial derivation with `Tactic.unsolvedGoals` + `sorry` stays `incomplete` (never `error`)
	partialForest := mustElaborateLean(t, "Partial.lean", "theorem partial_demo (P Q : Prop) : P ∧ Q := by\n  constructor\n  · sorry\n", nil)
	if len(partialForest.Trees) != 1 || partialForest.Trees[0].Verdict != "incomplete" {
		t.Fatalf("expected valid partial derivation verdict 'incomplete', got %+v", partialForest.Trees)
	}
	for _, d := range partialForest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("expected open proof obligations to emit warning diagnostics rather than error, got %+v", d)
		}
	}
	for _, n := range partialForest.Trees[0].Nodes {
		if n.HasError || n.Status == "error" {
			t.Fatalf("expected zero errored nodes in valid partial derivation, got %+v", n)
		}
	}

	// 3. Explicit `done` assertion failure is classified as a rejected tactic step (`error`)
	doneForest := mustElaborateLean(t, "DoneFail.lean", "theorem done_demo (P : Prop) : P := by\n  done\n", nil)
	if len(doneForest.Trees) != 1 || doneForest.Trees[0].Verdict != "error" {
		t.Fatalf("expected failed explicit `done` assertion to yield verdict 'error', got %+v", doneForest.Trees)
	}

	// 4. Rejected tactic in one branch marks only the attempted tactic as `error`, leaving sibling `sorry` as `open`
	mixedBranchSrc := "theorem mixed_branch (P Q R : Prop) (h : P ∨ Q) : R := by\n  cases h with\n  | inl hp =>\n    exact hp\n  | inr hq =>\n    sorry\n"
	mixedForest := mustElaborateLean(t, "Mixed.lean", mixedBranchSrc, nil)
	if len(mixedForest.Trees) != 1 || mixedForest.Trees[0].Verdict != "error" {
		t.Fatalf("expected mixed branch with type mismatch to have tree verdict 'error', got %+v", mixedForest.Trees)
	}
	_, leftErr := mixedForest.FindNode("tree_mixed_branch_r_0")
	_, rightSorry := mixedForest.FindNode("tree_mixed_branch_r_1")
	if leftErr == nil || !leftErr.HasError || leftErr.Status != "error" {
		t.Fatalf("expected rejected `exact hp` branch to have Status='error', got %+v", leftErr)
	}
	if rightSorry == nil || rightSorry.HasError || rightSorry.Status != "open" {
		t.Fatalf("expected unattempted sibling `sorry` branch to stay Status='open' without HasError, got %+v", rightSorry)
	}

	// 5. Trailing incomplete tactic before next theorem or EOF is classified as `error` without tainting the next theorem
	trailingSrc := "theorem broken_tail : True := by\n  trivial\n  exact\n\ntheorem clean_after : True := by\n  trivial\n"
	trailingForest := mustElaborateLean(t, "Trailing.lean", trailingSrc, nil)
	if len(trailingForest.Trees) != 2 {
		t.Fatalf("expected 2 trees in Trailing.lean, got %+v", trailingForest.Trees)
	}
	if trailingForest.Trees[0].Verdict != "error" {
		t.Fatalf("expected broken_tail verdict 'error', got %q", trailingForest.Trees[0].Verdict)
	}
	if trailingForest.Trees[1].Verdict != "verified" {
		t.Fatalf("expected clean_after verdict 'verified', got %q", trailingForest.Trees[1].Verdict)
	}

	// 6. Hygienic (`_@._hyg`) and shadowed binders are marked inaccessible (`✝`) and never leak raw macro scopes
	shadowSrc := "theorem shadow_hyg (P Q : Prop) (h : P) : Q → (∃ _ : P, Q) → Q := by\n  intro h hex\n  cases hex with\n  | intro _ hq =>\n    sorry\n"
	shadowForest := mustElaborateLean(t, "Shadow.lean", shadowSrc, nil)
	_, shadowOpen := shadowForest.FindNode("tree_shadow_hyg_r_0_0")
	if shadowOpen == nil {
		t.Fatalf("missing shadow_hyg open leaf")
	}
	for _, hyp := range shadowOpen.Hypotheses {
		if strings.Contains(hyp.Name, "_hyg") || strings.Contains(hyp.Name, "_@") {
			t.Fatalf("leaked hygienic macro scope in hypothesis name: %+v", hyp)
		}
		if hyp.Type == "P" && !strings.Contains(hyp.Name, "✝") {
			t.Fatalf("expected shadowed/anonymous P hypothesis to carry ✝, got %+v", hyp)
		}
	}

	// 7. Malformed declaration syntax in an imported workspace file never panics `ResolveWorkspaceImports`
	_ = ResolveWorkspaceImports("Main.lean", "import Broken\ntheorem m : True := by trivial\n", map[string]string{
		"Broken.lean": "theorem unclosed (\n",
		"Main.lean":   "import Broken\ntheorem m : True := by trivial\n",
	})
}

func TestScopeAwareHoistingUnicodeTreeIDsAndQualifiedNames(t *testing.T) {
	// 1. Transitive `def` + `inductive` hoisting when connecting a downstream lemma in the same scope
	defDepSrc := `theorem main_goal : 2 = 2 := by
  sorry

inductive Tag where
  | zero

def magicVal (t : Tag) : Nat :=
  match t with
  | Tag.zero => 2

theorem step₁ : magicVal Tag.zero = 2 := by
  rfl
`
	fDef := mustElaborateLean(t, "DefHoist.lean", defDepSrc, nil)
	if len(fDef.Trees) != 2 || fDef.Trees[1].ID != "tree_step₁" {
		t.Fatalf("expected Unicode tree ID 'tree_step₁', got trees=%+v", fDef.Trees)
	}
	hoistedRes, err := mutateLean(MutateRequest{
		Filename:   "DefHoist.lean",
		Source:     fDef.Source,
		SourceHash: fDef.SourceHash,
		Operation:  "connect_lemma",
		DeclName:   "step₁",
		NodeID:     "tree_main_goal_r",
	}, nil)
	if err != nil {
		t.Fatalf("expected transitive def+inductive hoisting to succeed, got error: %v", err)
	}
	for _, d := range hoistedRes.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected error after hoisting def+inductive+lemma: %+v\nsource:\n%s", d, hoistedRes.Forest.Source)
		}
	}
	if hoistedRes.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals after connecting step₁, got %d\nsource:\n%s", hoistedRes.Forest.Stats.OpenGoals, hoistedRes.Forest.Source)
	}
	if len(hoistedRes.Forest.LemmaLinks) != 1 || hoistedRes.Forest.LemmaLinks[0].FromTreeID != "tree_step₁" {
		t.Fatalf("expected LemmaLink from tree_step₁ -> tree_main_goal, got %+v", hoistedRes.Forest.LemmaLinks)
	}

	// 2. Cross-namespace hoisting is rejected cleanly rather than ripping lines out of `namespace Inner`
	crossNsSrc := `theorem outer_goal : True := by
  sorry

namespace Inner
theorem inner_lem : True := by
  trivial
end Inner
`
	fNs := mustElaborateLean(t, "CrossNs.lean", crossNsSrc, nil)
	_, nsErr := mutateLean(MutateRequest{
		Filename:   "CrossNs.lean",
		Source:     fNs.Source,
		SourceHash: fNs.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_outer_goal_r",
		Tactic:     "exact Inner.inner_lem",
	}, nil)
	if nsErr == nil || !strings.Contains(nsErr.Error(), "namespace/section boundary") {
		t.Fatalf("expected cross-namespace hoist rejection, got err=%v", nsErr)
	}

	// 3. Same short lemma name in a later namespace (`B.lem`) never shadows `A.lem` already above `A.goal`
	shadowNsSrc := `namespace A
theorem lem : True := by
  trivial

theorem goal : True := by
  sorry
end A

namespace B
theorem lem : True := by
  trivial
end B
`
	fShadowNs := mustElaborateLean(t, "ShadowNs.lean", shadowNsSrc, nil)
	shadowRes, sErr := mutateLean(MutateRequest{
		Filename:   "ShadowNs.lean",
		Source:     fShadowNs.Source,
		SourceHash: fShadowNs.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_goal_r",
		Tactic:     "exact lem",
	}, nil)
	if sErr != nil {
		t.Fatalf("expected `exact lem` inside namespace A to resolve A.lem without cross-namespace collision, got: %v", sErr)
	}
	if shadowRes.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals in ShadowNs.lean, got %d\nsource:\n%s", shadowRes.Forest.Stats.OpenGoals, shadowRes.Forest.Source)
	}

	// 4. Kernel command-graph hoisting preserves `/-- ... -/` docstrings, `structure` constructor/field deps,
	//    and intermediate user `notation` commands without leaving orphaned docstrings behind
	docStructNotSrc := `theorem top_target : 7 = 7 := by
  sorry

/-- Boxed natural number wrapper. -/
structure WrapNat where
  val : Nat

notation "⟦" n "⟧" => WrapNat.val (WrapNat.mk n)

/-- Identity via wrapped notation. -/
theorem wrap_seven : ⟦7⟧ = 7 := by
  rfl
`
	fDocStruct := mustElaborateLean(t, "DocStructNot.lean", docStructNotSrc, nil)
	docStructRes, dsErr := mutateLean(MutateRequest{
		Filename:   "DocStructNot.lean",
		Source:     fDocStruct.Source,
		SourceHash: fDocStruct.SourceHash,
		Operation:  "connect_lemma",
		DeclName:   "wrap_seven",
		NodeID:     "tree_top_target_r",
	}, nil)
	if dsErr != nil {
		t.Fatalf("expected docstring+structure+notation hoisting to succeed, got: %v", dsErr)
	}
	for _, d := range docStructRes.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected compiler error after hoisting docstring+structure+notation: %+v\nsource:\n%s", d, docStructRes.Forest.Source)
		}
	}
	if docStructRes.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals in DocStructNot.lean, got %d\nsource:\n%s", docStructRes.Forest.Stats.OpenGoals, docStructRes.Forest.Source)
	}
	if strings.Index(docStructRes.Forest.Source, "/-- Boxed natural number wrapper. -/") > strings.Index(docStructRes.Forest.Source, "structure WrapNat") ||
		strings.Index(docStructRes.Forest.Source, "/-- Identity via wrapped notation. -/") > strings.Index(docStructRes.Forest.Source, "theorem wrap_seven") ||
		strings.Index(docStructRes.Forest.Source, "theorem wrap_seven") > strings.Index(docStructRes.Forest.Source, "theorem top_target") {
		t.Fatalf("expected docstrings, WrapNat, notation, and wrap_seven hoisted intact above top_target, got:\n%s", docStructRes.Forest.Source)
	}

	// 5. Intervening `variable` command between consumer and helper acts as a scope barrier
	varBarrierSrc := `section S
theorem before_var : True := by
  sorry

variable (Q : Prop)

theorem after_var : Q → True := by
  intro _
  trivial
end S
`
	fVarBarrier := mustElaborateLean(t, "VarBarrier.lean", varBarrierSrc, nil)
	_, vbErr := mutateLean(MutateRequest{
		Filename:   "VarBarrier.lean",
		Source:     fVarBarrier.Source,
		SourceHash: fVarBarrier.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_before_var_r",
		Tactic:     "exact after_var True.intro",
	}, nil)
	if vbErr == nil || !strings.Contains(vbErr.Error(), "boundary") {
		t.Fatalf("expected intervening variable scope barrier rejection, got err=%v", vbErr)
	}

	// 6. Kernel extractor populates `QualifiedName` (`bar` vs `Ns.bar`) for disambiguating namespaced trees
	qualSrc := "theorem bar : True := by\n  trivial\n\nnamespace Ns\ntheorem bar : True := by\n  sorry\nend Ns\n"
	fQual := mustElaborateLean(t, "QualNames.lean", qualSrc, nil)
	if len(fQual.Trees) != 2 {
		t.Fatalf("expected 2 trees in QualNames.lean, got %d", len(fQual.Trees))
	}
	if fQual.Trees[0].Name != "bar" || fQual.Trees[0].QualifiedName != "bar" {
		t.Fatalf("expected top-level tree Name=bar QualifiedName=bar, got %+v", fQual.Trees[0])
	}
	if fQual.Trees[1].Name != "bar" || fQual.Trees[1].QualifiedName != "Ns.bar" {
		t.Fatalf("expected namespaced tree Name=bar QualifiedName=Ns.bar, got %+v", fQual.Trees[1])
	}
}
