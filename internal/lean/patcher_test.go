// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package lean

import (
	"context"
	"errors"
	"os"
	"strings"
	"testing"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

func requireLocalLean(t *testing.T) RuntimeStatus {
	t.Helper()
	rt := DetectLocalLeanToolchain()
	if !rt.LeanDetected || rt.LeanPath == "" {
		t.Skip("local Lean 4 toolchain not available; skipping kernel integration test")
	}
	return rt
}

func mustElaborateLean(t *testing.T, filename, source string, wsFiles map[string]string) *ProofForest {
	t.Helper()
	requireLocalLean(t)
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
	requireLocalLean(t)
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
	embedded := prover.EmbedLayoutComment("Demo.lean", origLean, layout)
	if !strings.Contains(embedded, "/-! @proof-forest") {
		t.Fatalf("expected embedded @proof-forest doc comment")
	}
	if stripped := prover.StripEmbeddedLayout("Demo.lean", embedded); stripped != origLean {
		t.Fatalf("round-trip strip mismatch:\ngot:  %q\nwant: %q", stripped, origLean)
	}
	extracted := prover.ExtractEmbeddedLayout("Demo.lean", embedded)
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

func findRuleAction(actions []RuleAction, id string) *RuleAction {
	for i := range actions {
		if actions[i].ID == id {
			return &actions[i]
		}
	}
	return nil
}

func TestSynthesizeLeanActionsPrecedenceAndCompleteness(t *testing.T) {
	dummyTree := &DerivationTree{ID: "tree_cur", Name: "cur"}

	// 1. Negation (`¬R`) & inequality (`a ≠ b`) on `False` goal + prior `¬`-concluding theorems
	priorNegThms := []DerivationTree{
		{ID: "tree_dni", Name: "dni", Statement: "¬¬P", ConclusionHead: "Not"},
		{
			ID:             "tree_cp",
			Name:           "contrapositive",
			Statement:      "¬P",
			ConclusionHead: "Not",
			RootID:         "tree_cp_r",
			Nodes: []*DerivationNode{{
				ID: "tree_cp_r",
				Hypotheses: []Hypothesis{
					{Name: "hpq", Type: "P → Q"},
					{Name: "hnq", Type: "¬Q"},
				},
			}},
		},
	}
	falseNode := &DerivationNode{
		ID:       "n_false",
		Goal:     "False",
		GoalHead: "False",
		Hypotheses: []Hypothesis{
			{Name: "hqr", Type: "Q → R", TypeHead: "→", ConclusionHead: "fvar:R"},
			{Name: "hnr", Type: "¬R", TypeHead: "Not", ConclusionHead: "Not"},
			{Name: "hne", Type: "a ≠ b", TypeHead: "Ne", ConclusionHead: "Ne"},
			{Name: "heq", Type: "x = a", TypeHead: "Eq", ConclusionHead: "Eq"},
			{Name: "P", Type: "α → Prop", TypeHead: "→", ConclusionHead: "Sort"},
			{Name: "hq", Type: "Q", TypeHead: "fvar:Q", ConclusionHead: "fvar:Q"},
		},
	}
	actsFalse := synthesizeLeanActions(dummyTree, falseNode, priorNegThms)
	if a := findRuleAction(actsFalse, "apply_hnr"); a == nil || !a.Recommended || a.Tactic != "apply hnr" {
		t.Fatalf("expected recommended App(hnr) on False goal, got %+v (all=%+v)", a, actsFalse)
	}
	if a := findRuleAction(actsFalse, "apply_hne"); a == nil || !a.Recommended || a.Tactic != "apply hne" {
		t.Fatalf("expected recommended App(hne) on False goal, got %+v", a)
	}
	if a := findRuleAction(actsFalse, "apply_hqr"); a != nil {
		t.Fatalf("expected `hqr : Q → R` NOT to be offered on False goal, got %+v", a)
	}
	if a := findRuleAction(actsFalse, "apply_P"); a != nil {
		t.Fatalf("expected predicate variable `P : α → Prop` NOT to be offered via App, got %+v", a)
	}
	if a := findRuleAction(actsFalse, "rw_rev_heq"); a != nil {
		t.Fatalf("expected `heq : x = a` NOT to match letter 'a' inside 'False' for rw, got %+v", a)
	}
	if a := findRuleAction(actsFalse, "assumption"); a != nil {
		t.Fatalf("expected `assumption` NOT to be offered when no metavars or inaccessible hyps exist, got %+v", a)
	}
	if a := findRuleAction(actsFalse, "lemma_contrapositive"); a == nil || a.Recommended || a.Tactic != "apply contrapositive" {
		t.Fatalf("expected non-recommended Lem(contrapositive) via `apply contrapositive` on False goal, got %+v", a)
	}
	if a := findRuleAction(actsFalse, "lemma_dni"); a == nil || a.Recommended || a.Tactic != "apply dni" {
		t.Fatalf("expected non-recommended Lem(dni) via `apply dni` on False goal, got %+v", a)
	}

	// 2. Inequality goal `a ≠ b` offers `¬I (intro heq)` and NOT `rfl`
	neGoalNode := &DerivationNode{ID: "n_ne", Goal: "a ≠ b", GoalHead: "Ne"}
	actsNe := synthesizeLeanActions(dummyTree, neGoalNode, nil)
	if a := findRuleAction(actsNe, "intro_neg"); a == nil || !a.Recommended || a.Tactic != "intro heq" {
		t.Fatalf("expected recommended ¬I (intro heq) on `a ≠ b` goal, got %+v", a)
	}
	if a := findRuleAction(actsNe, "rfl"); a != nil {
		t.Fatalf("expected `rfl` NOT to be offered on `a ≠ b` goal, got %+v", a)
	}

	// 3. Universal quantifier `∀` without `→` offers `App(hall)` and `apply` (never `exact`) for `Lem`
	allPrior := []DerivationTree{{
		ID:             "tree_all_refl",
		Name:           "all_refl",
		Statement:      "∀ n : Nat, n = n",
		ConclusionHead: "Eq",
	}}
	allNode := &DerivationNode{
		ID:       "n_all_app",
		Goal:     "0 = 0",
		GoalHead: "Eq",
		Hypotheses: []Hypothesis{
			{Name: "hall", Type: "∀ x : Nat, x = x", TypeHead: "∀", ConclusionHead: "Eq"},
		},
	}
	actsAll := synthesizeLeanActions(dummyTree, allNode, allPrior)
	if a := findRuleAction(actsAll, "apply_hall"); a == nil || a.Tactic != "apply hall" {
		t.Fatalf("expected App(hall) for universal hypothesis `∀ x : Nat, x = x`, got %+v (all=%+v)", a, actsAll)
	}
	if a := findRuleAction(actsAll, "lemma_all_refl"); a == nil || a.Tactic != "apply all_refl" {
		t.Fatalf("expected Lem(all_refl) to emit `apply all_refl` (not exact), got %+v", a)
	}

	// 4. Bi-implication `↔` (`Iff`) backward `.mp`/`.mpr` and `rw`
	iffMpNode := &DerivationNode{
		ID:         "n_iff_mp",
		Goal:       "Q",
		Hypotheses: []Hypothesis{{Name: "hiff", Type: "P ↔ Q", TypeHead: "Iff"}},
	}
	if a := findRuleAction(synthesizeLeanActions(dummyTree, iffMpNode, nil), "apply_mp_hiff"); a == nil || !a.Recommended || a.Tactic != "apply hiff.mp" {
		t.Fatalf("expected recommended `apply hiff.mp` for goal Q from `P ↔ Q`, got %+v", a)
	}
	iffMprNode := &DerivationNode{
		ID:         "n_iff_mpr",
		Goal:       "P",
		Hypotheses: []Hypothesis{{Name: "hiff", Type: "P ↔ Q", TypeHead: "Iff"}},
	}
	if a := findRuleAction(synthesizeLeanActions(dummyTree, iffMprNode, nil), "apply_mpr_hiff"); a == nil || !a.Recommended || a.Tactic != "apply hiff.mpr" {
		t.Fatalf("expected recommended `apply hiff.mpr` for goal P from `P ↔ Q`, got %+v", a)
	}
	iffRwNode := &DerivationNode{
		ID:         "n_iff_rw",
		Goal:       "P ∧ R",
		GoalHead:   "And",
		Hypotheses: []Hypothesis{{Name: "hiff", Type: "P ↔ Q", TypeHead: "Iff"}},
	}
	if a := findRuleAction(synthesizeLeanActions(dummyTree, iffRwNode, nil), "rw_iff_hiff"); a == nil || !a.Recommended || a.Tactic != "rw [hiff]" {
		t.Fatalf("expected recommended `rw [hiff]` on goal containing P, got %+v", a)
	}

	// 5. Context contradiction (`contradiction`) and `exfalso`
	contraNode := &DerivationNode{
		ID:   "n_contra",
		Goal: "R",
		Hypotheses: []Hypothesis{
			{Name: "hp", Type: "P"},
			{Name: "hnp", Type: "¬P", TypeHead: "Not", ConclusionHead: "Not"},
		},
	}
	if a := findRuleAction(synthesizeLeanActions(dummyTree, contraNode, nil), "contradiction"); a == nil || !a.Recommended {
		t.Fatalf("expected recommended `contradiction` when P and ¬P are in Γ, got %+v", a)
	}
	reflNeNode := &DerivationNode{
		ID:         "n_refl_ne",
		Goal:       "R",
		Hypotheses: []Hypothesis{{Name: "hne", Type: "x ≠ x", TypeHead: "Ne", ConclusionHead: "Ne"}},
	}
	if a := findRuleAction(synthesizeLeanActions(dummyTree, reflNeNode, nil), "contradiction"); a == nil || !a.Recommended {
		t.Fatalf("expected recommended `contradiction` when `x ≠ x` is in Γ, got %+v", a)
	}
	exfalsoNode := &DerivationNode{
		ID:         "n_exfalso",
		Goal:       "Q",
		Hypotheses: []Hypothesis{{Name: "hnr", Type: "¬R", TypeHead: "Not", ConclusionHead: "Not"}},
	}
	if a := findRuleAction(synthesizeLeanActions(dummyTree, exfalsoNode, nil), "exfalso"); a == nil || a.Recommended {
		t.Fatalf("expected non-recommended `exfalso` on non-False goal when ¬R is in Γ, got %+v", a)
	}

	// 6. Operator precedence guards (prevent misfiring rules on compound formulas)
	exConjActs := synthesizeLeanActions(dummyTree, &DerivationNode{ID: "g1", Goal: "∃ x : α, P x ∧ Q x"}, nil)
	if findRuleAction(exConjActs, "exists_meta") == nil || findRuleAction(exConjActs, "constructor_and") != nil {
		t.Fatalf("expected ∃I without ∧I on `∃ x : α, P x ∧ Q x`, got %+v", exConjActs)
	}
	exImpActs := synthesizeLeanActions(dummyTree, &DerivationNode{ID: "g2", Goal: "∃ x : α, P x → Q x"}, nil)
	if findRuleAction(exImpActs, "exists_meta") == nil || findRuleAction(exImpActs, "intro") != nil {
		t.Fatalf("expected ∃I without →I on `∃ x : α, P x → Q x`, got %+v", exImpActs)
	}
	iffImpActs := synthesizeLeanActions(dummyTree, &DerivationNode{ID: "g3", Goal: "¬P ↔ P → False"}, nil)
	if findRuleAction(iffImpActs, "constructor_iff") == nil || findRuleAction(iffImpActs, "intro") != nil || findRuleAction(iffImpActs, "intro_neg") != nil {
		t.Fatalf("expected ↔I without →I/¬I on `¬P ↔ P → False`, got %+v", iffImpActs)
	}
	impConjActs := synthesizeLeanActions(dummyTree, &DerivationNode{ID: "g4", Goal: "P → Q ∧ R"}, nil)
	if findRuleAction(impConjActs, "intro") == nil || findRuleAction(impConjActs, "constructor_and") != nil {
		t.Fatalf("expected →I without ∧I on `P → Q ∧ R`, got %+v", impConjActs)
	}
	disjConjActs := synthesizeLeanActions(dummyTree, &DerivationNode{ID: "g5", Goal: "P ∧ Q ∨ R"}, nil)
	if findRuleAction(disjConjActs, "left") == nil || findRuleAction(disjConjActs, "constructor_and") != nil {
		t.Fatalf("expected ∨I without ∧I on `P ∧ Q ∨ R`, got %+v", disjConjActs)
	}
	negConjActs := synthesizeLeanActions(dummyTree, &DerivationNode{ID: "g6", Goal: "¬P ∧ Q"}, nil)
	if findRuleAction(negConjActs, "constructor_and") == nil || findRuleAction(negConjActs, "intro_neg") != nil {
		t.Fatalf("expected ∧I without ¬I on `¬P ∧ Q`, got %+v", negConjActs)
	}
	hypPrecNode := &DerivationNode{
		ID:   "h_prec",
		Goal: "R",
		Hypotheses: []Hypothesis{
			{Name: "himp", Type: "P → Q ∨ R"},
			{Name: "hex", Type: "∃ x : α, P x ∨ Q x"},
			{Name: "heq_imp", Type: "P → a = b"},
		},
	}
	hypPrecActs := synthesizeLeanActions(dummyTree, hypPrecNode, nil)
	if findRuleAction(hypPrecActs, "cases_or_himp") != nil || findRuleAction(hypPrecActs, "cases_or_hex") != nil {
		t.Fatalf("expected ∨E NOT to misfire on `P → Q ∨ R` or `∃ x, P x ∨ Q x`, got %+v", hypPrecActs)
	}
	if findRuleAction(hypPrecActs, "cases_ex_hex") == nil {
		t.Fatalf("expected ∃E on `∃ x : α, P x ∨ Q x`, got %+v", hypPrecActs)
	}
	if findRuleAction(hypPrecActs, "rw_heq_imp") != nil {
		t.Fatalf("expected =E (`rw`) NOT to misfire on implication `P → a = b`, got %+v", hypPrecActs)
	}

	// 7. Standard inductive elimination (`List`, `Bool`, `Option`)
	indActs := synthesizeLeanActions(dummyTree, &DerivationNode{
		ID:   "n_ind",
		Goal: "True",
		Hypotheses: []Hypothesis{
			{Name: "xs", Type: "List Nat"},
			{Name: "b", Type: "Bool"},
			{Name: "opt", Type: "Option Nat"},
		},
	}, nil)
	if findRuleAction(indActs, "ind_list_xs") == nil || findRuleAction(indActs, "cases_bool_b") == nil || findRuleAction(indActs, "cases_option_opt") == nil {
		t.Fatalf("expected List/Bool/Option elimination actions, got %+v", indActs)
	}
}

func TestKernelRuleActionsIntuitionisticAndNewRules(t *testing.T) {
	// 1. Solve `examples/IntuitionisticLogic.lean` open `sorry` strictly using synthesized Inspector RuleActions
	demoBytes, err := os.ReadFile("../../examples/IntuitionisticLogic.lean")
	if err != nil {
		t.Fatalf("read examples/IntuitionisticLogic.lean: %v", err)
	}
	f0 := mustElaborateLean(t, "IntuitionisticLogic.lean", string(demoBytes), nil)
	var openNode *DerivationNode
	for _, tr := range f0.Trees {
		if tr.Name == "contrapositive_or" {
			for _, n := range tr.Nodes {
				if n.Status == "open" {
					openNode = n
					break
				}
			}
		}
	}
	if openNode == nil {
		t.Fatalf("expected open sorry node in contrapositive_or")
	}
	actHnr := findRuleAction(openNode.Actions, "apply_hnr")
	if actHnr == nil || !actHnr.Recommended {
		t.Fatalf("expected recommended `apply_hnr` on contrapositive_or sorry node, got actions=%+v", openNode.Actions)
	}
	if actCp := findRuleAction(openNode.Actions, "lemma_contrapositive"); actCp == nil {
		t.Fatalf("expected `lemma_contrapositive` offered on contrapositive_or sorry node, got actions=%+v", openNode.Actions)
	}

	s1 := mustMutateLean(t, MutateRequest{
		Filename:   f0.Filename,
		Source:     f0.Source,
		SourceHash: f0.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     openNode.ID,
		ActionID:   actHnr.ID,
		Tactic:     actHnr.Tactic,
	})
	_, n1 := s1.Forest.FindNode(s1.SelectedNodeID)
	if n1 == nil {
		t.Fatalf("missing focused node after apply_hnr")
	}
	actHqr := findRuleAction(n1.Actions, "apply_hqr")
	if actHqr == nil || !actHqr.Recommended {
		t.Fatalf("expected recommended `apply_hqr` after `apply hnr`, got actions=%+v", n1.Actions)
	}

	s2 := mustMutateLean(t, MutateRequest{
		Filename:   s1.Forest.Filename,
		Source:     s1.Forest.Source,
		SourceHash: s1.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     n1.ID,
		ActionID:   actHqr.ID,
		Tactic:     actHqr.Tactic,
	})
	_, n2 := s2.Forest.FindNode(s2.SelectedNodeID)
	if n2 == nil {
		t.Fatalf("missing focused node after apply_hqr")
	}
	actHq := findRuleAction(n2.Actions, "exact_hq")
	if actHq == nil || !actHq.Recommended {
		t.Fatalf("expected recommended `exact_hq` after `apply hqr`, got actions=%+v", n2.Actions)
	}

	s3 := mustMutateLean(t, MutateRequest{
		Filename:   s2.Forest.Filename,
		Source:     s2.Forest.Source,
		SourceHash: s2.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     n2.ID,
		ActionID:   actHq.ID,
		Tactic:     actHq.Tactic,
	})
	if s3.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals in completed IntuitionisticLogic.lean, got %d\nsource:\n%s", s3.Forest.Stats.OpenGoals, s3.Forest.Source)
	}

	// 2. Verify new kernel-backed rules (`intro_neg` on `≠`, `contradiction`, `exfalso`, `∀` apply, `↔` mp, `List`/`Bool`/`Option`)
	suiteSrc := `theorem ne_intro_demo (n : Nat) (h : n = 0 → False) : n ≠ 0 := by
  sorry

theorem contra_demo (P Q : Prop) (hp : P) (hnp : ¬P) : Q := by
  sorry

theorem exfalso_demo (P Q R : Prop) (hp : P) (hpr : P → R) (hnr : ¬R) : Q := by
  sorry

theorem forall_apply_demo (α : Type) (P : α → Prop) (a : α) (hall : ∀ x : α, P x) : P a := by
  sorry

theorem iff_mp_demo (P Q : Prop) (hp : P) (hiff : P ↔ Q) : Q := by
  sorry

theorem std_elim_demo (xs : List Nat) (b : Bool) (o : Option Nat) : True := by
  sorry
`
	fSuite := mustElaborateLean(t, "RuleSuite.lean", suiteSrc, nil)
	applySynthesized := func(cur *ProofForest, nodeID, actionID string) *MutateResponse {
		t.Helper()
		_, nd := cur.FindNode(nodeID)
		if nd == nil {
			t.Fatalf("node %s not found", nodeID)
		}
		act := findRuleAction(nd.Actions, actionID)
		if act == nil {
			t.Fatalf("expected action %q on node %s (goal=%q), got %+v", actionID, nodeID, nd.Goal, nd.Actions)
		}
		res := mustMutateLean(t, MutateRequest{
			Filename:   cur.Filename,
			Source:     cur.Source,
			SourceHash: cur.SourceHash,
			Operation:  "apply_tactic",
			NodeID:     nodeID,
			ActionID:   act.ID,
			Tactic:     act.Tactic,
		})
		for _, d := range res.Forest.Diagnostics {
			if d.Severity == "error" {
				t.Fatalf("unexpected kernel error after %s (%s): %+v\nsource:\n%s", actionID, act.Tactic, d, res.Forest.Source)
			}
		}
		return res
	}

	r1 := applySynthesized(fSuite, "tree_ne_intro_demo_r", "intro_neg")
	r2 := applySynthesized(r1.Forest, r1.SelectedNodeID, "apply_h")
	r3 := applySynthesized(r2.Forest, r2.SelectedNodeID, "exact_heq")

	r4 := applySynthesized(r3.Forest, "tree_contra_demo_r", "contradiction")

	r5 := applySynthesized(r4.Forest, "tree_exfalso_demo_r", "exfalso")
	r6 := applySynthesized(r5.Forest, r5.SelectedNodeID, "apply_hnr")
	r6b := applySynthesized(r6.Forest, r6.SelectedNodeID, "apply_hpr")
	r7 := applySynthesized(r6b.Forest, r6b.SelectedNodeID, "exact_hp")

	r8 := applySynthesized(r7.Forest, "tree_forall_apply_demo_r", "apply_hall")

	r9 := applySynthesized(r8.Forest, "tree_iff_mp_demo_r", "apply_mp_hiff")
	r10 := applySynthesized(r9.Forest, r9.SelectedNodeID, "exact_hp")

	r11 := applySynthesized(r10.Forest, "tree_std_elim_demo_r", "ind_list_xs")
	r12 := applySynthesized(r11.Forest, r11.SelectedNodeID, "cases_bool_b")
	_ = applySynthesized(r12.Forest, r12.SelectedNodeID, "cases_option_o")

	// 3. Coupled existential witness `?w` (`apply Exists.intro`), `∃E` vs `∃I` recommendation priority,
	//    0-arity `Prop`-parameterized `Lem` (`apply nn_em`), quantified `∀` equation `rw [h]`,
	//    non-Prop witness goal `∨E`/`∃E` suppression, and `omega` recommendation precision.
	reviewSrc := `theorem nn_em (P : Prop) : ¬¬(P ∨ ¬P) := by
  intro hnem
  apply hnem
  right
  intro hp
  apply hnem
  left
  exact hp

theorem use_nn_em (Q : Prop) : ¬¬(Q ∨ ¬Q) := by
  sorry

theorem ex_simple (α : Type) (P : α → Prop) (a : α) (h : P a) : ∃ x : α, P x := by
  sorry

theorem ex_prop_order (α : Type) (P Q : α → Prop) (hex : ∃ x : α, P x) (himp : ∀ x : α, P x → Q x) : ∃ x : α, P x ∧ Q x := by
  sorry

theorem ex_const_true (α : Type) (P Q : Prop) (hor : P ∨ Q) (a : α) : ∃ _ : α, True := by
  sorry

theorem quant_rw_demo (f g : Nat → Nat) (a : Nat) (hfg : ∀ x : Nat, f x = g x) : f a + 1 = g a + 1 := by
  sorry

theorem omega_non_linear (f : Nat → Nat) (a : Nat) : f a = f a := by
  sorry

theorem omega_linear (a c : Nat) (h1 : a < c) : a + 1 ≤ c := by
  sorry
`
	fRev := mustElaborateLean(t, "ReviewRegression.lean", reviewSrc, nil)

	// 3a. `Lem (nn_em)` emits `apply nn_em` (not `exact nn_em`) and closes cleanly
	rev1 := applySynthesized(fRev, "tree_use_nn_em_r", "lemma_nn_em")

	// 3b. `∃I (Exists.intro ?m)` scaffolds only 1 primary `sorry` (no orphaned bullet!) and offers `exact h` on `⊢ P ?w`
	rev2 := applySynthesized(rev1.Forest, "tree_ex_simple_r", "exists_meta")
	rev3 := applySynthesized(rev2.Forest, rev2.SelectedNodeID, "exact_h")

	// 3c. In `ex_prop_order`, `∃E (cases hex)` is ★ Recommended BEFORE `∃I`, then `∃I` becomes ★ Recommended
	_, exOrderRoot := rev3.Forest.FindNode("tree_ex_prop_order_r")
	if exOrderRoot == nil {
		t.Fatalf("missing tree_ex_prop_order_r")
	}
	if actExI := findRuleAction(exOrderRoot.Actions, "exists_meta"); actExI == nil || actExI.Recommended {
		t.Fatalf("expected `exists_meta` NOT to be recommended while `hex : ∃ x, P x` is uneliminated, got %+v", actExI)
	}
	if actExE := findRuleAction(exOrderRoot.Actions, "cases_ex_hex"); actExE == nil || !actExE.Recommended {
		t.Fatalf("expected `cases_ex_hex` to be recommended first, got %+v", actExE)
	}
	rev4 := applySynthesized(rev3.Forest, "tree_ex_prop_order_r", "cases_ex_hex")
	_, afterExE := rev4.Forest.FindNode(rev4.SelectedNodeID)
	if actExI2 := findRuleAction(afterExE.Actions, "exists_meta"); actExI2 == nil || !actExI2.Recommended {
		t.Fatalf("expected `exists_meta` to become recommended after eliminating `hex`, got %+v", actExI2)
	}
	rev5 := applySynthesized(rev4.Forest, rev4.SelectedNodeID, "exists_meta")
	rev6 := applySynthesized(rev5.Forest, rev5.SelectedNodeID, "constructor_and")
	rev7 := applySynthesized(rev6.Forest, rev6.SelectedNodeID, "exact_hx")
	rev8 := applySynthesized(rev7.Forest, rev7.SelectedNodeID, "apply_himp")
	rev9 := applySynthesized(rev8.Forest, rev8.SelectedNodeID, "exact_hx")

	// 3d. Degenerate `∃ _ : α, True`: after `trivial`, witness goal `⊢ α` scaffolds cleanly AND suppresses `∨E (cases hor)` on non-Prop goal
	rev10 := applySynthesized(rev9.Forest, "tree_ex_const_true_r", "exists_meta")
	rev11 := applySynthesized(rev10.Forest, rev10.SelectedNodeID, "trivial")
	_, witnessGoalNode := rev11.Forest.FindNode(rev11.SelectedNodeID)
	if witnessGoalNode == nil || !witnessGoalNode.NonPropGoal {
		t.Fatalf("expected remaining witness goal `⊢ α` to be marked NonPropGoal, got %+v", witnessGoalNode)
	}
	if badOr := findRuleAction(witnessGoalNode.Actions, "cases_or_hor"); badOr != nil {
		t.Fatalf("expected `cases hor` (∨E) NOT to be offered on non-Prop witness goal `⊢ α`, got %+v", badOr)
	}
	rev12 := applySynthesized(rev11.Forest, rev11.SelectedNodeID, "exact_a")

	// 3e. `hfg : ∀ x, f x = g x` on `⊢ f a + 1 = g a + 1`: does NOT offer `apply_hfg`, DOES offer `rw_hfg` (`rw [hfg]`)
	_, qRwRoot := rev12.Forest.FindNode("tree_quant_rw_demo_r")
	if badApp := findRuleAction(qRwRoot.Actions, "apply_hfg"); badApp != nil {
		t.Fatalf("expected `apply hfg` NOT to be offered on `f a + 1 = g a + 1`, got %+v", badApp)
	}
	rev13 := applySynthesized(rev12.Forest, "tree_quant_rw_demo_r", "rw_hfg")
	if rev13.Forest.Trees[5].Verdict != "verified" {
		t.Fatalf("expected `rw [hfg]` to close `f a + 1 = g a + 1` (via rw's built-in rfl), got verdict=%s", rev13.Forest.Trees[5].Verdict)
	}

	// 3f. `omega` is NOT ★ Recommended on `f a = f a` (function app), and IS ★ Recommended on `a + 1 ≤ c`
	_, nonLinNode := rev13.Forest.FindNode("tree_omega_non_linear_r")
	if om := findRuleAction(nonLinNode.Actions, "omega"); om != nil && om.Recommended {
		t.Fatalf("expected `omega` NOT to be recommended on function equality `f a = f a`, got %+v", om)
	}
	rev14 := applySynthesized(rev13.Forest, "tree_omega_non_linear_r", "rfl")

	_, linNode := rev14.Forest.FindNode("tree_omega_linear_r")
	if om := findRuleAction(linNode.Actions, "omega"); om == nil || !om.Recommended {
		t.Fatalf("expected `omega` to be ★ Recommended on linear inequality `a + 1 ≤ c`, got %+v", om)
	}
	rev15 := applySynthesized(rev14.Forest, "tree_omega_linear_r", "omega")
	if rev15.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected all 8 theorems in ReviewRegression.lean verified with 0 open goals, got %d\nsource:\n%s",
			rev15.Forest.Stats.OpenGoals, rev15.Forest.Source)
	}
}

type mockFuncDispatcher func(ctx context.Context, meta DispatchContext, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error)

func (f mockFuncDispatcher) Dispatch(ctx context.Context, meta DispatchContext, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	return f(ctx, meta, filename, cleanSource, res)
}

func TestEmbeddedLayoutCodecCommentClosersAndLegacyScanner(t *testing.T) {
	// 1. Lean notes/titles containing `-/` and `} -/` and `/-` never break outer `/-! ... -/` comment
	leanSrc := "theorem safe_codec : True := by\n  trivial\n"
	trickyLayout := &SidecarLayout{
		Version:     1,
		Title:       "Title with -/ and /- markers",
		Orientation: "topdown",
		TreeOffsets: map[string]Vec2{"safe_codec": {X: 140, Y: -80}},
		Notes: []BoardNote{
			{
				ID:    "n_lean_1",
				Title: "Closer } -/ inside JSON string",
				Body:  "Check inline /- nested -/ and raw -/ and } -/ and /-/ sequences",
				Color: "amber",
				X:     42,
				Y:     -18,
			},
		},
	}

	embeddedLean := prover.EmbedLayoutComment("Codec.lean", leanSrc, trickyLayout)
	// Count occurrences of raw "-/" — only the single outer comment terminator at the end may exist.
	if gotClosers := strings.Count(embeddedLean, "-/"); gotClosers != 1 {
		t.Fatalf("expected exactly 1 raw '-/' in embedded Lean output, got %d:\n%s", gotClosers, embeddedLean)
	}
	if gotOpeners := strings.Count(embeddedLean, "/-"); gotOpeners != 1 {
		t.Fatalf("expected exactly 1 raw '/-' (the outer '/-!') in embedded Lean output, got %d:\n%s", gotOpeners, embeddedLean)
	}
	if stripped := prover.StripEmbeddedLayout("Codec.lean", embeddedLean); stripped != leanSrc {
		t.Fatalf("Lean StripEmbeddedLayout mismatch:\ngot:  %q\nwant: %q", stripped, leanSrc)
	}
	extractedLean := prover.ExtractEmbeddedLayout("Codec.lean", embeddedLean)
	if extractedLean == nil || len(extractedLean.Notes) != 1 {
		t.Fatalf("Lean ExtractEmbeddedLayout failed: %+v", extractedLean)
	}
	if extractedLean.Title != trickyLayout.Title ||
		extractedLean.Notes[0].Title != trickyLayout.Notes[0].Title ||
		extractedLean.Notes[0].Body != trickyLayout.Notes[0].Body {
		t.Fatalf("Lean round-trip corrupted note strings: got %+v, want %+v", extractedLean, trickyLayout)
	}

	// 2. Rocq notes/titles containing `*)`, `} *)`, and `(*` never break outer `(* ... *)` comment
	rocqSrc := "Theorem safe_rocq : True.\nProof. exact I. Qed.\n"
	rocqLayout := &SidecarLayout{
		Version: 1,
		Title:   "Rocq *) and (* title",
		Notes: []BoardNote{{
			ID:    "n_rocq_1",
			Title: "Tricky } *) title",
			Body:  "Rocq comment (* nested *) and *) and (*)",
			Color: "sky",
		}},
	}
	embeddedRocq := prover.EmbedLayoutComment("Codec.v", rocqSrc, rocqLayout)
	if gotClosers := strings.Count(embeddedRocq, "*)"); gotClosers != 1 {
		t.Fatalf("expected exactly 1 raw '*)' in embedded Rocq output, got %d:\n%s", gotClosers, embeddedRocq)
	}
	if gotOpeners := strings.Count(embeddedRocq, "(*"); gotOpeners != 1 {
		t.Fatalf("expected exactly 1 raw '(*' in embedded Rocq output, got %d:\n%s", gotOpeners, embeddedRocq)
	}
	if stripped := prover.StripEmbeddedLayout("Codec.v", embeddedRocq); stripped != rocqSrc {
		t.Fatalf("Rocq StripEmbeddedLayout mismatch:\ngot:  %q\nwant: %q", stripped, rocqSrc)
	}
	extractedRocq := prover.ExtractEmbeddedLayout("Codec.v", embeddedRocq)
	if extractedRocq == nil || len(extractedRocq.Notes) != 1 || extractedRocq.Notes[0].Body != rocqLayout.Notes[0].Body {
		t.Fatalf("Rocq ExtractEmbeddedLayout mismatch: %+v", extractedRocq)
	}

	// 3. Legacy unescaped files containing `} -/` or `} *)` inside JSON string literals extract & strip cleanly
	legacyLean := leanSrc + "\n/-! @proof-forest\n{\n  \"version\": 1,\n  \"notes\": [{\"id\": \"leg\", \"body\": \"legacy } -/ fragment\", \"color\": \"mint\"}]\n}\n-/\n"
	if legExt := prover.ExtractEmbeddedLayout("Codec.lean", legacyLean); legExt == nil || len(legExt.Notes) != 1 || legExt.Notes[0].Body != "legacy } -/ fragment" {
		t.Fatalf("legacy Lean `} -/` extraction failed: %+v", legExt)
	}
	if legStrip := prover.StripEmbeddedLayout("Codec.lean", legacyLean); legStrip != leanSrc {
		t.Fatalf("legacy Lean `} -/` strip left residual fragment:\ngot:  %q\nwant: %q", legStrip, leanSrc)
	}
}

func TestMutateLeanProofRejectsWorkerFailuresAndNoKernel(t *testing.T) {
	openSrc := "theorem t_open : True := by\n  sorry\n"
	mkOpenForest := func() *ProofForest {
		return &ProofForest{
			EngineMode: "lean4-proof-only",
			Source:     openSrc,
			Trees: []DerivationTree{{
				ID:        "tree_t_open",
				Name:      "t_open",
				DeclKind:  "theorem",
				Statement: "True",
				Verdict:   "incomplete",
				StartLine: 1,
				EndLine:   2,
				Range:     &SyntaxRange{StartByte: 0, EndByte: len(openSrc) - 1, StartLine: 1, StartCol: 1, EndLine: 2, EndCol: 8},
				RootID:    "tree_t_open_r",
				Nodes: []*DerivationNode{{
					ID:       "tree_t_open_r",
					TreeID:   "tree_t_open",
					Goal:     "True",
					GoalHead: "True",
					Status:   "open",
					Hole:     &GoalHole{Kind: "sorry", StartByte: strings.Index(openSrc, "sorry"), EndByte: strings.Index(openSrc, "sorry") + 5, Indent: 2},
				}},
			}},
		}
	}

	// 1. Every infra error (including mid-mutation timeout on 2nd patched elaboration) propagates out of MutateLeanProof
	for _, simErr := range []error{
		ErrWorkerTimeout,
		ErrWorkerMemoryLimit,
		ErrLeanToolchainNotFound,
		errors.New("connection reset by peer"),
	} {
		calls := 0
		disp := mockFuncDispatcher(func(_ context.Context, _ DispatchContext, _, src string, _ WorkspaceResolution) (*ProofForest, error) {
			calls++
			if calls == 1 {
				return mkOpenForest(), nil
			}
			return nil, simErr
		})
		res, err := MutateLeanProof(context.Background(), DispatchContext{}, disp, MutateRequest{
			Filename:  "TimeoutMidFlight.lean",
			Source:    openSrc,
			Operation: "apply_tactic",
			NodeID:    "tree_t_open_r",
			Tactic:    "trivial",
		}, nil)
		if err == nil || res != nil {
			t.Fatalf("expected error %v on 2nd patched elaboration, got res=%+v err=%v", simErr, res, err)
		}
		if simErr == ErrWorkerTimeout && !errors.Is(err, ErrWorkerTimeout) {
			t.Fatalf("expected wrapped ErrWorkerTimeout, got %v", err)
		}
	}

	// 2. `add_theorem` also rejects `no-kernel` and `ErrLeanToolchainNotFound`
	noKernelDisp := mockFuncDispatcher(func(_ context.Context, _ DispatchContext, _, _ string, _ WorkspaceResolution) (*ProofForest, error) {
		return &ProofForest{EngineMode: "no-kernel"}, nil
	})
	if res, err := MutateLeanProof(context.Background(), DispatchContext{}, noKernelDisp, MutateRequest{
		Filename:  "NoKernel.lean",
		Source:    "",
		Operation: "add_theorem",
		DeclKind:  "theorem",
		DeclName:  "cant_verify",
		Goal:      "True",
	}, nil); err == nil || res != nil || !errors.Is(err, ErrLeanToolchainNotFound) {
		t.Fatalf("expected add_theorem in no-kernel mode to fail with ErrLeanToolchainNotFound, got res=%+v err=%v", res, err)
	}
}

func TestParserImportHeaderLogicalOpsAndPatcherEdgeCases(t *testing.T) {
	// 1. Inline block comments & same-line subsequent `import` or declaration stop in ParseLeanImportHeader
	hdrSrc := "import/- inline comment -/Std.Data\nimport Alpha.One import Beta.Two theorem stop_here : True := trivial\nimport NotInHeader\n"
	imps := ParseLeanImportHeader(hdrSrc)
	var gotMods []string
	for _, imp := range imps {
		gotMods = append(gotMods, imp.Module)
	}
	wantMods := "Std.Data,Alpha.One,Beta.Two"
	if strings.Join(gotMods, ",") != wantMods {
		t.Fatalf("ParseLeanImportHeader got %v, want [%s]", gotMods, wantMods)
	}

	// 2. normalizeLogicalOps preserves Boolean `!=` and monadic `>>=` / `>=>` while normalizing `>=` and `<=`
	if got := normalizeLogicalOps("a != b"); got != "a != b" {
		t.Fatalf("normalizeLogicalOps corrupted '!=': got %q", got)
	}
	if got := normalizeLogicalOps("mx >>= f >=> g"); got != "mx >>= f >=> g" {
		t.Fatalf("normalizeLogicalOps corrupted '>>=' or '>=>': got %q", got)
	}
	if got := normalizeLogicalOps("a >= b /\\ c <= d -> e"); got != "a ≥ b ∧ c ≤ d → e" {
		t.Fatalf("normalizeLogicalOps unexpected output: got %q", got)
	}

	// 3. `extractLemmaMutation`:
	//    (a) steps back before `set_option ... in`
	//    (b) checks `curForest.Commands` + open namespace for duplicate declarations
	//    (c) rejects goals referencing inaccessible `✝` binders instead of emitting unparseable syntax
	setOptSrc := "set_option pp.universes false in\ntheorem opt_thm (P : Prop) (hp : P) : P := by\n  sorry\n"
	thmIdx := strings.Index(setOptSrc, "theorem opt_thm")
	sorryIdx := strings.Index(setOptSrc, "sorry")
	var capturedPatched string
	setOptDisp := mockFuncDispatcher(func(_ context.Context, _ DispatchContext, _, src string, _ WorkspaceResolution) (*ProofForest, error) {
		if src == setOptSrc {
			return &ProofForest{
				EngineMode: "lean4-proof-only",
				Source:     src,
				Commands: []CommandUnit{{
					Range:      SyntaxRange{StartByte: 0, EndByte: len(src) - 1, StartLine: 1, EndLine: 3},
					DeclNames:  []string{"opt_thm"},
					ShortNames: []string{"opt_thm"},
				}},
				Trees: []DerivationTree{{
					ID:            "tree_opt_thm",
					Name:          "opt_thm",
					QualifiedName: "opt_thm",
					DeclKind:      "theorem",
					Statement:     "P",
					Verdict:       "incomplete",
					Range:         &SyntaxRange{StartByte: thmIdx, EndByte: len(src) - 1, StartLine: 2, EndLine: 3},
					RootID:        "n_root",
					Nodes: []*DerivationNode{{
						ID:         "n_root",
						TreeID:     "tree_opt_thm",
						Goal:       "P",
						Status:     "open",
						Hypotheses: []Hypothesis{{Name: "P", Type: "Prop"}, {Name: "hp", Type: "P"}},
						Hole:       &GoalHole{Kind: "sorry", StartByte: sorryIdx, EndByte: sorryIdx + 5, Indent: 2},
					}},
				}},
			}, nil
		}
		capturedPatched = src
		return &ProofForest{
			EngineMode: "lean4-proof-only",
			Source:     src,
			Trees: []DerivationTree{
				{ID: "tree_opt_lem", Name: "opt_lem", QualifiedName: "opt_lem", RootID: "tree_opt_lem_r"},
				{ID: "tree_opt_thm", Name: "opt_thm", QualifiedName: "opt_thm", RootID: "n_root"},
			},
		}, nil
	})
	if _, err := MutateLeanProof(context.Background(), DispatchContext{}, setOptDisp, MutateRequest{
		Filename:  "SetOpt.lean",
		Source:    setOptSrc,
		Operation: "extract_lemma",
		NodeID:    "n_root",
		DeclName:  "opt_lem",
	}, nil); err != nil {
		t.Fatalf("extract_lemma before set_option failed: %v", err)
	}
	if strings.Index(capturedPatched, "theorem opt_lem") != 0 ||
		strings.Index(capturedPatched, "set_option pp.universes false in\ntheorem opt_thm") < 0 {
		t.Fatalf("expected extracted lemma placed before `set_option ... in`, got:\n%s", capturedPatched)
	}

	// 3b. Open namespace duplicate declaration check in `add_theorem`
	openNsSrc := "namespace OpenNs\ndef taken_name : Nat := 1\n"
	openNsDisp := mockFuncDispatcher(func(_ context.Context, _ DispatchContext, _, src string, _ WorkspaceResolution) (*ProofForest, error) {
		return &ProofForest{
			EngineMode: "lean4-proof-only",
			Source:     src,
			Commands: []CommandUnit{{
				NsPrefix:   "OpenNs",
				DeclNames:  []string{"OpenNs.taken_name"},
				ShortNames: []string{"taken_name"},
			}},
		}, nil
	})
	if _, err := MutateLeanProof(context.Background(), DispatchContext{}, openNsDisp, MutateRequest{
		Filename:  "OpenNs.lean",
		Source:    openNsSrc,
		Operation: "add_theorem",
		DeclKind:  "theorem",
		DeclName:  "taken_name",
		Goal:      "True",
	}, nil); err == nil || !strings.Contains(err.Error(), "already exists") {
		t.Fatalf("expected duplicate check in open namespace to reject `taken_name`, got %v", err)
	}

	// 3c. Inaccessible `✝` binder in extracted goal is cleanly rejected
	daggerDisp := mockFuncDispatcher(func(_ context.Context, _ DispatchContext, _, src string, _ WorkspaceResolution) (*ProofForest, error) {
		return &ProofForest{
			EngineMode: "lean4-proof-only",
			Source:     src,
			Trees: []DerivationTree{{
				ID:     "tree_dag",
				Name:   "dag",
				RootID: "n_dag",
				Nodes: []*DerivationNode{{
					ID:         "n_dag",
					TreeID:     "tree_dag",
					Goal:       "x✝ = x✝",
					Status:     "open",
					Hypotheses: []Hypothesis{{Name: "x✝", Type: "Nat"}},
					Hole:       &GoalHole{Kind: "sorry", StartByte: 0, EndByte: 5, Indent: 2},
				}},
			}},
		}, nil
	})
	if _, err := MutateLeanProof(context.Background(), DispatchContext{}, daggerDisp, MutateRequest{
		Filename:  "Dagger.lean",
		Source:    "sorry\n",
		Operation: "extract_lemma",
		NodeID:    "n_dag",
		DeclName:  "dag_lem",
	}, nil); err == nil || !strings.Contains(err.Error(), "✝") {
		t.Fatalf("expected inaccessible ✝ goal to be rejected cleanly, got %v", err)
	}

	// 4. `ensureReferencedTheoremsPrecede` sub-line byte-range hoisting when commands share lines
	c0 := "def keep_pre : Nat := 1"
	c1 := "theorem consumer : True := by sorry"
	c2 := "theorem helper : True := by trivial"
	c3 := "def keep_post : Nat := 2"
	sameLineSrc := c0 + "  " + c1 + "\n" + c2 + "  " + c3 + "\n"
	c0Start, c0End := 0, len(c0)
	c1Start := strings.Index(sameLineSrc, c1)
	c1End := c1Start + len(c1)
	c2Start := strings.Index(sameLineSrc, c2)
	c2End := c2Start + len(c2)
	c3Start := strings.Index(sameLineSrc, c3)
	c3End := c3Start + len(c3)

	sameLineForest := &ProofForest{
		Commands: []CommandUnit{
			{Range: SyntaxRange{StartByte: c0Start, EndByte: c0End, StartLine: 1, EndLine: 1}, ScopeKey: "0@0", IsMovable: true, DeclNames: []string{"keep_pre"}, ShortNames: []string{"keep_pre"}},
			{Range: SyntaxRange{StartByte: c1Start, EndByte: c1End, StartLine: 1, EndLine: 1}, ScopeKey: "0@0", IsMovable: true, DeclNames: []string{"consumer"}, ShortNames: []string{"consumer"}},
			{Range: SyntaxRange{StartByte: c2Start, EndByte: c2End, StartLine: 2, EndLine: 2}, ScopeKey: "0@0", IsMovable: true, DeclNames: []string{"helper"}, ShortNames: []string{"helper"}},
			{Range: SyntaxRange{StartByte: c3Start, EndByte: c3End, StartLine: 2, EndLine: 2}, ScopeKey: "0@0", IsMovable: true, DeclNames: []string{"keep_post"}, ShortNames: []string{"keep_post"}},
		},
	}
	reordered, changed, hErr := ensureReferencedTheoremsPrecede(
		sameLineForest,
		sameLineSrc,
		"consumer",
		&SyntaxRange{StartByte: c1Start, EndByte: c1End, StartLine: 1, EndLine: 1},
		1,
		"apply helper",
	)
	if hErr != nil || !changed {
		t.Fatalf("expected sub-line hoist to succeed, got changed=%v err=%v", changed, hErr)
	}
	if !strings.Contains(reordered, c0) || !strings.Contains(reordered, c3) {
		t.Fatalf("sub-line hoist clobbered adjacent commands on shared lines:\n%s", reordered)
	}
	if strings.Index(reordered, c2) > strings.Index(reordered, c1) || strings.Count(reordered, "theorem helper") != 1 {
		t.Fatalf("expected single `helper` placed before `consumer`, got:\n%s", reordered)
	}
}

func TestLeanSyntaxOwnRawTacticBranchLabelsAndScopedLemmaRefs(t *testing.T) {
	src := strings.Join([]string{
		"theorem helper_lem : True := by trivial",
		"",
		"theorem demo (h : Bool) (p : True ∧ True) : True := by",
		"  cases (match h with | true => true | false => false) with",
		"  | true =>",
		"    have hcut : True := by",
		"      exact helper_lem",
		"    cases p with",
		"    | intro",
		"        a b =>",
		"      exact hcut",
		"  | false =>",
		"    exact helper_lem",
		"",
		"theorem cuts_and_cases (b : Bool) (p : True ∧ True) : True := by",
		"  have ⟨x, y⟩ : True ∧ True := by",
		"    exact p",
		"  have : True := by",
		"    exact x",
		"  suffices True → True by",
		"    exact this y",
		"  intro htrue",
		"  cases b with | true => exact htrue | false => exact htrue",
		"",
		"theorem standalone_case (b : Bool) (P Q : Prop) (hor : P ∨ Q) : P ∨ Q := by",
		"  cases b",
		"  case true =>",
		"    cases hor",
		"    case inr hq =>",
		"      right",
		"      exact hq",
		"    case inl hp =>",
		"      left",
		"      exact hp",
		"  case false =>",
		"    exact hor",
		"",
		"theorem empty_case_arm (P Q : Prop) (hor : P ∨ Q) : P ∨ Q := by",
		"  cases hor",
		"  case inl hp =>",
		"    left",
		"    exact hp",
		"  case inr hq =>",
		"    skip",
		"",
	}, "\n")

	requireLocalLean(t)
	forest, err := ElaborateLeanSource(context.Background(), DispatchContext{}, nil, "SyntaxSteps.lean", src, nil)
	if err != nil {
		t.Fatalf("ElaborateLeanSource failed: %v", err)
	}
	for _, d := range forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected kernel error in SyntaxSteps.lean: %+v", d)
		}
	}

	_, nRoot := forest.FindNode("tree_demo_r")
	if nRoot == nil || nRoot.RawTactic != "cases (match h with | true => true | false => false)" || len(nRoot.PremiseIDs) != 2 {
		t.Fatalf("unexpected tree_demo root node: %+v", nRoot)
	}
	_, nHave := forest.FindNode(nRoot.PremiseIDs[0])
	_, nFalse := forest.FindNode(nRoot.PremiseIDs[1])
	if nHave.BranchLabel != "| true" || nFalse.BranchLabel != "| false" {
		t.Fatalf("unexpected root branch labels: %q / %q", nHave.BranchLabel, nFalse.BranchLabel)
	}
	if nHave.RawTactic != "have hcut : True := by" || len(nHave.PremiseIDs) != 2 {
		t.Fatalf("unexpected have node: %+v", nHave)
	}
	_, nEx1 := forest.FindNode(nHave.PremiseIDs[0])
	_, nCasesP := forest.FindNode(nHave.PremiseIDs[1])
	if nEx1.BranchLabel != "prove hcut" || nCasesP.BranchLabel != "with hcut" {
		t.Fatalf("unexpected have branch labels: %q / %q", nEx1.BranchLabel, nCasesP.BranchLabel)
	}
	if nCasesP.RawTactic != "cases p with | intro a b" {
		t.Fatalf("1-arm multiline pattern destructuring RawTactic = %q, want %q", nCasesP.RawTactic, "cases p with | intro a b")
	}
	if len(nRoot.LemmaRefs) != 0 || len(nHave.LemmaRefs) != 0 {
		t.Fatalf("compound nodes leaked descendant LemmaRefs: root=%+v have=%+v", nRoot.LemmaRefs, nHave.LemmaRefs)
	}
	if len(nEx1.LemmaRefs) != 1 || len(nFalse.LemmaRefs) != 1 {
		t.Fatalf("expected leaf exact nodes to retain LemmaRefs to helper_lem: ex1=%+v false=%+v", nEx1.LemmaRefs, nFalse.LemmaRefs)
	}
	if len(forest.LemmaLinks) != 2 {
		t.Fatalf("expected exactly 2 LemmaLinks (only leaf exact nodes), got %d: %+v", len(forest.LemmaLinks), forest.LemmaLinks)
	}

	_, patHave := forest.FindNode("tree_cuts_and_cases_r")
	if patHave == nil || patHave.RawTactic != "have ⟨x, y⟩ : True ∧ True := by" || len(patHave.PremiseIDs) != 2 {
		t.Fatalf("unexpected pattern have node: %+v", patHave)
	}
	_, patProve := forest.FindNode(patHave.PremiseIDs[0])
	_, anonHave := forest.FindNode(patHave.PremiseIDs[1])
	if patProve.BranchLabel != "prove ⟨x, y⟩" || anonHave.BranchLabel != "with ⟨x, y⟩" {
		t.Fatalf("pattern have branch labels = %q / %q", patProve.BranchLabel, anonHave.BranchLabel)
	}
	_, anonProve := forest.FindNode(anonHave.PremiseIDs[0])
	_, anonSuf := forest.FindNode(anonHave.PremiseIDs[1])
	if anonProve.BranchLabel != "prove this" || anonSuf.BranchLabel != "with this" {
		t.Fatalf("anonymous have branch labels = %q / %q", anonProve.BranchLabel, anonSuf.BranchLabel)
	}
	if anonSuf.RawTactic != "suffices True → True by" || len(anonSuf.PremiseIDs) != 2 {
		t.Fatalf("unexpected anonymous suffices node: %+v", anonSuf)
	}
	_, sufUse := forest.FindNode(anonSuf.PremiseIDs[0])
	_, sufProve := forest.FindNode(anonSuf.PremiseIDs[1])
	if sufUse.BranchLabel != "with this" || sufProve.BranchLabel != "prove this" {
		t.Fatalf("anonymous suffices branch labels = %q / %q", sufUse.BranchLabel, sufProve.BranchLabel)
	}
	_, inlineCases := forest.FindNode(sufProve.PremiseIDs[0])
	if inlineCases == nil || inlineCases.RawTactic != "cases b" || len(inlineCases.PremiseIDs) != 2 {
		t.Fatalf("unexpected inline cases node: %+v", inlineCases)
	}
	_, ic0 := forest.FindNode(inlineCases.PremiseIDs[0])
	_, ic1 := forest.FindNode(inlineCases.PremiseIDs[1])
	if ic0.BranchLabel != "| true" || ic1.BranchLabel != "| false" {
		t.Fatalf("inline cases branch labels = %q / %q", ic0.BranchLabel, ic1.BranchLabel)
	}

	_, scRoot := forest.FindNode("tree_standalone_case_r")
	if scRoot == nil || scRoot.RawTactic != "cases b" || len(scRoot.PremiseIDs) != 2 {
		t.Fatalf("unexpected standalone_case root: %+v", scRoot)
	}
	_, sc0 := forest.FindNode(scRoot.PremiseIDs[0])
	_, sc1 := forest.FindNode(scRoot.PremiseIDs[1])
	// `Bool` constructors are ordered `false` then `true`; out-of-order `case true =>` / `case false =>`
	// labels each premise directly without inserting dummy wrapper steps, and preserves renamed `case` binders.
	if sc0.BranchLabel != "case false" || sc1.BranchLabel != "case true" || sc0.RawTactic != "exact hor" || sc1.RawTactic != "cases hor" {
		t.Fatalf("standalone case labels/rawTactic = %+v / %+v", sc0, sc1)
	}
	if len(sc1.PremiseIDs) != 2 {
		t.Fatalf("expected 2 premises under nested `cases hor`, got %+v", sc1)
	}
	_, orInl := forest.FindNode(sc1.PremiseIDs[0])
	_, orInr := forest.FindNode(sc1.PremiseIDs[1])
	if orInl.BranchLabel != "case inl hp" || orInr.BranchLabel != "case inr hq" {
		t.Fatalf("expected binder-renaming case branch labels 'case inl hp' / 'case inr hq', got %q / %q", orInl.BranchLabel, orInr.BranchLabel)
	}
	hasRenamedHp := false
	for _, hyp := range orInl.Hypotheses {
		if hyp.Name == "hp" && hyp.IsNew {
			hasRenamedHp = true
			break
		}
	}
	if !hasRenamedHp {
		t.Fatalf("expected renamed hypothesis `hp` (not `h✝`) in `case inl hp` context, got %+v", orInl.Hypotheses)
	}

	emptyCaseTree, ecRoot := forest.FindNode("tree_empty_case_arm_r")
	if emptyCaseTree == nil || ecRoot == nil || emptyCaseTree.Verdict != "incomplete" || len(ecRoot.PremiseIDs) != 2 {
		t.Fatalf("expected empty_case_arm to remain incomplete with 2 premises, got tree=%+v root=%+v", emptyCaseTree, ecRoot)
	}
	_, ecInr := forest.FindNode(ecRoot.PremiseIDs[1])
	if ecInr == nil || ecInr.BranchLabel != "case inr hq" {
		t.Fatalf("expected empty `case inr hq =>` arm to carry branchLabel 'case inr hq', got %+v", ecInr)
	}
}

func TestTermModeTheoremsEquationSafetyAndTacticUpgradeMutations(t *testing.T) {
	src := strings.Join([]string{
		"theorem term_open (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := sorry",
		"",
		"theorem term_closed (P : Prop) (hp : P) : P := hp",
		"",
		"theorem term_err : True := nonexistent_term_ident",
		"",
		"example : 1 + 1 = 2 := rfl",
		"",
		"theorem eq_thm : Nat → True",
		"  | 0 => True.intro",
		"  | _ + 1 => True.intro",
		"",
	}, "\n")

	f0 := mustElaborateLean(t, "TermMode.lean", src, nil)
	if len(f0.Trees) != 5 {
		t.Fatalf("expected 5 trees (4 term-mode + 1 equation-mode), got %d: %+v", len(f0.Trees), f0.Trees)
	}
	if f0.Trees[3].DeclKind != "example" || f0.Trees[3].Statement != "1 + 1 = 2" || f0.Trees[3].Verdict != "verified" {
		t.Fatalf("expected term-mode example statement '1 + 1 = 2' and verdict 'verified', got %+v", f0.Trees[3])
	}
	// Equation-mode theorem (`| 0 => ...`) has no `declValSimple` span and MUST NOT allow `CanPrune` header corruption.
	_, eqRoot := f0.FindNode("tree_eq_thm_r")
	if eqRoot == nil || eqRoot.CanEdit || eqRoot.CanPrune || f0.Trees[4].Verdict != "verified" {
		t.Fatalf("expected equation-mode theorem to be verified & non-prunable, got tree=%+v root=%+v", f0.Trees[4], eqRoot)
	}

	// 1. Applying `constructor` onto term-mode `:= sorry` transitions seamlessly into `:= by\n  constructor`!
	m1 := mustMutateLean(t, MutateRequest{
		Filename:   "TermMode.lean",
		Source:     f0.Source,
		SourceHash: f0.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_term_open_r",
		ActionID:   "constructor_and",
		Tactic:     "constructor",
	})
	if !strings.Contains(m1.Forest.Source, ":= by\n  constructor") || len(m1.Forest.Trees[0].Nodes) != 3 {
		t.Fatalf("expected `:= sorry` upgraded to `:= by\\n  constructor` with 2 subgoals, got:\n%s", m1.Forest.Source)
	}

	// 2. Resetting term-mode `:= hp` (`prune_node`) transitions into `:= by\n  sorry` so tactics can be applied!
	m2 := mustMutateLean(t, MutateRequest{
		Filename:   "TermMode.lean",
		Source:     m1.Forest.Source,
		SourceHash: m1.Forest.SourceHash,
		Operation:  "prune_node",
		NodeID:     "tree_term_closed_r",
	})
	m3 := mustMutateLean(t, MutateRequest{
		Filename:   "TermMode.lean",
		Source:     m2.Forest.Source,
		SourceHash: m2.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_term_closed_r",
		Tactic:     "exact hp",
	})
	if m3.Forest.Trees[1].Verdict != "verified" {
		t.Fatalf("expected pruned & re-proved term_closed to be verified, got %+v", m3.Forest.Trees[1])
	}

	// 3. Replacing errored term-mode `:= nonexistent_term_ident` with tactic `trivial` transitions into `:= by\n  trivial`!
	m4 := mustMutateLean(t, MutateRequest{
		Filename:   "TermMode.lean",
		Source:     m3.Forest.Source,
		SourceHash: m3.Forest.SourceHash,
		Operation:  "apply_tactic",
		NodeID:     "tree_term_err_r",
		Tactic:     "trivial",
	})
	if m4.Forest.Trees[2].Verdict != "verified" {
		t.Fatalf("expected errored term_err replaced with `trivial` to be verified, got %+v (diags=%+v)",
			m4.Forest.Trees[2], m4.Forest.Diagnostics)
	}
}
