-- PRFRST Example 01: Constructive Logic & Metavariable Coupling
-- Pure Lean 4 syntax verified by the Lean 4 kernel.
-- Demonstrates forward `have` cuts, cross-theorem reuse,
-- shared existential metavariables (`?w`), and an open `sorry` subgoal.

theorem imp_trans_step {P Q R : Prop} (hPQ : P → Q) (hQR : Q → R) : P → R := by
  intro hp
  have hq : Q := by
    apply hPQ
    exact hp
  apply hQR
  exact hq

theorem diamond_conjunction (P Q R S : Prop) (hPQ : P → Q) (hPR : P → R) (hQRS : Q → R → S) : P → Q ∧ S := by
  intro hp
  have hq : Q := by
    apply hPQ
    exact hp
  constructor
  · exact hq
  · have hr : R := by
      apply hPR
      exact hp
    apply hQRS
    · exact hq
    · exact hr

theorem coupled_witness_synthesis (A : Type) (P Q : A → Prop) (a₀ : A) (hpa : P a₀) (himp : ∀ x : A, P x → Q x) : ∃ x : A, P x ∧ Q x := by
  apply Exists.intro
  constructor
  · exact hpa
  · apply himp
    exact hpa

theorem disjunctive_frontier (P Q R : Prop) (h_or : P ∨ Q) (hPQ : P → Q) (hQR : Q → R) : R := by
  cases h_or with
  | inl hp =>
    apply imp_trans_step hPQ hQR
    exact hp
  | inr hq =>
    -- Open frontier: inspect this `sorry` leaf on the canvas!
    sorry
