import Modular.Basic

-- PRFRST Example 04 (Part 2): Cross-File Modular Proof Forest
-- Imports `Modular.Basic` from the sibling file in this workspace.

theorem composed_pipeline (A B C D : Prop) (hAB : A → B) (hBC : B → C) (hCD : C → D) (ha : A) : D := by
  have hc : C := by
    apply imp_trans_lemma hAB hBC
    exact ha
  apply hCD
  exact hc

theorem symmetric_conjunction_chain (P Q R : Prop) (hpq : P ∧ Q) (hqr : Q → R) : R ∧ P := by
  have hqp : Q ∧ P := by
    apply and_swap_lemma
    exact hpq
  cases hqp with
  | intro hq hp =>
    constructor
    · apply hqr
      exact hq
    · exact hp

theorem modular_open_frontier (P Q R : Prop) (h_or : P ∨ Q) (hPR : P → R) (hQR : Q → R) : R := by
  -- Open frontier: apply `or_elim_step` imported from `Modular.Basic`!
  sorry
