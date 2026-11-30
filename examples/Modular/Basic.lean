-- PRFRST Example 04 (Part 1): Reusable Propositional & Structural Lemmas
-- Pure Lean 4 module imported by `Modular/Main.lean` via `import Modular.Basic`.

theorem imp_trans_lemma {P Q R : Prop} (hPQ : P → Q) (hQR : Q → R) (hp : P) : R := by
  apply hQR
  apply hPQ
  exact hp

theorem and_swap_lemma {P Q : Prop} (h : P ∧ Q) : Q ∧ P := by
  cases h with
  | intro hp hq =>
    constructor
    · exact hq
    · exact hp

theorem or_elim_step {P Q R : Prop} (hOr : P ∨ Q) (hL : P → R) (hR : Q → R) : R := by
  cases hOr with
  | inl hp =>
    apply hL
    exact hp
  | inr hq =>
    apply hR
    exact hq
