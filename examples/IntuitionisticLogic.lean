-- SPDX-License-Identifier: Apache-2.0
-- Copyright (C) 2026 MobiusOne.org and contributors

-- Proof Forest Demo 01: Intuitionistic Logic & Gödel–Gentzen ¬¬ Translation
-- Constructive natural deduction (NJ) derivations of double-negated classical laws,
-- Brouwer's triple-negation collapse, coupled existential witness synthesis (`?w`),
-- and an open contraposition frontier ready for interactive completion on the whiteboard.

theorem dni {P : Prop} (hp : P) : ¬¬P := by
  intro hnp
  apply hnp
  exact hp

theorem contrapositive {P Q : Prop} (hpq : P → Q) (hnq : ¬Q) : ¬P := by
  intro hp
  apply hnq
  apply hpq
  exact hp

-- Constructive irrefutability of the Law of Excluded Middle (without `Classical.em`)
theorem lem_double_neg (P : Prop) : ¬¬(P ∨ ¬P) := by
  intro h_nem
  have h_np : ¬P := by
    intro hp
    apply h_nem
    left
    exact hp
  apply h_nem
  right
  exact h_np

-- Peirce's Law `((P → Q) → P) → P` embedded constructively under double negation
theorem peirce_double_neg (P Q : Prop) : ¬¬(((P → Q) → P) → P) := by
  intro h_refute
  apply h_refute
  intro h_pqp
  apply h_pqp
  intro hp
  have h_bot : False := by
    apply h_refute
    intro h_unused
    exact hp
  cases h_bot

-- Brouwer's triple-negation equivalence, reusing `dni` and `contrapositive`
theorem triple_negation_iff (P : Prop) : ¬¬¬P ↔ ¬P := by
  constructor
  · intro hnnnp
    apply contrapositive
    · intro hp
      exact dni hp
    · exact hnnnp
  · intro hnp
    exact dni hnp

-- Existential witness propagation: `apply Exists.intro` defers witness `?w` across both branches
theorem witness_propagation (α : Type) (P Q : α → Prop)
    (hex : ∃ x : α, P x) (himp : ∀ x : α, P x → Q x) : ∃ x : α, P x ∧ Q x := by
  cases hex with
  | intro a hpa =>
    apply Exists.intro
    constructor
    · exact hpa
    · apply himp
      exact hpa

-- Disjunctive contraposition: inspect the open `sorry` branch on the canvas to finish the proof!
theorem contrapositive_or (P Q R : Prop) (hor : P ∨ Q) (hpr : P → R) (hqr : Q → R) (hnr : ¬R) : False := by
  cases hor with
  | inl hp =>
    apply contrapositive hpr hnr
    exact hp
  | inr hq =>
    -- Open obligation: apply `hnr` (or `contrapositive hqr hnr`), then close `Q`!
    sorry
