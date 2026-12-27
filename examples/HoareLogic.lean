-- SPDX-License-Identifier: Apache-2.0
-- Copyright (C) 2026 MobiusOne.org and contributors

-- Proof Forest Demo 02: Hoare Logic, Soundness & Loop Invariants
-- Big-step operational semantics for an imperative language (IMP), kernel-verified
-- soundness of Hoare inference rules, and syntax-directed program correctness trees
-- whose arithmetic Verification Conditions (VCs) are discharged by `omega`.

structure Store where
  x : Nat
  y : Nat
  z : Nat

inductive Com where
  | skip      : Com
  | assign    : (Store → Store) → Com
  | seq       : Com → Com → Com
  | ite       : (Store → Bool) → Com → Com → Com
  | whileLoop : (Store → Bool) → Com → Com

inductive BigStep : Com → Store → Store → Prop where
  | skip {s : Store} :
      BigStep Com.skip s s
  | assign {f : Store → Store} {s : Store} :
      BigStep (Com.assign f) s (f s)
  | seq {c₁ c₂ : Com} {s₁ s₂ s₃ : Store} :
      BigStep c₁ s₁ s₂ →
      BigStep c₂ s₂ s₃ →
      BigStep (Com.seq c₁ c₂) s₁ s₃
  | ite_true {b : Store → Bool} {c₁ c₂ : Com} {s s' : Store} :
      b s = true →
      BigStep c₁ s s' →
      BigStep (Com.ite b c₁ c₂) s s'
  | ite_false {b : Store → Bool} {c₁ c₂ : Com} {s s' : Store} :
      b s = false →
      BigStep c₂ s s' →
      BigStep (Com.ite b c₁ c₂) s s'
  | while_false {b : Store → Bool} {body : Com} {s : Store} :
      b s = false →
      BigStep (Com.whileLoop b body) s s
  | while_true {b : Store → Bool} {body : Com} {s₁ s₂ s₃ : Store} :
      b s₁ = true →
      BigStep body s₁ s₂ →
      BigStep (Com.whileLoop b body) s₂ s₃ →
      BigStep (Com.whileLoop b body) s₁ s₃

structure Hoare (P : Store → Prop) (c : Com) (Q : Store → Prop) : Prop where
  holds : ∀ s s' : Store, BigStep c s s' → P s → Q s'

theorem hoare_assign {P Q : Store → Prop} {f : Store → Store}
    (hvc : ∀ s : Store, P s → Q (f s)) :
    Hoare P (Com.assign f) Q := by
  constructor
  intro s s' hexec hP
  cases hexec
  exact hvc s hP

theorem hoare_seq (R : Store → Prop) {P Q : Store → Prop} {c₁ c₂ : Com}
    (h₁ : Hoare P c₁ R) (h₂ : Hoare R c₂ Q) :
    Hoare P (Com.seq c₁ c₂) Q := by
  constructor
  intro s₁ s₃ hexec hP
  cases hexec with
  | @seq _ _ _ s₂ _ hstep₁ hstep₂ =>
    have hR : R s₂ := by
      exact h₁.holds s₁ s₂ hstep₁ hP
    exact h₂.holds s₂ s₃ hstep₂ hR

theorem hoare_conseq {P P' Q Q' : Store → Prop} {c : Com}
    (hcmd : Hoare P' c Q') (hpre : ∀ s, P s → P' s) (hpost : ∀ s, Q' s → Q s) :
    Hoare P c Q := by
  constructor
  intro s s' hexec hP
  apply hpost
  apply hcmd.holds s s' hexec
  apply hpre
  exact hP

theorem hoare_if {P Q : Store → Prop} {b : Store → Bool} {c₁ c₂ : Com}
    (hthen : Hoare (fun s => P s ∧ b s = true) c₁ Q)
    (helse : Hoare (fun s => P s ∧ b s = false) c₂ Q) :
    Hoare P (Com.ite b c₁ c₂) Q := by
  constructor
  intro s s' hexec hP
  cases hexec with
  | ite_true hb hstep =>
    exact hthen.holds s s' hstep ⟨hP, hb⟩
  | ite_false hb hstep =>
    exact helse.holds s s' hstep ⟨hP, hb⟩

theorem while_invariant_aux {I : Store → Prop} {b : Store → Bool} {body : Com}
    (hbody : Hoare (fun s => I s ∧ b s = true) body I)
    {cw : Com} {s s' : Store} (hexec : BigStep cw s s')
    (hcw : cw = Com.whileLoop b body) (hI : I s) :
    I s' ∧ b s' = false := by
  induction hexec with
  | skip => cases hcw
  | assign => cases hcw
  | seq _ _ _ _ => cases hcw
  | ite_true _ _ _ => cases hcw
  | ite_false _ _ _ => cases hcw
  | while_false hcond =>
    cases hcw
    constructor
    · exact hI
    · exact hcond
  | while_true hcond hstep hrest ih_body ih_rest =>
    cases hcw
    apply ih_rest rfl
    apply hbody.holds _ _ hstep
    constructor
    · exact hI
    · exact hcond

theorem hoare_while {I : Store → Prop} {b : Store → Bool} {body : Com}
    (hbody : Hoare (fun s => I s ∧ b s = true) body I) :
    Hoare I (Com.whileLoop b body) (fun s => I s ∧ b s = false) := by
  constructor
  intro s s' hexec hI
  exact while_invariant_aux hbody hexec rfl hI

-- Concrete Program 1: Conditional maximum `if y ≤ x then z := x else z := y`
def progMax : Com :=
  Com.ite (fun s => decide (s.y ≤ s.x))
    (Com.assign (fun s => { s with z := s.x }))
    (Com.assign (fun s => { s with z := s.y }))

theorem verified_prog_max :
    Hoare (fun _ => True) progMax (fun s => s.x ≤ s.z ∧ s.y ≤ s.z) := by
  unfold progMax
  apply hoare_if
  · apply hoare_assign
    intro s hpre
    cases s with
    | mk x y z =>
      cases hpre with
      | intro _ hcond =>
        simp at hcond ⊢
        omega
  · apply hoare_assign
    intro s hpre
    cases s with
    | mk x y z =>
      cases hpre with
      | intro _ hcond =>
        simp at hcond ⊢
        omega

-- Concrete Program 2: Loop `while 0 < x do (y := y + 1; x := x - 1)` preserving `x + y = n`
def progTransfer : Com :=
  Com.whileLoop (fun s => decide (0 < s.x))
    (Com.seq
      (Com.assign (fun s => { s with y := s.y + 1 }))
      (Com.assign (fun s => { s with x := s.x - 1 })))

theorem verified_loop_transfer (n : Nat) :
    Hoare (fun s => s.x + s.y = n) progTransfer (fun s => s.y = n ∧ s.x = 0) := by
  unfold progTransfer
  apply hoare_conseq
  · apply hoare_while (I := fun s => s.x + s.y = n)
    apply hoare_seq (fun s => s.x + s.y = n + 1 ∧ 0 < s.x)
    · apply hoare_assign
      intro s hinv
      cases s with
      | mk x y z =>
        cases hinv with
        | intro hsum hpos =>
          simp at hsum hpos ⊢
          omega
    · apply hoare_assign
      intro s hmid
      cases s with
      | mk x y z =>
        simp at hmid ⊢
        omega
  · intro s hinit
    exact hinit
  · intro s hexit
    cases hexit with
    | intro hsum hzero =>
      simp at hzero
      omega
