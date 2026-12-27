-- SPDX-License-Identifier: Apache-2.0
-- Copyright (C) 2026 MobiusOne.org and contributors

-- Proof Forest Demo 04 (Module 1/3): Syntax, Call-by-Value Semantics & Typing Rules
-- Defines a higher-order typed combinatory + arithmetic-boolean calculus (`Ty`, `Tm`),
-- values (`IsVal`), small-step CBV reduction (`Step`), typing (`HasType`),
-- and polymorphic combinator derivations (`S K K : τ → τ`).

inductive Ty where
  | bool : Ty
  | nat  : Ty
  | fn   : Ty → Ty → Ty

inductive Tm where
  | tru    : Tm
  | fls    : Tm
  | ite    : Tm → Tm → Tm → Tm
  | zero   : Tm
  | succ   : Tm → Tm
  | isZero : Tm → Tm
  | combI  : Tm
  | combK  : Tm
  | combS  : Tm
  | app    : Tm → Tm → Tm

inductive IsVal : Tm → Prop where
  | v_tru  : IsVal Tm.tru
  | v_fls  : IsVal Tm.fls
  | v_zero : IsVal Tm.zero
  | v_succ {v : Tm} : IsVal v → IsVal (Tm.succ v)
  | v_I    : IsVal Tm.combI
  | v_K0   : IsVal Tm.combK
  | v_K1   {v : Tm} : IsVal v → IsVal (Tm.app Tm.combK v)
  | v_S0   : IsVal Tm.combS
  | v_S1   {v₁ : Tm} : IsVal v₁ → IsVal (Tm.app Tm.combS v₁)
  | v_S2   {v₁ v₂ : Tm} : IsVal v₁ → IsVal v₂ → IsVal (Tm.app (Tm.app Tm.combS v₁) v₂)

inductive Step : Tm → Tm → Prop where
  | st_ite_tru {t₁ t₂ : Tm} :
      Step (Tm.ite Tm.tru t₁ t₂) t₁
  | st_ite_fls {t₁ t₂ : Tm} :
      Step (Tm.ite Tm.fls t₁ t₂) t₂
  | st_ite_guard {c c' t₁ t₂ : Tm} :
      Step c c' → Step (Tm.ite c t₁ t₂) (Tm.ite c' t₁ t₂)
  | st_succ {t t' : Tm} :
      Step t t' → Step (Tm.succ t) (Tm.succ t')
  | st_isZero_zero :
      Step (Tm.isZero Tm.zero) Tm.tru
  | st_isZero_succ {v : Tm} :
      IsVal v → Step (Tm.isZero (Tm.succ v)) Tm.fls
  | st_isZero_arg {t t' : Tm} :
      Step t t' → Step (Tm.isZero t) (Tm.isZero t')
  | st_app1 {t₁ t₁' t₂ : Tm} :
      Step t₁ t₁' → Step (Tm.app t₁ t₂) (Tm.app t₁' t₂)
  | st_app2 {v₁ t₂ t₂' : Tm} :
      IsVal v₁ → Step t₂ t₂' → Step (Tm.app v₁ t₂) (Tm.app v₁ t₂')
  | st_I {v : Tm} :
      IsVal v → Step (Tm.app Tm.combI v) v
  | st_K {v₁ v₂ : Tm} :
      IsVal v₁ → IsVal v₂ → Step (Tm.app (Tm.app Tm.combK v₁) v₂) v₁
  | st_S {v₁ v₂ v₃ : Tm} :
      IsVal v₁ → IsVal v₂ → IsVal v₃ →
      Step (Tm.app (Tm.app (Tm.app Tm.combS v₁) v₂) v₃) (Tm.app (Tm.app v₁ v₃) (Tm.app v₂ v₃))

inductive HasType : Tm → Ty → Prop where
  | t_tru :
      HasType Tm.tru Ty.bool
  | t_fls :
      HasType Tm.fls Ty.bool
  | t_ite {c t₁ t₂ : Tm} {τ : Ty} :
      HasType c Ty.bool → HasType t₁ τ → HasType t₂ τ → HasType (Tm.ite c t₁ t₂) τ
  | t_zero :
      HasType Tm.zero Ty.nat
  | t_succ {t : Tm} :
      HasType t Ty.nat → HasType (Tm.succ t) Ty.nat
  | t_isZero {t : Tm} :
      HasType t Ty.nat → HasType (Tm.isZero t) Ty.bool
  | t_I {α : Ty} :
      HasType Tm.combI (Ty.fn α α)
  | t_K {α β : Ty} :
      HasType Tm.combK (Ty.fn α (Ty.fn β α))
  | t_S {α β γ : Ty} :
      HasType Tm.combS (Ty.fn (Ty.fn α (Ty.fn β γ)) (Ty.fn (Ty.fn α β) (Ty.fn α γ)))
  | t_app {f x : Tm} {α β : Ty} :
      HasType f (Ty.fn α β) → HasType x α → HasType (Tm.app f x) β

open Ty Tm IsVal Step HasType

-- Polymorphic typing derivation of `S K K : τ → τ` (instantiating hidden type `β := τ → τ`)
theorem skk_identity_typed (τ : Ty) :
    HasType (app (app combS combK) combK) (fn τ τ) := by
  apply t_app (α := fn τ (fn τ τ))
  · apply t_app (α := fn τ (fn (fn τ τ) τ))
    · exact t_S
    · exact t_K
  · exact t_K

-- Operational trace witnessing `(S K K) v ⟶ (K v) (K v) ⟶ v` for any CBV value `v`
theorem skk_reduces_to_val {v : Tm} (hv : IsVal v) :
    ∃ mid : Tm, Step (app (app (app combS combK) combK) v) mid ∧ Step mid v := by
  apply Exists.intro
  constructor
  · apply st_S
    · exact v_K0
    · exact v_K0
    · exact hv
  · apply st_K
    · exact hv
    · apply v_K1
      exact hv
