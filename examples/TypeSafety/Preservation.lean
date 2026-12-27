-- SPDX-License-Identifier: Apache-2.0
-- Copyright (C) 2026 MobiusOne.org and contributors

import TypeSafety.Syntax
import TypeSafety.Progress

-- Proof Forest Demo 04 (Module 3/3): Subject Reduction & Milner Type Soundness
-- Imports `TypeSafety.Syntax` and `TypeSafety.Progress` to prove single-step and
-- multi-step Type Preservation, culminating in Milner's Type Soundness frontier.

open Ty Tm IsVal Step HasType

-- Subject Reduction (Type Preservation): CBV reduction preserves types across all 12 rules
theorem preservation {t t' : Tm} {τ : Ty} (hstep : Step t t') (ht : HasType t τ) :
    HasType t' τ := by
  induction hstep generalizing τ with
  | st_ite_tru =>
    cases ht with
    | t_ite _ ht₁ _ => exact ht₁
  | st_ite_fls =>
    cases ht with
    | t_ite _ _ ht₂ => exact ht₂
  | st_ite_guard hs ih =>
    cases ht with
    | t_ite hc ht₁ ht₂ =>
      apply t_ite
      · exact ih hc
      · exact ht₁
      · exact ht₂
  | st_succ hs ih =>
    cases ht with
    | t_succ ht₀ =>
      apply t_succ
      exact ih ht₀
  | st_isZero_zero =>
    cases ht with
    | t_isZero _ => exact t_tru
  | st_isZero_succ _ =>
    cases ht with
    | t_isZero _ => exact t_fls
  | st_isZero_arg hs ih =>
    cases ht with
    | t_isZero ht₀ =>
      apply t_isZero
      exact ih ht₀
  | st_app1 hs ih =>
    cases ht with
    | t_app hf hx =>
      apply t_app
      · exact ih hf
      · exact hx
  | st_app2 _ hs ih =>
    cases ht with
    | t_app hf hx =>
      apply t_app
      · exact hf
      · exact ih hx
  | st_I _ =>
    cases ht with
    | t_app hf hx =>
      cases hf
      exact hx
  | st_K _ _ =>
    cases ht with
    | t_app hf₂ hx₂ =>
      cases hf₂ with
      | t_app hf₁ hx₁ =>
        cases hf₁
        exact hx₁
  | st_S _ _ _ =>
    cases ht with
    | t_app hf₃ hx₃ =>
      cases hf₃ with
      | t_app hf₂ hx₂ =>
        cases hf₂ with
        | t_app hf₁ hx₁ =>
          cases hf₁
          apply t_app
          · apply t_app
            · exact hx₁
            · exact hx₃
          · apply t_app
            · exact hx₂
            · exact hx₃

-- Reflexive-transitive multi-step reduction relation `t ⟶* t'`
inductive Steps : Tm → Tm → Prop where
  | refl (t : Tm) : Steps t t
  | head {t₁ t₂ t₃ : Tm} : Step t₁ t₂ → Steps t₂ t₃ → Steps t₁ t₃

theorem steps_preservation {t t' : Tm} {τ : Ty} (hsteps : Steps t t') (ht : HasType t τ) :
    HasType t' τ := by
  induction hsteps with
  | refl =>
    exact ht
  | head hstep _ ih =>
    apply ih
    exact preservation hstep ht

-- Milner's Type Soundness Step: after `t₀ ⟶ t`, the resulting term `t` is never stuck!
theorem type_safety_step {t₀ t : Tm} {τ : Ty} (ht₀ : HasType t₀ τ) (hstep : Step t₀ t) :
    IsVal t ∨ ∃ t' : Tm, Step t t' := by
  have ht : HasType t τ := by
    exact preservation hstep ht₀
  -- Open frontier: apply `progress` imported from `TypeSafety.Progress` (then `exact ht`)!
  sorry
