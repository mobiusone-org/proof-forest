-- SPDX-License-Identifier: Apache-2.0
-- Copyright (C) 2026 MobiusOne.org and contributors

import TypeSafety.Syntax

-- Proof Forest Demo 04 (Module 2/3): Canonical Forms, Normal Forms & Progress
-- Imports `TypeSafety.Syntax` and establishes that every well-typed closed term
-- is either already a CBV value (`IsVal t`) or can take a reduction step (`∃ t', Step t t'`).

open Ty Tm IsVal Step HasType

theorem canonical_bool {v : Tm} (hv : IsVal v) (ht : HasType v Ty.bool) :
    v = tru ∨ v = fls := by
  cases hv with
  | v_tru =>
    left
    rfl
  | v_fls =>
    right
    rfl
  | v_zero => cases ht
  | v_succ _ => cases ht
  | v_I => cases ht
  | v_K0 => cases ht
  | v_K1 _ =>
    cases ht with
    | t_app hf _ => cases hf
  | v_S0 => cases ht
  | v_S1 _ =>
    cases ht with
    | t_app hf _ => cases hf
  | v_S2 _ _ =>
    cases ht with
    | t_app hf₂ _ =>
      cases hf₂ with
      | t_app hf₁ _ => cases hf₁

theorem canonical_nat {v : Tm} (hv : IsVal v) (ht : HasType v Ty.nat) :
    v = zero ∨ ∃ u : Tm, IsVal u ∧ v = succ u := by
  cases hv with
  | v_zero =>
    left
    rfl
  | v_succ hu =>
    right
    exact ⟨_, hu, rfl⟩
  | v_tru => cases ht
  | v_fls => cases ht
  | v_I => cases ht
  | v_K0 => cases ht
  | v_K1 _ =>
    cases ht with
    | t_app hf _ => cases hf
  | v_S0 => cases ht
  | v_S1 _ =>
    cases ht with
    | t_app hf _ => cases hf
  | v_S2 _ _ =>
    cases ht with
    | t_app hf₂ _ =>
      cases hf₂ with
      | t_app hf₁ _ => cases hf₁

-- Values are normal forms: no value `v` can take a small-step CBV transition
theorem val_no_step {v t' : Tm} (hv : IsVal v) : ¬ Step v t' := by
  intro hstep
  induction hv generalizing t' with
  | v_tru => cases hstep
  | v_fls => cases hstep
  | v_zero => cases hstep
  | v_succ hu ih =>
    cases hstep with
    | st_succ hs => exact ih hs
  | v_I => cases hstep
  | v_K0 => cases hstep
  | v_K1 hu ih =>
    cases hstep with
    | st_app1 hs => cases hs
    | st_app2 _ hs => exact ih hs
  | v_S0 => cases hstep
  | v_S1 hu ih =>
    cases hstep with
    | st_app1 hs => cases hs
    | st_app2 _ hs => exact ih hs
  | v_S2 hu₁ hu₂ ih₁ ih₂ =>
    cases hstep with
    | st_app1 hs =>
      cases hs with
      | st_app1 hs₀ => cases hs₀
      | st_app2 _ hs₁ => exact ih₁ hs₁
    | st_app2 _ hs₂ => exact ih₂ hs₂

-- Wright–Felleisen Progress: well-typed terms never get stuck
theorem progress {t : Tm} {τ : Ty} (ht : HasType t τ) :
    IsVal t ∨ ∃ t' : Tm, Step t t' := by
  induction ht with
  | t_tru =>
    left
    exact v_tru
  | t_fls =>
    left
    exact v_fls
  | t_zero =>
    left
    exact v_zero
  | t_I =>
    left
    exact v_I
  | t_K =>
    left
    exact v_K0
  | t_S =>
    left
    exact v_S0
  | t_succ ht₀ ih =>
    cases ih with
    | inl hv =>
      left
      exact v_succ hv
    | inr hstep =>
      right
      cases hstep with
      | intro t₀' hs => exact ⟨succ t₀', st_succ hs⟩
  | t_isZero ht₀ ih =>
    right
    cases ih with
    | inl hv =>
      cases canonical_nat hv ht₀ with
      | inl hzero =>
        rw [hzero]
        exact ⟨tru, st_isZero_zero⟩
      | inr hsucc =>
        cases hsucc with
        | intro u hu =>
          rw [hu.right]
          exact ⟨fls, st_isZero_succ hu.left⟩
    | inr hstep =>
      cases hstep with
      | intro t₀' hs => exact ⟨isZero t₀', st_isZero_arg hs⟩
  | t_ite hc ht₁ ht₂ ihc _ _ =>
    right
    cases ihc with
    | inl hvc =>
      cases canonical_bool hvc hc with
      | inl htru =>
        rw [htru]
        exact ⟨_, st_ite_tru⟩
      | inr hfls =>
        rw [hfls]
        exact ⟨_, st_ite_fls⟩
    | inr hstep =>
      cases hstep with
      | intro c' hs => exact ⟨ite c' _ _, st_ite_guard hs⟩
  | t_app hf hx ihf ihx =>
    cases ihf with
    | inr hstep_f =>
      right
      cases hstep_f with
      | intro f' hs => exact ⟨app f' _, st_app1 hs⟩
    | inl hvf =>
      cases ihx with
      | inr hstep_x =>
        right
        cases hstep_x with
        | intro x' hs => exact ⟨app _ x', st_app2 hvf hs⟩
      | inl hvx =>
        cases hvf with
        | v_tru => cases hf
        | v_fls => cases hf
        | v_zero => cases hf
        | v_succ _ => cases hf
        | v_I =>
          right
          exact ⟨_, st_I hvx⟩
        | v_K0 =>
          left
          exact v_K1 hvx
        | v_K1 hv₁ =>
          right
          exact ⟨_, st_K hv₁ hvx⟩
        | v_S0 =>
          left
          exact v_S1 hvx
        | v_S1 hv₁ =>
          left
          exact v_S2 hv₁ hvx
        | v_S2 hv₁ hv₂ =>
          right
          exact ⟨_, st_S hv₁ hv₂ hvx⟩
