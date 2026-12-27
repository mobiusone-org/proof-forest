-- SPDX-License-Identifier: Apache-2.0
-- Copyright (C) 2026 MobiusOne.org and contributors

-- Proof Forest Demo 05: Large-Scale Verification & Rendering Benchmark (~1,650+ Nodes)
-- Kernel-verified formal verification certificates combining:
--   1. Haken's Pigeonhole Principle (PHP_3^2, PHP_4^3 ternary cut-free fan & polynomial `have`-cut reduction)
--   2. Knuth's 0–1 Principle on an optimal 4-wire sorting network (Shannon BDD expansion)
--   3. Carry-Lookahead vs. Ripple-Carry Adder, Carry-Save Compressor, Gray & Hamming SEC BDDs
--   4. Divide-and-conquer symbolic pipeline transition invariants
-- Tip: Open `METRICS` (bottom-left), press `F` (Fit All) for LOD-0, and pan/zoom at 60–120 FPS!

-- ─── Section 1: Pigeonhole Principle Proof Complexity ─────────────────────

inductive InHole2 (h₀ h₁ : Prop) : Prop where
  | hole0 : h₀ → InHole2 h₀ h₁
  | hole1 : h₁ → InHole2 h₀ h₁

inductive InHole3 (h₀ h₁ h₂ : Prop) : Prop where
  | hole0 : h₀ → InHole3 h₀ h₁ h₂
  | hole1 : h₁ → InHole3 h₀ h₁ h₂
  | hole2 : h₂ → InHole3 h₀ h₁ h₂

inductive PigeonCollision (occ : Nat → Nat → Prop) : Prop where
  | shared (p₁ p₂ hole : Nat) : occ p₁ hole → occ p₂ hole → PigeonCollision occ

theorem php_3_2_cut_free (occ : Nat → Nat → Prop)
    (p₀ : InHole2 (occ 0 0) (occ 0 1))
    (p₁ : InHole2 (occ 1 0) (occ 1 1))
    (p₂ : InHole2 (occ 2 0) (occ 2 1)) :
    PigeonCollision occ := by
  cases p₀ with
  | hole0 h_0_0 =>
    cases p₁ with
    | hole0 h_1_0 =>
      apply PigeonCollision.shared 0 1 0
      · exact h_0_0
      · exact h_1_0
    | hole1 h_1_1 =>
      cases p₂ with
      | hole0 h_2_0 =>
        apply PigeonCollision.shared 0 2 0
        · exact h_0_0
        · exact h_2_0
      | hole1 h_2_1 =>
        apply PigeonCollision.shared 1 2 1
        · exact h_1_1
        · exact h_2_1
  | hole1 h_0_1 =>
    cases p₁ with
    | hole0 h_1_0 =>
      cases p₂ with
      | hole0 h_2_0 =>
        apply PigeonCollision.shared 1 2 0
        · exact h_1_0
        · exact h_2_0
      | hole1 h_2_1 =>
        apply PigeonCollision.shared 0 2 1
        · exact h_0_1
        · exact h_2_1
    | hole1 h_1_1 =>
      apply PigeonCollision.shared 0 1 1
      · exact h_0_1
      · exact h_1_1

theorem php_4_3_cut_free (occ : Nat → Nat → Prop)
    (p₀ : InHole3 (occ 0 0) (occ 0 1) (occ 0 2))
    (p₁ : InHole3 (occ 1 0) (occ 1 1) (occ 1 2))
    (p₂ : InHole3 (occ 2 0) (occ 2 1) (occ 2 2))
    (p₃ : InHole3 (occ 3 0) (occ 3 1) (occ 3 2)) :
    PigeonCollision occ := by
  cases p₀ with
  | hole0 h_0_0 =>
    cases p₁ with
    | hole0 h_1_0 =>
      apply PigeonCollision.shared 0 1 0
      · exact h_0_0
      · exact h_1_0
    | hole1 h_1_1 =>
      cases p₂ with
      | hole0 h_2_0 =>
        apply PigeonCollision.shared 0 2 0
        · exact h_0_0
        · exact h_2_0
      | hole1 h_2_1 =>
        apply PigeonCollision.shared 1 2 1
        · exact h_1_1
        · exact h_2_1
      | hole2 h_2_2 =>
        cases p₃ with
        | hole0 h_3_0 =>
          apply PigeonCollision.shared 0 3 0
          · exact h_0_0
          · exact h_3_0
        | hole1 h_3_1 =>
          apply PigeonCollision.shared 1 3 1
          · exact h_1_1
          · exact h_3_1
        | hole2 h_3_2 =>
          apply PigeonCollision.shared 2 3 2
          · exact h_2_2
          · exact h_3_2
    | hole2 h_1_2 =>
      cases p₂ with
      | hole0 h_2_0 =>
        apply PigeonCollision.shared 0 2 0
        · exact h_0_0
        · exact h_2_0
      | hole1 h_2_1 =>
        cases p₃ with
        | hole0 h_3_0 =>
          apply PigeonCollision.shared 0 3 0
          · exact h_0_0
          · exact h_3_0
        | hole1 h_3_1 =>
          apply PigeonCollision.shared 2 3 1
          · exact h_2_1
          · exact h_3_1
        | hole2 h_3_2 =>
          apply PigeonCollision.shared 1 3 2
          · exact h_1_2
          · exact h_3_2
      | hole2 h_2_2 =>
        apply PigeonCollision.shared 1 2 2
        · exact h_1_2
        · exact h_2_2
  | hole1 h_0_1 =>
    cases p₁ with
    | hole0 h_1_0 =>
      cases p₂ with
      | hole0 h_2_0 =>
        apply PigeonCollision.shared 1 2 0
        · exact h_1_0
        · exact h_2_0
      | hole1 h_2_1 =>
        apply PigeonCollision.shared 0 2 1
        · exact h_0_1
        · exact h_2_1
      | hole2 h_2_2 =>
        cases p₃ with
        | hole0 h_3_0 =>
          apply PigeonCollision.shared 1 3 0
          · exact h_1_0
          · exact h_3_0
        | hole1 h_3_1 =>
          apply PigeonCollision.shared 0 3 1
          · exact h_0_1
          · exact h_3_1
        | hole2 h_3_2 =>
          apply PigeonCollision.shared 2 3 2
          · exact h_2_2
          · exact h_3_2
    | hole1 h_1_1 =>
      apply PigeonCollision.shared 0 1 1
      · exact h_0_1
      · exact h_1_1
    | hole2 h_1_2 =>
      cases p₂ with
      | hole0 h_2_0 =>
        cases p₃ with
        | hole0 h_3_0 =>
          apply PigeonCollision.shared 2 3 0
          · exact h_2_0
          · exact h_3_0
        | hole1 h_3_1 =>
          apply PigeonCollision.shared 0 3 1
          · exact h_0_1
          · exact h_3_1
        | hole2 h_3_2 =>
          apply PigeonCollision.shared 1 3 2
          · exact h_1_2
          · exact h_3_2
      | hole1 h_2_1 =>
        apply PigeonCollision.shared 0 2 1
        · exact h_0_1
        · exact h_2_1
      | hole2 h_2_2 =>
        apply PigeonCollision.shared 1 2 2
        · exact h_1_2
        · exact h_2_2
  | hole2 h_0_2 =>
    cases p₁ with
    | hole0 h_1_0 =>
      cases p₂ with
      | hole0 h_2_0 =>
        apply PigeonCollision.shared 1 2 0
        · exact h_1_0
        · exact h_2_0
      | hole1 h_2_1 =>
        cases p₃ with
        | hole0 h_3_0 =>
          apply PigeonCollision.shared 1 3 0
          · exact h_1_0
          · exact h_3_0
        | hole1 h_3_1 =>
          apply PigeonCollision.shared 2 3 1
          · exact h_2_1
          · exact h_3_1
        | hole2 h_3_2 =>
          apply PigeonCollision.shared 0 3 2
          · exact h_0_2
          · exact h_3_2
      | hole2 h_2_2 =>
        apply PigeonCollision.shared 0 2 2
        · exact h_0_2
        · exact h_2_2
    | hole1 h_1_1 =>
      cases p₂ with
      | hole0 h_2_0 =>
        cases p₃ with
        | hole0 h_3_0 =>
          apply PigeonCollision.shared 2 3 0
          · exact h_2_0
          · exact h_3_0
        | hole1 h_3_1 =>
          apply PigeonCollision.shared 1 3 1
          · exact h_1_1
          · exact h_3_1
        | hole2 h_3_2 =>
          apply PigeonCollision.shared 0 3 2
          · exact h_0_2
          · exact h_3_2
      | hole1 h_2_1 =>
        apply PigeonCollision.shared 1 2 1
        · exact h_1_1
        · exact h_2_1
      | hole2 h_2_2 =>
        apply PigeonCollision.shared 0 2 2
        · exact h_0_2
        · exact h_2_2
    | hole2 h_1_2 =>
      apply PigeonCollision.shared 0 1 2
      · exact h_0_2
      · exact h_1_2

-- Polynomial `have`-cut reduction: eliminates Pigeon 3's hole to invoke `php_3_2_cut_free`
theorem php_4_3_via_cut (occ : Nat → Nat → Prop)
    (p₀ : InHole3 (occ 0 0) (occ 0 1) (occ 0 2))
    (p₁ : InHole3 (occ 1 0) (occ 1 1) (occ 1 2))
    (p₂ : InHole3 (occ 2 0) (occ 2 1) (occ 2 2))
    (p₃ : InHole3 (occ 3 0) (occ 3 1) (occ 3 2)) :
    PigeonCollision occ := by
  cases p₃ with
  | hole0 h_3_0 =>
    have r0 : PigeonCollision occ ∨ InHole2 (occ 0 1) (occ 0 2) := by
      cases p₀ with
      | hole0 h_0_0 =>
        left
        exact PigeonCollision.shared 0 3 0 h_0_0 h_3_0
      | hole1 h_0_1 =>
        right
        exact InHole2.hole0 h_0_1
      | hole2 h_0_2 =>
        right
        exact InHole2.hole1 h_0_2
    cases r0 with
    | inl hcol => exact hcol
    | inr q0 =>
      have r1 : PigeonCollision occ ∨ InHole2 (occ 1 1) (occ 1 2) := by
        cases p₁ with
        | hole0 h_1_0 =>
          left
          exact PigeonCollision.shared 1 3 0 h_1_0 h_3_0
        | hole1 h_1_1 =>
          right
          exact InHole2.hole0 h_1_1
        | hole2 h_1_2 =>
          right
          exact InHole2.hole1 h_1_2
      cases r1 with
      | inl hcol => exact hcol
      | inr q1 =>
        have r2 : PigeonCollision occ ∨ InHole2 (occ 2 1) (occ 2 2) := by
          cases p₂ with
          | hole0 h_2_0 =>
            left
            exact PigeonCollision.shared 2 3 0 h_2_0 h_3_0
          | hole1 h_2_1 =>
            right
            exact InHole2.hole0 h_2_1
          | hole2 h_2_2 =>
            right
            exact InHole2.hole1 h_2_2
        cases r2 with
        | inl hcol => exact hcol
        | inr q2 =>
          have h_reduced : PigeonCollision (fun i k => if k = 0 then occ i 1 else occ i 2) := by
            exact php_3_2_cut_free (fun i k => if k = 0 then occ i 1 else occ i 2) q0 q1 q2
          cases h_reduced with
          | shared i j k hik hjk =>
            cases k with
            | zero => exact PigeonCollision.shared i j 1 hik hjk
            | succ k' => exact PigeonCollision.shared i j 2 hik hjk
  | hole1 h_3_1 =>
    have r0 : PigeonCollision occ ∨ InHole2 (occ 0 0) (occ 0 2) := by
      cases p₀ with
      | hole0 h_0_0 =>
        right
        exact InHole2.hole0 h_0_0
      | hole1 h_0_1 =>
        left
        exact PigeonCollision.shared 0 3 1 h_0_1 h_3_1
      | hole2 h_0_2 =>
        right
        exact InHole2.hole1 h_0_2
    cases r0 with
    | inl hcol => exact hcol
    | inr q0 =>
      have r1 : PigeonCollision occ ∨ InHole2 (occ 1 0) (occ 1 2) := by
        cases p₁ with
        | hole0 h_1_0 =>
          right
          exact InHole2.hole0 h_1_0
        | hole1 h_1_1 =>
          left
          exact PigeonCollision.shared 1 3 1 h_1_1 h_3_1
        | hole2 h_1_2 =>
          right
          exact InHole2.hole1 h_1_2
      cases r1 with
      | inl hcol => exact hcol
      | inr q1 =>
        have r2 : PigeonCollision occ ∨ InHole2 (occ 2 0) (occ 2 2) := by
          cases p₂ with
          | hole0 h_2_0 =>
            right
            exact InHole2.hole0 h_2_0
          | hole1 h_2_1 =>
            left
            exact PigeonCollision.shared 2 3 1 h_2_1 h_3_1
          | hole2 h_2_2 =>
            right
            exact InHole2.hole1 h_2_2
        cases r2 with
        | inl hcol => exact hcol
        | inr q2 =>
          have h_reduced : PigeonCollision (fun i k => if k = 0 then occ i 0 else occ i 2) := by
            exact php_3_2_cut_free (fun i k => if k = 0 then occ i 0 else occ i 2) q0 q1 q2
          cases h_reduced with
          | shared i j k hik hjk =>
            cases k with
            | zero => exact PigeonCollision.shared i j 0 hik hjk
            | succ k' => exact PigeonCollision.shared i j 2 hik hjk
  | hole2 h_3_2 =>
    have r0 : PigeonCollision occ ∨ InHole2 (occ 0 0) (occ 0 1) := by
      cases p₀ with
      | hole0 h_0_0 =>
        right
        exact InHole2.hole0 h_0_0
      | hole1 h_0_1 =>
        right
        exact InHole2.hole1 h_0_1
      | hole2 h_0_2 =>
        left
        exact PigeonCollision.shared 0 3 2 h_0_2 h_3_2
    cases r0 with
    | inl hcol => exact hcol
    | inr q0 =>
      have r1 : PigeonCollision occ ∨ InHole2 (occ 1 0) (occ 1 1) := by
        cases p₁ with
        | hole0 h_1_0 =>
          right
          exact InHole2.hole0 h_1_0
        | hole1 h_1_1 =>
          right
          exact InHole2.hole1 h_1_1
        | hole2 h_1_2 =>
          left
          exact PigeonCollision.shared 1 3 2 h_1_2 h_3_2
      cases r1 with
      | inl hcol => exact hcol
      | inr q1 =>
        have r2 : PigeonCollision occ ∨ InHole2 (occ 2 0) (occ 2 1) := by
          cases p₂ with
          | hole0 h_2_0 =>
            right
            exact InHole2.hole0 h_2_0
          | hole1 h_2_1 =>
            right
            exact InHole2.hole1 h_2_1
          | hole2 h_2_2 =>
            left
            exact PigeonCollision.shared 2 3 2 h_2_2 h_3_2
        cases r2 with
        | inl hcol => exact hcol
        | inr q2 =>
          have h_reduced : PigeonCollision (fun i k => if k = 0 then occ i 0 else occ i 1) := by
            exact php_3_2_cut_free (fun i k => if k = 0 then occ i 0 else occ i 1) q0 q1 q2
          cases h_reduced with
          | shared i j k hik hjk =>
            cases k with
            | zero => exact PigeonCollision.shared i j 0 hik hjk
            | succ k' => exact PigeonCollision.shared i j 1 hik hjk

-- ─── Section 2: Optimal 4-Wire Sorting Network (Knuth 0–1 Principle) ──────

structure Wire4 where
  w₀ : Bool
  w₁ : Bool
  w₂ : Bool
  w₃ : Bool

def sort4 (x₀ x₁ x₂ x₃ : Bool) : Wire4 :=
  let a₀ := x₀ && x₁
  let a₁ := x₀ || x₁
  let a₂ := x₂ && x₃
  let a₃ := x₂ || x₃
  let b₀ := a₀ && a₂
  let b₂ := a₀ || a₂
  let b₁ := a₁ && a₃
  let b₃ := a₁ || a₃
  { w₀ := b₀, w₁ := b₁ && b₂, w₂ := b₁ || b₂, w₃ := b₃ }

def BoolLe (a b : Bool) : Prop := (a = false) ∨ (b = true)

def SortedWire4 (q : Wire4) : Prop :=
  BoolLe q.w₀ q.w₁ ∧ BoolLe q.w₁ q.w₂ ∧ BoolLe q.w₂ q.w₃

def popCount4 (x₀ x₁ x₂ x₃ : Bool) : Nat :=
  (if x₀ then 1 else 0) + (if x₁ then 1 else 0) + (if x₂ then 1 else 0) + (if x₃ then 1 else 0)

theorem sort4_sorted_01 (x₀ x₁ x₂ x₃ : Bool) : SortedWire4 (sort4 x₀ x₁ x₂ x₃) := by
  cases x₀ with
  | false =>
    cases x₁ with
    | false =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          constructor
          · left
            rfl
          · constructor
            · left
              rfl
            · left
              rfl
        | true =>
          constructor
          · left
            rfl
          · constructor
            · left
              rfl
            · left
              rfl
      | true =>
        cases x₃ with
        | false =>
          constructor
          · left
            rfl
          · constructor
            · left
              rfl
            · left
              rfl
        | true =>
          constructor
          · left
            rfl
          · constructor
            · left
              rfl
            · right
              rfl
    | true =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          constructor
          · left
            rfl
          · constructor
            · left
              rfl
            · left
              rfl
        | true =>
          constructor
          · left
            rfl
          · constructor
            · left
              rfl
            · right
              rfl
      | true =>
        cases x₃ with
        | false =>
          constructor
          · left
            rfl
          · constructor
            · left
              rfl
            · right
              rfl
        | true =>
          constructor
          · left
            rfl
          · constructor
            · right
              rfl
            · right
              rfl
  | true =>
    cases x₁ with
    | false =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          constructor
          · left
            rfl
          · constructor
            · left
              rfl
            · left
              rfl
        | true =>
          constructor
          · left
            rfl
          · constructor
            · left
              rfl
            · right
              rfl
      | true =>
        cases x₃ with
        | false =>
          constructor
          · left
            rfl
          · constructor
            · left
              rfl
            · right
              rfl
        | true =>
          constructor
          · left
            rfl
          · constructor
            · right
              rfl
            · right
              rfl
    | true =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          constructor
          · left
            rfl
          · constructor
            · left
              rfl
            · right
              rfl
        | true =>
          constructor
          · left
            rfl
          · constructor
            · right
              rfl
            · right
              rfl
      | true =>
        cases x₃ with
        | false =>
          constructor
          · left
            rfl
          · constructor
            · right
              rfl
            · right
              rfl
        | true =>
          constructor
          · right
            rfl
          · constructor
            · right
              rfl
            · right
              rfl

theorem sort4_idempotent_01 (x₀ x₁ x₂ x₃ : Bool) :
    let q := sort4 x₀ x₁ x₂ x₃
    sort4 q.w₀ q.w₁ q.w₂ q.w₃ = q := by
  cases x₀ with
  | false =>
    cases x₁ with
    | false =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
    | true =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
  | true =>
    cases x₁ with
    | false =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
    | true =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl

theorem sort4_popcount_preserved (x₀ x₁ x₂ x₃ : Bool) :
    let q := sort4 x₀ x₁ x₂ x₃
    popCount4 q.w₀ q.w₁ q.w₂ q.w₃ = popCount4 x₀ x₁ x₂ x₃ := by
  cases x₀ with
  | false =>
    cases x₁ with
    | false =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
    | true =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
  | true =>
    cases x₁ with
    | false =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
    | true =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases x₃ with
        | false =>
          rfl
        | true =>
          rfl

-- ─── Section 3: Hardware Datapath Shannon BDD Equivalence Suite ───────────

def faSum (a b cin : Bool) : Bool := xor (xor a b) cin
def faCarry (a b cin : Bool) : Bool := (a && b) || ((xor a b) && cin)

def rcaCarry3 (a₀ b₀ a₁ b₁ a₂ b₂ cin : Bool) : Bool :=
  let c₁ := faCarry a₀ b₀ cin
  let c₂ := faCarry a₁ b₁ c₁
  faCarry a₂ b₂ c₂

def claCarry3 (a₀ b₀ a₁ b₁ a₂ b₂ cin : Bool) : Bool :=
  let p₀ := xor a₀ b₀; let g₀ := a₀ && b₀
  let p₁ := xor a₁ b₁; let g₁ := a₁ && b₁
  let p₂ := xor a₂ b₂; let g₂ := a₂ && b₂
  g₂ || (p₂ && g₁) || (p₂ && p₁ && g₀) || (p₂ && p₁ && p₀ && cin)

theorem cla2_eq_rca2 (a₀ b₀ a₁ b₁ cin : Bool) :
    let p₀ := xor a₀ b₀; let g₀ := a₀ && b₀
    let p₁ := xor a₁ b₁; let g₁ := a₁ && b₁
    (g₁ || (p₁ && g₀) || (p₁ && p₀ && cin)) = faCarry a₁ b₁ (faCarry a₀ b₀ cin) := by
  cases a₀ with
  | false =>
    cases b₀ with
    | false =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
      | true =>
        cases b₁ with
        | false =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
    | true =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
      | true =>
        cases b₁ with
        | false =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
  | true =>
    cases b₀ with
    | false =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
      | true =>
        cases b₁ with
        | false =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
    | true =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
      | true =>
        cases b₁ with
        | false =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases cin with
          | false =>
            rfl
          | true =>
            rfl

theorem cla3_eq_rca3_zero (a₀ b₀ a₁ b₁ a₂ b₂ : Bool) :
    claCarry3 a₀ b₀ a₁ b₁ a₂ b₂ false = rcaCarry3 a₀ b₀ a₁ b₁ a₂ b₂ false := by
  cases a₀ with
  | false =>
    cases b₀ with
    | false =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
    | true =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
  | true =>
    cases b₀ with
    | false =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
    | true =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl

theorem cla3_eq_rca3_one (a₀ b₀ a₁ b₁ a₂ b₂ : Bool) :
    claCarry3 a₀ b₀ a₁ b₁ a₂ b₂ true = rcaCarry3 a₀ b₀ a₁ b₁ a₂ b₂ true := by
  cases a₀ with
  | false =>
    cases b₀ with
    | false =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
    | true =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
  | true =>
    cases b₀ with
    | false =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
    | true =>
      cases a₁ with
      | false =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases b₁ with
        | false =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases a₂ with
          | false =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases b₂ with
            | false =>
              rfl
            | true =>
              rfl

theorem csa_3to2_compressor_bdd (x₀ x₁ y₀ y₁ z₀ z₁ : Bool) :
    let s₀ := faSum x₀ y₀ z₀; let c₁ := faCarry x₀ y₀ z₀
    let s₁ := faSum x₁ y₁ z₁
    let csaOut₁ := faSum s₁ c₁ false
    let xy₀ := faSum x₀ y₀ false; let xyc₁ := faCarry x₀ y₀ false
    let xy₁ := faSum x₁ y₁ xyc₁
    let rcac₁ := faCarry xy₀ z₀ false
    let rcaOut₁ := faSum xy₁ z₁ rcac₁
    (s₀, csaOut₁) = (faSum xy₀ z₀ false, rcaOut₁) := by
  cases x₀ with
  | false =>
    cases x₁ with
    | false =>
      cases y₀ with
      | false =>
        cases y₁ with
        | false =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases y₁ with
        | false =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
    | true =>
      cases y₀ with
      | false =>
        cases y₁ with
        | false =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases y₁ with
        | false =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
  | true =>
    cases x₁ with
    | false =>
      cases y₀ with
      | false =>
        cases y₁ with
        | false =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases y₁ with
        | false =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
    | true =>
      cases y₀ with
      | false =>
        cases y₁ with
        | false =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases y₁ with
        | false =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases z₀ with
          | false =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases z₁ with
            | false =>
              rfl
            | true =>
              rfl

def grayEncode5 (b₀ b₁ b₂ b₃ b₄ : Bool) : Bool × Bool × Bool × Bool × Bool :=
  (b₄, xor b₄ b₃, xor b₃ b₂, xor b₂ b₁, xor b₁ b₀)

def grayDecode5 (g : Bool × Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool × Bool :=
  let b₄ := g.1
  let b₃ := xor b₄ g.2.1
  let b₂ := xor b₃ g.2.2.1
  let b₁ := xor b₂ g.2.2.2.1
  let b₀ := xor b₁ g.2.2.2.2
  (b₀, b₁, b₂, b₃, b₄)

theorem gray5_roundtrip_bdd (b₀ b₁ b₂ b₃ b₄ : Bool) :
    grayDecode5 (grayEncode5 b₀ b₁ b₂ b₃ b₄) = (b₀, b₁, b₂, b₃, b₄) := by
  cases b₀ with
  | false =>
    cases b₁ with
    | false =>
      cases b₂ with
      | false =>
        cases b₃ with
        | false =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
      | true =>
        cases b₃ with
        | false =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
    | true =>
      cases b₂ with
      | false =>
        cases b₃ with
        | false =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
      | true =>
        cases b₃ with
        | false =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
  | true =>
    cases b₁ with
    | false =>
      cases b₂ with
      | false =>
        cases b₃ with
        | false =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
      | true =>
        cases b₃ with
        | false =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
    | true =>
      cases b₂ with
      | false =>
        cases b₃ with
        | false =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
      | true =>
        cases b₃ with
        | false =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl
        | true =>
          cases b₄ with
          | false =>
            rfl
          | true =>
            rfl

def hammingCheck (d₀ d₁ d₂ d₃ : Bool) : Bool × Bool × Bool :=
  (xor (xor d₀ d₁) d₃, xor (xor d₀ d₂) d₃, xor (xor d₁ d₂) d₃)

theorem hamming74_zero_syndrome (d₀ d₁ d₂ d₃ : Bool) :
    let p := hammingCheck d₀ d₁ d₂ d₃
    (xor p.1 (xor (xor d₀ d₁) d₃), xor p.2.1 (xor (xor d₀ d₂) d₃), xor p.2.2 (xor (xor d₁ d₂) d₃)) =
    (false, false, false) := by
  cases d₀ with
  | false =>
    cases d₁ with
    | false =>
      cases d₂ with
      | false =>
        cases d₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases d₃ with
        | false =>
          rfl
        | true =>
          rfl
    | true =>
      cases d₂ with
      | false =>
        cases d₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases d₃ with
        | false =>
          rfl
        | true =>
          rfl
  | true =>
    cases d₁ with
    | false =>
      cases d₂ with
      | false =>
        cases d₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases d₃ with
        | false =>
          rfl
        | true =>
          rfl
    | true =>
      cases d₂ with
      | false =>
        cases d₃ with
        | false =>
          rfl
        | true =>
          rfl
      | true =>
        cases d₃ with
        | false =>
          rfl
        | true =>
          rfl

theorem barrel6_rot_inverse (x₀ x₁ x₂ x₃ x₄ x₅ : Bool) :
    let r₂ := (x₂, x₃, x₄, x₅, x₀, x₁)
    (r₂.2.2.2.2.1, r₂.2.2.2.2.2, r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2.1) = (x₀, x₁, x₂, x₃, x₄, x₅) := by
  cases x₀ with
  | false =>
    cases x₁ with
    | false =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases x₃ with
        | false =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
    | true =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases x₃ with
        | false =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
  | true =>
    cases x₁ with
    | false =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases x₃ with
        | false =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
    | true =>
      cases x₂ with
      | false =>
        cases x₃ with
        | false =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
      | true =>
        cases x₃ with
        | false =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
        | true =>
          cases x₄ with
          | false =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl
          | true =>
            cases x₅ with
            | false =>
              rfl
            | true =>
              rfl

-- ─── Section 4: Divide-and-Conquer Symbolic Pipeline Invariants ───────────

theorem pipeline_invariant_01 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_02 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_03 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_04 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_05 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_06 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_07 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_08 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_09 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_10 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_11 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_12 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_13 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_14 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_15 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  apply step₇
  exact h_6_7

theorem pipeline_invariant_16 (S₀ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : Prop)
    (step₀ : S₀ → S₁) (step₁ : S₁ → S₂) (step₂ : S₂ → S₃) (step₃ : S₃ → S₄)
    (step₄ : S₄ → S₅) (step₅ : S₅ → S₆) (step₆ : S₆ → S₇) (step₇ : S₇ → S₈) :
    S₀ → S₈ := by
  intro h₀
  have h_0_4 : S₄ := by
    have h_0_2 : S₂ := by
      have h_0_1 : S₁ := by
        apply step₀
        exact h₀
      apply step₁
      exact h_0_1
    have h_2_3 : S₃ := by
      apply step₂
      exact h_0_2
    apply step₃
    exact h_2_3
  have h_4_6 : S₆ := by
    have h_4_5 : S₅ := by
      apply step₄
      exact h_0_4
    apply step₅
    exact h_4_5
  have h_6_7 : S₇ := by
    apply step₆
    exact h_4_6
  -- Open frontier at scale: click `App (step₇)` on the canvas!
  sorry

