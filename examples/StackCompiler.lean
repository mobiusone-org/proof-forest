-- SPDX-License-Identifier: Apache-2.0
-- Copyright (C) 2026 MobiusOne.org and contributors

-- Proof Forest Demo 03: McCarthy–Painter Verified Optimizing Compiler
-- Compiles arithmetic expressions (including non-commutative subtraction) to a stack VM,
-- proves stack-continuation semantics, verifies an algebraic/constant-folding optimizer,
-- and composes both into an end-to-end semantic preservation theorem.

inductive Expr where
  | lit : Nat → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

def eval (env : Nat → Nat) : Expr → Nat
  | Expr.lit n     => n
  | Expr.var x     => env x
  | Expr.add e₁ e₂ => eval env e₁ + eval env e₂
  | Expr.sub e₁ e₂ => eval env e₁ - eval env e₂
  | Expr.mul e₁ e₂ => eval env e₁ * eval env e₂

inductive Instr where
  | push : Nat → Instr
  | load : Nat → Instr
  | iadd : Instr
  | isub : Instr
  | imul : Instr

def execStep (env : Nat → Nat) (ins : Instr) (stk : List Nat) : List Nat :=
  match ins, stk with
  | Instr.push n, s          => n :: s
  | Instr.load x, s          => env x :: s
  | Instr.iadd,   b :: a :: s => (a + b) :: s
  | Instr.isub,   b :: a :: s => (a - b) :: s
  | Instr.imul,   b :: a :: s => (a * b) :: s
  | _,            s          => s

def exec (env : Nat → Nat) : List Instr → List Nat → List Nat
  | [],        stk => stk
  | i :: rest, stk => exec env rest (execStep env i stk)

def compile : Expr → List Instr
  | Expr.lit n     => [Instr.push n]
  | Expr.var x     => [Instr.load x]
  | Expr.add e₁ e₂ => compile e₁ ++ compile e₂ ++ [Instr.iadd]
  | Expr.sub e₁ e₂ => compile e₁ ++ compile e₂ ++ [Instr.isub]
  | Expr.mul e₁ e₂ => compile e₁ ++ compile e₂ ++ [Instr.imul]

-- 1. Instruction stream compositionality over arbitrary initial stacks
theorem exec_append (env : Nat → Nat) (p₁ p₂ : List Instr) (stk : List Nat) :
    exec env (p₁ ++ p₂) stk = exec env p₂ (exec env p₁ stk) := by
  induction p₁ generalizing stk with
  | nil =>
    rfl
  | cons ins rest ih =>
    dsimp [exec]
    rw [ih]

-- 2. Generalized McCarthy–Painter stack invariant (`exec` pushes `eval env e` cleanly)
theorem compile_stack_step (env : Nat → Nat) (e : Expr) (stk : List Nat) :
    exec env (compile e) stk = eval env e :: stk := by
  induction e generalizing stk with
  | lit n =>
    rfl
  | var x =>
    rfl
  | add e₁ e₂ ih₁ ih₂ =>
    dsimp [compile, eval]
    rw [List.append_assoc]
    rw [exec_append]
    rw [ih₁]
    rw [exec_append]
    rw [ih₂]
    rfl
  | sub e₁ e₂ ih₁ ih₂ =>
    dsimp [compile, eval]
    rw [List.append_assoc]
    rw [exec_append]
    rw [ih₁]
    rw [exec_append]
    rw [ih₂]
    rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    dsimp [compile, eval]
    rw [List.append_assoc]
    rw [exec_append]
    rw [ih₁]
    rw [exec_append]
    rw [ih₂]
    rfl

-- 3. Peephole & constant-folding smart constructors
def smartAdd : Expr → Expr → Expr
  | Expr.lit a, Expr.lit b => Expr.lit (a + b)
  | e,          Expr.lit 0 => e
  | Expr.lit 0, e          => e
  | e₁,         e₂         => Expr.add e₁ e₂

def smartSub : Expr → Expr → Expr
  | Expr.lit a, Expr.lit b => Expr.lit (a - b)
  | e,          Expr.lit 0 => e
  | e₁,         e₂         => Expr.sub e₁ e₂

def optimize : Expr → Expr
  | Expr.lit n     => Expr.lit n
  | Expr.var x     => Expr.var x
  | Expr.add e₁ e₂ => smartAdd (optimize e₁) (optimize e₂)
  | Expr.sub e₁ e₂ => smartSub (optimize e₁) (optimize e₂)
  | Expr.mul e₁ e₂ => Expr.mul (optimize e₁) (optimize e₂)

theorem smartAdd_sound (env : Nat → Nat) (e₁ e₂ : Expr) :
    eval env (smartAdd e₁ e₂) = eval env e₁ + eval env e₂ := by
  unfold smartAdd
  split
  · rfl
  · simp [eval]
  · simp [eval]
  · rfl

theorem smartSub_sound (env : Nat → Nat) (e₁ e₂ : Expr) :
    eval env (smartSub e₁ e₂) = eval env e₁ - eval env e₂ := by
  unfold smartSub
  split
  · rfl
  · simp [eval]
  · rfl

-- 4. Semantic preservation of the AST optimization pass
theorem optimize_sound (env : Nat → Nat) (e : Expr) :
    eval env (optimize e) = eval env e := by
  induction e with
  | lit n =>
    rfl
  | var x =>
    rfl
  | add e₁ e₂ ih₁ ih₂ =>
    dsimp [optimize, eval]
    rw [smartAdd_sound]
    rw [ih₁]
    rw [ih₂]
  | sub e₁ e₂ ih₁ ih₂ =>
    dsimp [optimize, eval]
    rw [smartSub_sound]
    rw [ih₁]
    rw [ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    dsimp [optimize, eval]
    rw [ih₁]
    rw [ih₂]

-- 5. End-to-end verified optimizing compiler (toggle `Links` on the board to see the DAG!)
theorem verified_opt_compiler (env : Nat → Nat) (e : Expr) :
    exec env (compile (optimize e)) [] = [eval env e] := by
  rw [compile_stack_step]
  rw [optimize_sound]
