-- PRFRST Example 02: Peano Arithmetic, Induction & Automation Macro Folding
-- Verified by the Lean 4 kernel with zero external dependencies.

def IsEven (n : Nat) : Prop := n % 2 = 0
def IsOdd (n : Nat) : Prop := n % 2 = 1

theorem zero_add_invariant (n : Nat) : 0 + n = n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    rw [Nat.add_succ]
    rw [ih]

theorem succ_linear_bound (n m : Nat) (h_le : n ≤ m) : 0 + n ≤ m + 1 := by
  have h_clean : 0 + n = n := by
    apply zero_add_invariant
  rw [h_clean]
  omega

theorem parity_double_mod (n : Nat) (h_cases : IsEven n ∨ IsOdd n) : (n + n) % 2 = 0 := by
  cases h_cases with
  | inl h_even =>
    unfold IsEven at h_even
    omega
  | inr h_odd =>
    unfold IsOdd at h_odd
    omega
