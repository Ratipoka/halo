/-
Factorial function: complete proofs.

This file contains the same definition and the same theorem statements as the
statements file, now fully proved. A helper lemma comparing `n!` with
`(n + 1)!` is used to derive monotonicity.
-/

/-- The factorial of a natural number, computed recursively: the factorial of
`n + 1` is obtained by multiplying the factorial of `n` by `n + 1`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The factorial of any natural number is strictly positive. -/
theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [factorial]
    exact Nat.mul_pos (Nat.succ_pos k) ih

/-- The factorial satisfies its recurrence relation. -/
theorem factorial_succ (n : Nat) : factorial (n + 1) = (n + 1) * factorial n := rfl

/-- Each step of the factorial does not decrease the value. -/
theorem factorial_le_succ (n : Nat) : factorial n ≤ factorial (n + 1) := by
  rw [factorial_succ]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)

/-- Every integer `k` between `1` and `n` divides `n!`. -/
theorem factorial_dvd (k n : Nat) (hk : 1 ≤ k) (hkn : k ≤ n) : k ∣ factorial n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases h : k ≤ m
    · rw [factorial_succ]
      exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left (factorial m) (m + 1))
    · have hkm : k = m + 1 := by omega
      subst hkm
      rw [factorial_succ]
      exact Nat.dvd_mul_right (m + 1) (factorial m)

/-- The factorial is monotone: a smaller argument never gives a larger value. -/
theorem factorial_mono (m n : Nat) (h : m ≤ n) : factorial m ≤ factorial n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact Nat.le_refl _
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact Nat.le_trans (ih hmk) (factorial_le_succ k)
    · have hm : m = k + 1 := by omega
      subst hm
      exact Nat.le_refl _
