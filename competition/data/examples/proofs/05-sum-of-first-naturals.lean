/-
Sum of the first natural numbers: complete proofs.

This file contains the same definitions and the same theorem statements as the
statements file, now fully proved. Both closed formulas are established by
induction on `n`, reducing each step to an arithmetic identity.
-/

/-- The sum `0 + 1 + ... + n`, computed by recursion on `n`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

/-- The sum of squares `0 ^ 2 + 1 ^ 2 + ... + n ^ 2`, computed by recursion on `n`. -/
def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + (n + 1) * (n + 1)

/-- Gauss formula: twice the sum of the first `n` naturals equals `n (n + 1)`. -/
theorem sumTo_gauss (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show 2 * (sumTo k + (k + 1)) = (k + 1) * (k + 1 + 1)
    rw [Nat.mul_add, ih]
    grind

/-- Closed formula for the sum of squares: six times `sumSq n` equals
`n (n + 1) (2 n + 1)`. -/
theorem sumSq_formula (n : Nat) : 6 * sumSq n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show 6 * (sumSq k + (k + 1) * (k + 1)) = (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1)
    rw [Nat.mul_add, ih]
    grind
