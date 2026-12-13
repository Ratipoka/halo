/-
Recursive multiplication on natural numbers: complete proofs.

This file contains the same definition and the same theorem statements as the
statements file, now fully proved. The first theorem shows that the recursive
product agrees with the built-in one; all the algebraic laws are then derived
from the built-in lemmas.
-/

/-- Multiplication of natural numbers, defined by recursion on the second
argument as repeated addition of the first argument. -/
def myMul : Nat → Nat → Nat
  | _, 0 => 0
  | n, m + 1 => myMul n m + n

/-- The recursive multiplication coincides with the built-in multiplication. -/
theorem myMul_eq_mul (a b : Nat) : myMul a b = a * b := by
  induction b with
  | zero => rfl
  | succ k ih => simp [myMul, ih, Nat.mul_succ]

/-- Multiplication distributes over addition in its second argument. -/
theorem myMul_distrib (a b c : Nat) : myMul a (b + c) = myMul a b + myMul a c := by
  simp [myMul_eq_mul, Nat.mul_add]

/-- The order of the factors does not matter. -/
theorem myMul_comm (a b : Nat) : myMul a b = myMul b a := by
  simp [myMul_eq_mul, Nat.mul_comm]

/-- Grouping of factors does not matter. -/
theorem myMul_assoc (a b c : Nat) : myMul (myMul a b) c = myMul a (myMul b c) := by
  simp [myMul_eq_mul, Nat.mul_assoc]

/-- Multiplying by one on the left leaves a number unchanged. -/
theorem myMul_one_left (n : Nat) : myMul 1 n = n := by
  simp [myMul_eq_mul]

/-- Multiplying by one on the right leaves a number unchanged. -/
theorem myMul_one_right (n : Nat) : myMul n 1 = n := by
  simp [myMul_eq_mul]

/-- Multiplying zero on the left gives zero. -/
theorem myMul_zero_left (n : Nat) : myMul 0 n = 0 := by
  simp [myMul_eq_mul]

/-- Multiplying by zero on the right gives zero. -/
theorem myMul_zero_right (n : Nat) : myMul n 0 = 0 := by
  simp [myMul_eq_mul]
