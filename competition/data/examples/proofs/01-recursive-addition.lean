/-
Recursive addition on natural numbers: complete proofs.

This file contains the same definition and the same theorem statements as the
statements file, now fully proved. Helper lemmas about the successor cases are
stated before the theorems that use them.
-/

/-- Addition of natural numbers, defined by recursion on the second argument
using only the successor function. -/
def myAdd : Nat → Nat → Nat
  | n, 0 => n
  | n, m + 1 => Nat.succ (myAdd n m)

/-- Adding a successor on the right increments the result. -/
theorem myAdd_succ_right (a b : Nat) : myAdd a (b + 1) = myAdd a b + 1 := rfl

/-- Adding a successor on the left increments the result. -/
theorem myAdd_succ_left (a b : Nat) : myAdd (a + 1) b = myAdd a b + 1 := by
  induction b with
  | zero => rfl
  | succ k ih => simp [myAdd_succ_right, ih]

/-- Adding zero on the right leaves a natural number unchanged. -/
theorem myAdd_zero_right (n : Nat) : myAdd n 0 = n := rfl

/-- Adding zero on the left leaves a natural number unchanged. -/
theorem myAdd_zero_left (n : Nat) : myAdd 0 n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [myAdd_succ_right, ih]

/-- The order of the summands does not matter. -/
theorem myAdd_comm (a b : Nat) : myAdd a b = myAdd b a := by
  induction b with
  | zero => rw [myAdd_zero_right, myAdd_zero_left]
  | succ k ih =>
    rw [myAdd_succ_right, myAdd_succ_left, ih]

/-- Grouping of summands does not matter. -/
theorem myAdd_assoc (a b c : Nat) : myAdd (myAdd a b) c = myAdd a (myAdd b c) := by
  induction c with
  | zero => rw [myAdd_zero_right, myAdd_zero_right]
  | succ k ih => simp [myAdd_succ_right, ih]

/-- The recursive addition coincides with the built-in addition. -/
theorem myAdd_eq_add (a b : Nat) : myAdd a b = a + b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [myAdd_succ_right, ih]
    omega
