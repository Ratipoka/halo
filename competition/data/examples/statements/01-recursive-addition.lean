/-
Recursive addition on natural numbers.

This file defines addition on `Nat` from first principles, by recursion on the
second argument, without using the built-in `+` operator. The theorems ask us
to check that this home-made addition behaves like the usual one: zero is a
neutral element on both sides, the operation is commutative and associative,
and it agrees with the built-in addition.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- Addition of natural numbers, defined by recursion on the second argument
using only the successor function. -/
def myAdd : Nat → Nat → Nat
  | n, 0 => n
  | n, m + 1 => Nat.succ (myAdd n m)

/-- Adding zero on the right leaves a natural number unchanged. -/
theorem myAdd_zero_right (n : Nat) : myAdd n 0 = n := sorry

/-- Adding zero on the left leaves a natural number unchanged. -/
theorem myAdd_zero_left (n : Nat) : myAdd 0 n = n := sorry

/-- The order of the summands does not matter. -/
theorem myAdd_comm (a b : Nat) : myAdd a b = myAdd b a := sorry

/-- Grouping of summands does not matter. -/
theorem myAdd_assoc (a b c : Nat) : myAdd (myAdd a b) c = myAdd a (myAdd b c) := sorry

/-- The recursive addition coincides with the built-in addition. -/
theorem myAdd_eq_add (a b : Nat) : myAdd a b = a + b := sorry
