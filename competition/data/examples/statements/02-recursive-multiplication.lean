/-
Recursive multiplication on natural numbers.

Multiplication is defined as repeated addition: the product `a * b` is obtained
by adding `a` to itself `b` times. The theorems ask us to check that this
definition agrees with the built-in multiplication and that it satisfies the
usual algebraic laws: distributivity over addition, commutativity,
associativity, `1` as neutral element and `0` as absorbing element.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- Multiplication of natural numbers, defined by recursion on the second
argument as repeated addition of the first argument. -/
def myMul : Nat → Nat → Nat
  | _, 0 => 0
  | n, m + 1 => myMul n m + n

/-- The recursive multiplication coincides with the built-in multiplication. -/
theorem myMul_eq_mul (a b : Nat) : myMul a b = a * b := sorry

/-- Multiplication distributes over addition in its second argument. -/
theorem myMul_distrib (a b c : Nat) : myMul a (b + c) = myMul a b + myMul a c := sorry

/-- The order of the factors does not matter. -/
theorem myMul_comm (a b : Nat) : myMul a b = myMul b a := sorry

/-- Grouping of factors does not matter. -/
theorem myMul_assoc (a b c : Nat) : myMul (myMul a b) c = myMul a (myMul b c) := sorry

/-- Multiplying by one on the left leaves a number unchanged. -/
theorem myMul_one_left (n : Nat) : myMul 1 n = n := sorry

/-- Multiplying by one on the right leaves a number unchanged. -/
theorem myMul_one_right (n : Nat) : myMul n 1 = n := sorry

/-- Multiplying zero on the left gives zero. -/
theorem myMul_zero_left (n : Nat) : myMul 0 n = 0 := sorry

/-- Multiplying by zero on the right gives zero. -/
theorem myMul_zero_right (n : Nat) : myMul n 0 = 0 := sorry
