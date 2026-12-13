/-
Greatest common divisor by Euclid's algorithm.

The function `euclidGcd a b` computes the greatest common divisor of `a` and
`b` with Euclid's algorithm: when the second argument is zero the answer is the
first argument, and otherwise the problem is replaced by the smaller one with
arguments `b` and `a % b`. The recursion is well-founded but not structural,
because the second argument decreases only through the remainder operation;
proving that it terminates is part of this exercise.

The theorems ask us to check the characterization of the gcd: it divides both
inputs, every common divisor divides it, it is symmetric in its arguments, and
`gcd a 0 = a`.

Every theorem below is left as `sorry`, and so is the termination argument; the
complete development is in the matching proofs file.
-/

/-- Greatest common divisor computed by Euclid's algorithm: the second argument
is repeatedly replaced by the remainder of the first argument modulo the second,
until it becomes zero. -/
def euclidGcd (a b : Nat) : Nat :=
  if _h : b = 0 then a else euclidGcd b (a % b)
termination_by b
decreasing_by sorry

/-- The gcd divides its first argument. -/
theorem euclidGcd_dvd_left (a b : Nat) : euclidGcd a b ∣ a := sorry

/-- The gcd divides its second argument. -/
theorem euclidGcd_dvd_right (a b : Nat) : euclidGcd a b ∣ b := sorry

/-- The gcd is the greatest common divisor: every common divisor of `a` and `b`
divides `euclidGcd a b`. -/
theorem euclidGcd_greatest (a b d : Nat) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ euclidGcd a b := sorry

/-- The gcd does not depend on the order of its arguments. -/
theorem euclidGcd_comm (a b : Nat) : euclidGcd a b = euclidGcd b a := sorry

/-- The gcd of a number and zero is the number itself. -/
theorem euclidGcd_zero_right (a : Nat) : euclidGcd a 0 = a := sorry
