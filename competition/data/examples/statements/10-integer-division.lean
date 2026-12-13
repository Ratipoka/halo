/-
Integer division with remainder, by repeated subtraction.

For natural numbers `a` and `b` with `b > 0`, division with remainder produces a
quotient `q` and a remainder `r` such that `a = b * q + r` and `r < b`. The
functions `myDiv` and `myMod` compute these two values by repeatedly subtracting
`b` from `a` for as long as at least `b` remains: the number of subtractions is
the quotient and what is left at the end is the remainder.

The theorems ask us to check that the two results satisfy the division identity
and the bound on the remainder, and that they are uniquely determined by these
two properties.

Every theorem below is left as `sorry`, and so are the termination arguments of
the two recursive functions; the complete development is in the matching proofs
file.
-/

/-- Quotient of the division of `a` by `b`, computed by repeatedly subtracting
`b` from `a` as long as at least `b` remains, and counting the subtractions.
The quotient of a division by zero is zero. -/
def myDiv (a b : Nat) : Nat :=
  if _h : 0 < b ∧ b ≤ a then myDiv (a - b) b + 1 else 0
termination_by a
decreasing_by sorry

/-- Remainder of the division of `a` by `b`, computed by repeatedly subtracting
`b` from `a` as long as at least `b` remains. The remainder of a division by
zero is `a` itself. -/
def myMod (a b : Nat) : Nat :=
  if _h : 0 < b ∧ b ≤ a then myMod (a - b) b else a
termination_by a
decreasing_by sorry

/-- Division identity: for a positive divisor, the dividend is the divisor times
the quotient plus the remainder. -/
theorem myDivMod_spec (a b : Nat) (hb : 0 < b) : a = b * myDiv a b + myMod a b := sorry

/-- The remainder of a division by a positive number is smaller than the divisor. -/
theorem myMod_lt (a b : Nat) (hb : 0 < b) : myMod a b < b := sorry

/-- Uniqueness: if `a = b * q + r` with `r < b` and `b > 0`, then `q` and `r` are
exactly the quotient and the remainder of the division of `a` by `b`. -/
theorem myDivMod_unique (a b q r : Nat) (hb : 0 < b) (hr : r < b)
    (h : a = b * q + r) : q = myDiv a b ∧ r = myMod a b := sorry
