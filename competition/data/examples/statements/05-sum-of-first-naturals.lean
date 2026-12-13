/-
Sum of the first natural numbers.

The function `sumTo n` adds up all the natural numbers from `0` to `n`, and
`sumSq n` adds up their squares. Both are computed recursively, by adding the
next term to the sum for the previous index.

The theorems ask us to check the closed-form formulas for these sums, which
were known to Gauss: twice the sum of the first `n` naturals is `n (n + 1)`, and
six times the sum of their squares is `n (n + 1) (2 n + 1)`.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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
theorem sumTo_gauss (n : Nat) : 2 * sumTo n = n * (n + 1) := sorry

/-- Closed formula for the sum of squares: six times `sumSq n` equals
`n (n + 1) (2 n + 1)`. -/
theorem sumSq_formula (n : Nat) : 6 * sumSq n = n * (n + 1) * (2 * n + 1) := sorry
