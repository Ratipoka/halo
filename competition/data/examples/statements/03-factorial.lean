/-
Factorial function.

The factorial `n!` is the product `1 * 2 * ... * n` of the first `n` positive
integers, with `0! = 1`. The definition below computes it recursively. The
theorems ask us to check some basic properties: the factorial is always
positive, it satisfies its recurrence relation, every number between `1` and
`n` divides `n!`, and it is monotone.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- The factorial of a natural number, computed recursively: the factorial of
`n + 1` is obtained by multiplying the factorial of `n` by `n + 1`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The factorial of any natural number is strictly positive. -/
theorem factorial_pos (n : Nat) : 0 < factorial n := sorry

/-- The factorial satisfies its recurrence relation. -/
theorem factorial_succ (n : Nat) : factorial (n + 1) = (n + 1) * factorial n := sorry

/-- Every integer `k` between `1` and `n` divides `n!`. -/
theorem factorial_dvd (k n : Nat) (hk : 1 ≤ k) (hkn : k ≤ n) : k ∣ factorial n := sorry

/-- The factorial is monotone: a smaller argument never gives a larger value. -/
theorem factorial_mono (m n : Nat) (h : m ≤ n) : factorial m ≤ factorial n := sorry
