/-
Fast exponentiation by repeated squaring.

Computing `a ^ n` naively takes `n - 1` multiplications. The repeated-squaring
method exploits `a ^ (2k) = (a ^ k) ^ 2` and `a ^ (2k + 1) = a * a ^ (2k)` to
cut the exponent in half every few steps.

The function `fastPowTraced a n` returns the pair made of the power `a ^ n` and
the number of recursive calls performed while computing it, so that the cost of
the algorithm can be checked. The function `fastPow a n` is its first
component. The recursion is well-founded, not structural, and proving that it
terminates is part of this exercise.

The theorems ask us to check that `fastPow` computes the power, and that the
number of recursive calls is at most `2 * log2 n + 2`.

Every theorem below is left as `sorry`, and so is the termination argument; the
complete development is in the matching proofs file.
-/

/-- Repeated-squaring exponentiation that also counts its recursive calls. It
returns the pair `(a ^ n, calls)`, where `calls` is the number of recursive
calls made while computing the result. An even exponent is handled by squaring
the power of half the exponent, and an odd exponent by multiplying once more
by `a` the power of the exponent minus one. -/
def fastPowTraced (a n : Nat) : Nat × Nat :=
  if _h : n = 0 then (1, 0)
  else if n % 2 = 0 then
    let r := fastPowTraced a (n / 2)
    (r.1 * r.1, r.2 + 1)
  else
    let r := fastPowTraced a (n - 1)
    (a * r.1, r.2 + 1)
termination_by n
decreasing_by all_goals sorry

/-- Fast exponentiation: the power `a ^ n`, computed by repeated squaring. -/
def fastPow (a n : Nat) : Nat := (fastPowTraced a n).1

/-- The repeated-squaring method computes the same value as the built-in power
for every base and exponent. -/
theorem fastPow_eq_pow (a n : Nat) : fastPow a n = a ^ n := sorry

/-- The number of recursive calls made by the repeated-squaring method is at most
`2 * log2 n + 2`, where `log2` is the floor of the base-two logarithm. -/
theorem fastPowTraced_calls (a n : Nat) : (fastPowTraced a n).2 ≤ 2 * Nat.log2 n + 2 :=
  sorry
