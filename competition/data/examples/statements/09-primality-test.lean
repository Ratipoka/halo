/-
Primality test by trial division.

A natural number `n` is prime when it is at least `2` and its only divisors are
`1` and `n`. Trial division checks this by looking for a divisor. The key fact
that makes it fast is that a composite number always has a divisor not larger
than its square root, so the search can stop there.

The function `noSmallDivisor n d` runs the search: it tries the candidate
divisors `d, d + 1, ...` as long as their square does not exceed `n`. The
function `isPrime n` combines this search with the condition `n >= 2`.

The theorems ask us to check that `isPrime` accepts exactly the prime numbers,
and that the square-root bound is sound: a divisor of `n` strictly between `1`
and `n` implies a divisor `e` with `1 < e` and `e * e <= n`.

Every theorem below is left as `sorry`, and so is the termination argument of
`noSmallDivisor`; the complete development is in the matching proofs file.
-/

/-- Trial division loop. Starting from the candidate divisor `d`, it tests the
candidates `d, d + 1, ...` as long as their square does not exceed `n`, and
returns `false` as soon as one of them divides `n`. It returns `true` when no
candidate up to the square root of `n` divides `n`. -/
def noSmallDivisor (n d : Nat) : Bool :=
  if _h : d * d > n then true
  else if n % d = 0 then false
  else noSmallDivisor n (d + 1)
termination_by n + 1 - d * d
decreasing_by sorry

/-- Primality test by trial division up to the square root of `n`: it returns
`true` exactly when `n` is at least `2` and no candidate divisor up to the
square root of `n` divides it. -/
def isPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && noSmallDivisor n 2

/-- Soundness of the square-root bound: if `d` is a divisor of `n` strictly
between `1` and `n`, then `n` also has a divisor `e` with `1 < e` and
`e * e <= n`, that is `e <= sqrt n`. So searching up to the square root is
enough. -/
theorem sqrt_bound (n d : Nat) (hd : 1 < d) (hdn : d < n) (hdiv : n % d = 0) :
    ∃ e, 1 < e ∧ e * e ≤ n ∧ n % e = 0 := sorry

/-- The test is correct: `isPrime n` is `true` exactly when `n` is at least `2`
and no `d` with `1 < d < n` divides `n`. -/
theorem isPrime_iff (n : Nat) :
    isPrime n = true ↔ 2 ≤ n ∧ ∀ d, 1 < d → d < n → n % d ≠ 0 := sorry
