/-!
# Integer square root by binary search

The integer square root of a natural number `n` is the largest natural number `r`
with `r * r ≤ n`. Equivalently, it is the unique `r` with `r * r ≤ n < (r + 1) * (r + 1)`.

The function below finds it by bisection over the candidates between `0` and
`n + 1`. At each step it tests the middle point `mid` of the current window: if
`mid * mid ≤ n` the search continues in the upper half, otherwise in the lower
half. When the two ends of the window are adjacent, the left end is the answer.

Termination is part of the exercise: the window must shrink at every recursive
call, and the measure must be checked.

The theorem at the end is to be proven: the result `r` of `isqrt n` satisfies
`r * r ≤ n < (r + 1) * (r + 1)`.
-/

/-- One bisection step of the integer square root of `n` on the window with left end `lo`
and right end `hi`: the middle point is tested against `n`, and the half that keeps the
answer is searched next. Once the two ends are adjacent, the left end is returned. -/
def isqrtIn (n lo hi : Nat) : Nat :=
  if h : lo + 1 < hi then
    if (lo + hi) / 2 * ((lo + hi) / 2) ≤ n then isqrtIn n ((lo + hi) / 2) hi
    else isqrtIn n lo ((lo + hi) / 2)
  else lo
termination_by hi - lo
decreasing_by all_goals sorry

/-- The integer square root of `n`, computed by bisection over the window from `0` to
`n + 1`. -/
def isqrt (n : Nat) : Nat :=
  isqrtIn n 0 (n + 1)

/-- The integer square root `r = isqrt n` satisfies `r * r ≤ n < (r + 1) * (r + 1)`. -/
theorem isqrt_spec (n : Nat) :
    isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  sorry
