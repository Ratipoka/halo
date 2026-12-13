/-!
# Sieve of Eratosthenes

The sieve computes all primes up to a bound `n`. It keeps a boolean array with
one entry per number `0, 1, ..., n`, all initially `true`. Then, for each `p` from
`2` upward, if the entry of `p` is still `true` the multiples of `p` starting
at `p * p` are switched to `false`. At the end, the numbers whose entry is still
`true` are the primes up to `n`.

Two helper functions do the work: `crossOut` switches off an arithmetic
progression of positions, and `sieveLoop` runs the outer loop over `p`.

The theorems state that the output of `sieve n` is exactly the set of primes up
to `n`, and that it is strictly increasing. Every theorem is left as `sorry`;
the complete development is in the matching proofs file.
-/

/-- A natural number `p` is prime when it is at least `2` and its only divisors
are `1` and `p`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Switch to `false` the positions `j`, `j + p`, `j + 2 * p`, ... of the array
(as long as they are inside the array). -/
def crossOut (arr : Array Bool) (p j : Nat) : Array Bool :=
  if _h : 0 < p ∧ j < arr.size then
    crossOut (arr.set! j false) p (j + p)
  else
    arr
termination_by arr.size - j
decreasing_by sorry

/-- The outer loop of the sieve: for each `p` from the value `p` up to `n`, if
position `p` is still `true` then its multiples from `p * p` on are switched off. -/
def sieveLoop (n : Nat) (arr : Array Bool) (p : Nat) : Array Bool :=
  if _h : p ≤ n then
    let arr' := if arr.getD p false then crossOut arr p (p * p) else arr
    sieveLoop n arr' (p + 1)
  else
    arr
termination_by n + 1 - p
decreasing_by sorry

/-- The primes up to `n` in increasing order, computed with the sieve. -/
def sieve (n : Nat) : List Nat :=
  let arr0 := ((Array.replicate (n + 1) true).set! 0 false).set! 1 false
  let arr := sieveLoop n arr0 2
  (List.range (n + 1)).filter (fun k => arr.getD k false)

/-- A number belongs to the output of the sieve exactly when it is prime and does
not exceed the bound. -/
theorem mem_sieve (n p : Nat) : p ∈ sieve n ↔ (IsPrimeNat p ∧ p ≤ n) := by sorry

/-- The output of the sieve is strictly increasing. -/
theorem sieve_sorted (n : Nat) : List.Pairwise (· < ·) (sieve n) := by sorry
