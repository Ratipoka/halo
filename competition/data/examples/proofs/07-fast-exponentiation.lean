/-
Fast exponentiation by repeated squaring: complete proofs.

This file contains the same definitions and the same theorem statements as the
statements file, now fully proved. The termination of the recursion follows from
the fact that the exponent is positive and both recursive calls use a strictly
smaller exponent. Helper lemmas give the unfolding equations of
`fastPowTraced` for zero, even and odd exponents.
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
decreasing_by all_goals omega

/-- Fast exponentiation: the power `a ^ n`, computed by repeated squaring. -/
def fastPow (a n : Nat) : Nat := (fastPowTraced a n).1

/-- Unfolding equation for the zero exponent. -/
theorem fastPowTraced_zero (a : Nat) : fastPowTraced a 0 = (1, 0) := by
  rw [fastPowTraced]
  simp

/-- Unfolding equation for a nonzero even exponent. -/
theorem fastPowTraced_even (a n : Nat) (h0 : n ≠ 0) (he : n % 2 = 0) :
    fastPowTraced a n =
      ((fastPowTraced a (n / 2)).1 * (fastPowTraced a (n / 2)).1,
        (fastPowTraced a (n / 2)).2 + 1) := by
  rw [fastPowTraced]
  simp [h0, he]

/-- Unfolding equation for a nonzero odd exponent. -/
theorem fastPowTraced_odd (a n : Nat) (h0 : n ≠ 0) (he : ¬ n % 2 = 0) :
    fastPowTraced a n =
      (a * (fastPowTraced a (n - 1)).1, (fastPowTraced a (n - 1)).2 + 1) := by
  rw [fastPowTraced]
  simp [h0, he]

/-- The repeated-squaring method computes the same value as the built-in power
for every base and exponent. -/
theorem fastPowTraced_fst (a n : Nat) : (fastPowTraced a n).1 = a ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rw [fastPowTraced_zero]
      simp
    · by_cases he : n % 2 = 0
      · rw [fastPowTraced_even a n h0 he]
        show (fastPowTraced a (n / 2)).1 * (fastPowTraced a (n / 2)).1 = a ^ n
        rw [ih (n / 2) (by omega), ← Nat.pow_add]
        congr 1
        omega
      · rw [fastPowTraced_odd a n h0 he]
        show a * (fastPowTraced a (n - 1)).1 = a ^ n
        rw [ih (n - 1) (by omega)]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp [Nat.pow_succ, Nat.mul_comm]

/-- The repeated-squaring method computes the same value as the built-in power
for every base and exponent. -/
theorem fastPow_eq_pow (a n : Nat) : fastPow a n = a ^ n :=
  fastPowTraced_fst a n

/-- The number of recursive calls made by the repeated-squaring method is at most
`2 * log2 n + 2`, where `log2` is the floor of the base-two logarithm. -/
theorem fastPowTraced_calls (a n : Nat) : (fastPowTraced a n).2 ≤ 2 * Nat.log2 n + 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rw [fastPowTraced_zero]
      simp
    · have hlog : 2 ≤ n → Nat.log2 n = Nat.log2 (n / 2) + 1 := by
        intro h
        rw [Nat.log2_def n]
        simp [h]
      by_cases he : n % 2 = 0
      · rw [fastPowTraced_even a n h0 he]
        have h2 := ih (n / 2) (by omega)
        have h3 := hlog (by omega)
        show (fastPowTraced a (n / 2)).2 + 1 ≤ 2 * Nat.log2 n + 2
        omega
      · by_cases h1 : n = 1
        · subst h1
          rw [fastPowTraced_odd a 1 h0 he]
          rw [fastPowTraced_zero]
          simp
        · rw [fastPowTraced_odd a n h0 he]
          have he2 : (n - 1) % 2 = 0 := by omega
          rw [fastPowTraced_even a (n - 1) (by omega) he2]
          have e : (n - 1) / 2 = n / 2 := by omega
          have h2 := ih (n / 2) (by omega)
          have h3 := hlog (by omega)
          show (fastPowTraced a ((n - 1) / 2)).2 + 1 + 1 ≤ 2 * Nat.log2 n + 2
          rw [e]
          omega
