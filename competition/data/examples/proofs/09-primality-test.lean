/-
Primality test by trial division: complete proofs.

This file contains the same definitions and the same theorem statements as the
statements file, now fully proved. The termination of the search follows from
the fact that the measure `n + 1 - d * d` decreases when `d` is incremented.
Helper lemmas describe the search loop: its unfolding equations, its behaviour
once the candidate square exceeds `n`, and a general correctness statement
proved by induction on the remaining measure. The square-root bound is proved
by taking the cofactor `n / d` when `d * d > n`.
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
decreasing_by
  have e1 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by grind
  omega

/-- Primality test by trial division up to the square root of `n`: it returns
`true` exactly when `n` is at least `2` and no candidate divisor up to the
square root of `n` divides it. -/
def isPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && noSmallDivisor n 2

/-- Unfolding equation: once the candidate square exceeds `n`, the search
succeeds immediately. -/
theorem noSmallDivisor_gt (n d : Nat) (h : n < d * d) :
    (noSmallDivisor n d = true ↔ ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0) := by
  have hd : noSmallDivisor n d = true := by
    rw [noSmallDivisor]
    simp [h]
  rw [hd]
  constructor
  · intro _ e hde hee
    have hmul := Nat.mul_le_mul hde hde
    omega
  · intro _
    rfl

/-- Unfolding equation: when the candidate square does not exceed `n`, the search
checks the candidate and then moves on to the next one. -/
theorem noSmallDivisor_unfold (n d : Nat) (h : ¬ n < d * d) :
    noSmallDivisor n d = if n % d = 0 then false else noSmallDivisor n (d + 1) := by
  rw [noSmallDivisor]
  simp [h]

/-- Correctness of the search loop, proved by induction on a bound on the
remaining measure `n + 1 - d * d`. -/
theorem noSmallDivisor_spec (n : Nat) :
    ∀ k d, n + 1 - d * d ≤ k →
      (noSmallDivisor n d = true ↔ ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0) := by
  intro k
  induction k with
  | zero =>
    intro d hd
    exact noSmallDivisor_gt n d (by omega)
  | succ k ih =>
    intro d hd
    by_cases hgt : n < d * d
    · exact noSmallDivisor_gt n d hgt
    · rw [noSmallDivisor_unfold n d hgt]
      split
      · rename_i hm
        constructor
        · intro h
          exact absurd h (by simp)
        · intro hall
          exact absurd hm (hall d (Nat.le_refl d) (by omega))
      · rename_i hm
        have e1 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by grind
        rw [ih (d + 1) (by omega)]
        constructor
        · intro hall e hle hee
          by_cases he : e = d
          · rw [he]
            exact hm
          · exact hall e (by omega) hee
        · intro hall e hle hee
          exact hall e (by omega) hee

/-- Soundness of the square-root bound: if `d` is a divisor of `n` strictly
between `1` and `n`, then `n` also has a divisor `e` with `1 < e` and
`e * e <= n`, that is `e <= sqrt n`. So searching up to the square root is
enough. -/
theorem sqrt_bound (n d : Nat) (hd : 1 < d) (hdn : d < n) (hdiv : n % d = 0) :
    ∃ e, 1 < e ∧ e * e ≤ n ∧ n % e = 0 := by
  by_cases h : d * d ≤ n
  · exact ⟨d, hd, h, hdiv⟩
  · obtain ⟨c, hc⟩ : ∃ c, c = n / d := ⟨_, rfl⟩
    have hmul : d * c = n := by
      rw [hc]
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
    have hcd : c < d := by
      rcases Nat.lt_or_ge c d with hlt | hge
      · exact hlt
      · have := Nat.mul_le_mul_left d hge
        omega
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hmul
      omega
    have hc1 : c ≠ 1 := by
      rintro rfl
      simp at hmul
      omega
    refine ⟨c, by omega, ?_, ?_⟩
    · have := Nat.mul_le_mul_right c (Nat.le_of_lt hcd)
      omega
    · have hnc : n = c * d := by
        rw [← hmul, Nat.mul_comm]
      rw [hnc]
      exact Nat.mul_mod_right c d

/-- The test is correct: `isPrime n` is `true` exactly when `n` is at least `2`
and no `d` with `1 < d < n` divides `n`. -/
theorem isPrime_iff (n : Nat) :
    isPrime n = true ↔ 2 ≤ n ∧ ∀ d, 1 < d → d < n → n % d ≠ 0 := by
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [noSmallDivisor_spec n (n + 1) 2 (by omega)]
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, ?_⟩
    intro d hd hdn hdiv
    obtain ⟨e, he1, hee, hem⟩ := sqrt_bound n d hd hdn hdiv
    exact absurd hem (hall e (by omega) hee)
  · rintro ⟨h2, hall⟩
    refine ⟨h2, ?_⟩
    intro e he hee
    have h2e : e * 2 ≤ e * e := Nat.mul_le_mul_left e he
    exact hall e (by omega) (by omega)
