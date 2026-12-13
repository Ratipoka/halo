/-
Integer division with remainder, by repeated subtraction: complete proofs.

This file contains the same definitions and the same theorem statements as the
statements file, now fully proved. Both recursions terminate because the
dividend strictly decreases when a positive divisor is subtracted from it.
Helper lemmas give the unfolding equations of `myDiv` and `myMod`, and a
combined statement about both functions proved by strong induction on the
dividend. Uniqueness then follows by comparing multiples of the divisor.
-/

/-- Quotient of the division of `a` by `b`, computed by repeatedly subtracting
`b` from `a` as long as at least `b` remains, and counting the subtractions.
The quotient of a division by zero is zero. -/
def myDiv (a b : Nat) : Nat :=
  if _h : 0 < b ∧ b ≤ a then myDiv (a - b) b + 1 else 0
termination_by a
decreasing_by
  omega

/-- Remainder of the division of `a` by `b`, computed by repeatedly subtracting
`b` from `a` as long as at least `b` remains. The remainder of a division by
zero is `a` itself. -/
def myMod (a b : Nat) : Nat :=
  if _h : 0 < b ∧ b ≤ a then myMod (a - b) b else a
termination_by a
decreasing_by
  omega

/-- Unfolding equation: when at least `b` remains, the quotient gains one unit. -/
theorem myDiv_pos (a b : Nat) (h : 0 < b ∧ b ≤ a) : myDiv a b = myDiv (a - b) b + 1 := by
  rw [myDiv]
  simp [h]

/-- Unfolding equation: when less than `b` remains, the quotient is zero. -/
theorem myDiv_neg (a b : Nat) (h : ¬ (0 < b ∧ b ≤ a)) : myDiv a b = 0 := by
  rw [myDiv]
  simp [h]

/-- Unfolding equation: when at least `b` remains, the remainder is that of the
smaller dividend. -/
theorem myMod_pos (a b : Nat) (h : 0 < b ∧ b ≤ a) : myMod a b = myMod (a - b) b := by
  rw [myMod]
  simp [h]

/-- Unfolding equation: when less than `b` remains, the remainder is the dividend. -/
theorem myMod_neg (a b : Nat) (h : ¬ (0 < b ∧ b ≤ a)) : myMod a b = a := by
  rw [myMod]
  simp [h]

/-- Joint statement for both functions, proved by strong induction on the dividend. -/
theorem divMod_spec (b : Nat) (hb : 0 < b) (a : Nat) :
    a = b * myDiv a b + myMod a b ∧ myMod a b < b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : 0 < b ∧ b ≤ a
    · rw [myDiv_pos a b h, myMod_pos a b h]
      obtain ⟨h1, h2⟩ := ih (a - b) (by omega)
      constructor
      · rw [Nat.mul_add, Nat.mul_one]
        omega
      · exact h2
    · rw [myDiv_neg a b h, myMod_neg a b h]
      constructor
      · simp
      · omega

/-- Division identity: for a positive divisor, the dividend is the divisor times
the quotient plus the remainder. -/
theorem myDivMod_spec (a b : Nat) (hb : 0 < b) : a = b * myDiv a b + myMod a b :=
  (divMod_spec b hb a).1

/-- The remainder of a division by a positive number is smaller than the divisor. -/
theorem myMod_lt (a b : Nat) (hb : 0 < b) : myMod a b < b :=
  (divMod_spec b hb a).2

/-- Uniqueness: if `a = b * q + r` with `r < b` and `b > 0`, then `q` and `r` are
exactly the quotient and the remainder of the division of `a` by `b`. -/
theorem myDivMod_unique (a b q r : Nat) (hb : 0 < b) (hr : r < b)
    (h : a = b * q + r) : q = myDiv a b ∧ r = myMod a b := by
  obtain ⟨h1, h2⟩ := divMod_spec b hb a
  have hq : q = myDiv a b := by
    rcases Nat.lt_trichotomy q (myDiv a b) with hlt | heq | hgt
    · exfalso
      have hm := Nat.mul_le_mul_left b (show q + 1 ≤ myDiv a b from hlt)
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    · exact heq
    · exfalso
      have hm := Nat.mul_le_mul_left b (show myDiv a b + 1 ≤ q from hgt)
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
  refine ⟨hq, ?_⟩
  rw [hq] at h
  omega
