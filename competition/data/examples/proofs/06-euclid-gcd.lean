/-
Greatest common divisor by Euclid's algorithm: complete proofs.

This file contains the same definition and the same theorem statements as the
statements file, now fully proved. The termination of the recursion is proved
with the fact that the remainder `a % b` is smaller than a positive `b`. Helper
lemmas give the unfolding equations of `euclidGcd` and a joint divisibility
statement, proved by strong induction on the second argument.
-/

/-- Greatest common divisor computed by Euclid's algorithm: the second argument
is repeatedly replaced by the remainder of the first argument modulo the second,
until it becomes zero. -/
def euclidGcd (a b : Nat) : Nat :=
  if _h : b = 0 then a else euclidGcd b (a % b)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

/-- The gcd of a number and zero is the number itself. -/
theorem euclidGcd_zero_right (a : Nat) : euclidGcd a 0 = a := by
  rw [euclidGcd]
  simp

/-- Unfolding equation: for a nonzero second argument, the gcd reduces to the gcd
of the second argument and the remainder. -/
theorem euclidGcd_step (a b : Nat) (hb : b ≠ 0) :
    euclidGcd a b = euclidGcd b (a % b) := by
  rw [euclidGcd]
  simp [hb]

/-- Joint divisibility: the gcd divides both arguments. -/
theorem euclidGcd_dvd_both (a b : Nat) : euclidGcd a b ∣ a ∧ euclidGcd a b ∣ b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      rw [euclidGcd_zero_right]
      exact ⟨Nat.dvd_refl a, Nat.dvd_zero a⟩
    · rw [euclidGcd_step a b hb]
      obtain ⟨h1, h2⟩ := ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero hb)) b
      have h3 : euclidGcd b (a % b) ∣ b * (a / b) :=
        Nat.dvd_trans h1 (Nat.dvd_mul_right b (a / b))
      have h4 : euclidGcd b (a % b) ∣ a % b + b * (a / b) := Nat.dvd_add h2 h3
      rw [Nat.mod_add_div] at h4
      exact ⟨h4, h1⟩

/-- The gcd divides its first argument. -/
theorem euclidGcd_dvd_left (a b : Nat) : euclidGcd a b ∣ a :=
  (euclidGcd_dvd_both a b).1

/-- The gcd divides its second argument. -/
theorem euclidGcd_dvd_right (a b : Nat) : euclidGcd a b ∣ b :=
  (euclidGcd_dvd_both a b).2

/-- The gcd is the greatest common divisor: every common divisor of `a` and `b`
divides `euclidGcd a b`. -/
theorem euclidGcd_greatest (a b d : Nat) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ euclidGcd a b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases h0 : b = 0
    · subst h0
      rw [euclidGcd_zero_right]
      exact ha
    · rw [euclidGcd_step a b h0]
      exact ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero h0)) b hb
        ((Nat.dvd_mod_iff hb).mpr ha)

/-- The gcd does not depend on the order of its arguments. -/
theorem euclidGcd_comm (a b : Nat) : euclidGcd a b = euclidGcd b a := by
  apply Nat.dvd_antisymm
  · exact euclidGcd_greatest b a _ (euclidGcd_dvd_right a b) (euclidGcd_dvd_left a b)
  · exact euclidGcd_greatest a b _ (euclidGcd_dvd_right b a) (euclidGcd_dvd_left b a)
