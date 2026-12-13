/-
Binary representation of natural numbers: complete proofs.

This file contains the same definitions and the same theorem statements as the
statements file, now fully proved. The termination of `toBits` follows from
`n / 2 < n` for nonzero `n`. Helper lemmas give the unfolding equations of
`toBits` and the value at zero, and the proofs use strong induction on the
number being converted.
-/

/-- The binary digits of a natural number, least significant digit first. Zero
has no digits; otherwise the first digit is the parity of `n`, and the remaining
digits are the binary digits of `n / 2`. -/
def toBits (n : Nat) : List Nat :=
  if _h : n = 0 then []
  else (n % 2) :: toBits (n / 2)
termination_by n
decreasing_by
  omega

/-- The number encoded by a list of binary digits, given least significant digit
first. -/
def fromBits : List Nat → Nat
  | [] => 0
  | b :: bs => b + 2 * fromBits bs

/-- Unfolding equation: zero has no binary digits. -/
theorem toBits_zero : toBits 0 = [] := by
  rw [toBits]
  simp

/-- Unfolding equation: for a nonzero number, the first digit is the parity and
the rest are the digits of half the number. -/
theorem toBits_eq (n : Nat) (h : n ≠ 0) : toBits n = (n % 2) :: toBits (n / 2) := by
  rw [toBits]
  simp [h]

/-- Converting a number to binary digits and back gives the number again. -/
theorem fromBits_toBits (n : Nat) : fromBits (toBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rw [toBits_zero]
      rfl
    · rw [toBits_eq n h0]
      show n % 2 + 2 * fromBits (toBits (n / 2)) = n
      rw [ih (n / 2) (by omega)]
      omega

/-- Every binary digit produced by `toBits` is either `0` or `1`. -/
theorem toBits_digit (n : Nat) : ∀ b ∈ toBits n, b = 0 ∨ b = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      intro b hb
      rw [toBits_zero] at hb
      simp at hb
    · rw [toBits_eq n h0]
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · exact ih (n / 2) (by omega) b hb'

/-- The representation is canonical: its most significant digit is never zero,
so no superfluous leading zeros are produced. -/
theorem toBits_last_ne_zero (n : Nat) : (toBits n).getLast? ≠ some 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rw [toBits_zero]
      simp
    · rw [toBits_eq n h0]
      by_cases h1 : n / 2 = 0
      · rw [h1, toBits_zero]
        have hodd : n % 2 = 1 := by omega
        simp [hodd]
      · have hne : toBits (n / 2) ≠ [] := by
          intro hnil
          have hz : toBits (n / 2) = [] := hnil
          have hdig := fromBits_toBits (n / 2)
          rw [hz] at hdig
          simp [fromBits] at hdig
          exact h1 hdig.symm
        rw [List.getLast?_cons_of_ne_nil hne]
        exact ih (n / 2) (by omega)

/-- For a positive number, the number of binary digits is `log2 n + 1`. -/
theorem toBits_length (n : Nat) (h : 0 < n) : (toBits n).length = Nat.log2 n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1
      rw [toBits_eq 1 (by decide), toBits_zero, Nat.log2_def 1]
      simp
    · have h2 : 2 ≤ n := by omega
      have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
        rw [Nat.log2_def n]
        simp [h2]
      rw [toBits_eq n (by omega), List.length_cons, ih (n / 2) (by omega) (by omega), hlog]
