/-
Parsing decimal natural numbers from strings: complete proofs.

This file contains the same definitions and theorem statements as the statements
file, now fully proved. The round trip is proved by relating the digits that
`toString` produces, given by the library function `Nat.toDigits`, to the
accumulator computation of the parser. The key lemma `parseDigits_toDigits` states
that reading the digits of `n` from an accumulator `acc` gives `acc` shifted by
the number of digits, plus `n`. It is proved by strong induction on `n`, splitting
off the last digit, together with the fact that the parser distributes over list
appends.
-/

/-- The numeric value of a decimal digit character. -/
def digitValue (c : Char) : Nat := c.toNat - 48

/-- Reads a list of characters left to right, with `acc` the value read so far.
Each digit multiplies the accumulated value by ten and adds its own value, while
any character that is not a digit makes the whole parse fail. -/
def parseDigits : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc => if c.isDigit then parseDigits cs (acc * 10 + digitValue c) else none

/-- Parses a decimal natural number. Only non-empty strings made of decimal
digits are accepted. -/
def parseNat (s : String) : Option Nat :=
  if s.toList = [] then none else parseDigits s.toList 0

/-- Every case of a digit below ten is one of the ten values. -/
theorem digit_cases (d : Nat) (h : d < 10) :
    d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
  omega

/-- The digit characters for values below ten are decimal digits. -/
theorem digitChar_isDigit (d : Nat) (h : d < 10) : (Nat.digitChar d).isDigit = true := by
  rcases digit_cases d h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Reading a digit character gives back the digit value it stands for. -/
theorem digitValue_digitChar (d : Nat) (h : d < 10) : digitValue (Nat.digitChar d) = d := by
  rcases digit_cases d h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The parser distributes over appends: reading `xs ++ ys` is reading `xs`,
then reading `ys` from the value reached. -/
theorem parseDigits_append (xs ys : List Char) (acc : Nat) :
    parseDigits (xs ++ ys) acc = (parseDigits xs acc).bind (fun v => parseDigits ys v) := by
  induction xs generalizing acc with
  | nil => simp [parseDigits]
  | cons c cs ih =>
    by_cases hc : c.isDigit = true
    · simp [parseDigits, hc, ih]
    · simp [parseDigits, hc]

/-- Reading the decimal digits of `n` from an accumulator `acc` yields the
accumulator shifted by the number of digits, plus `n`. -/
theorem parseDigits_toDigits (n : Nat) :
    ∀ acc : Nat, parseDigits (Nat.toDigits 10 n) acc =
      some (acc * 10 ^ (Nat.toDigits 10 n).length + n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc
    by_cases h : n < 10
    · rw [Nat.toDigits_eq_ite (n := n) (by omega)]
      simp only [h, ↓reduceIte, parseDigits, digitChar_isDigit n h, digitValue_digitChar n h,
        List.length_singleton, Nat.pow_one]
    · rw [Nat.toDigits_eq_ite (n := n) (by omega)]
      simp only [h, ↓reduceIte]
      rw [parseDigits_append, ih (n / 10) (by omega)]
      have hc : (Nat.digitChar (n % 10)).isDigit = true := digitChar_isDigit (n % 10) (by omega)
      simp only [Option.bind_some, parseDigits, hc, ite_true,
        digitValue_digitChar (n % 10) (by omega), List.length_append, List.length_singleton]
      congr 1
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega

/-- Parsing the decimal form of a natural number gives back that number. -/
theorem parseNat_toString (n : Nat) : parseNat (toString n) = some n := by
  have hs : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr
  have hp : 0 < (Nat.toDigits 10 n).length := Nat.length_toDigits_pos
  have hne : Nat.toDigits 10 n ≠ [] := by
    intro e
    rw [e] at hp
    simp at hp
  simp only [parseNat, hs, hne, ↓reduceIte, parseDigits_toDigits, Nat.zero_mul, Nat.zero_add]

/-- Every character accepted by the parser from accumulator `acc` is a digit. -/
theorem parseDigits_digits (cs : List Char) (acc n : Nat) (h : parseDigits cs acc = some n) :
    ∀ c ∈ cs, c.isDigit = true := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    intro d hd
    by_cases hc : c.isDigit = true
    · simp only [parseDigits, hc, ite_true] at h
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hc
      · exact ih _ h d hd'
    · simp [parseDigits, hc] at h

/-- A successful parse only accepts strings whose characters are all decimal
digits. -/
theorem parseNat_digits (s : String) (n : Nat) (h : parseNat s = some n) :
    ∀ c ∈ s.toList, c.isDigit = true := by
  unfold parseNat at h
  split at h
  · simp at h
  · exact parseDigits_digits s.toList 0 n h

/-- The empty string does not denote a natural number. -/
theorem parseNat_empty : parseNat "" = none := by
  simp [parseNat]
