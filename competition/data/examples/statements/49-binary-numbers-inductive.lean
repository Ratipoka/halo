/-!
# Binary numbers as an inductive type

Natural numbers are represented by binary numerals `Bin`, built from `zero` by
two operations: `double b` (the numeral `2b`) and `doubleOne b` (the numeral
`2b + 1`). The representation is not unique: `double zero` and `zero` both
denote `0`, and so do any numerals with leading zeros.

To be proven:
* the increment function adds one to the denoted number,
* converting a natural number to a binary numeral and back gives the same number,
* the normalization function removes leading zeros and is the same as the
  canonical numeral of the denoted number; in particular, two numerals denoting
  the same number have the same normal form.
-/

/-- Binary numerals: `zero` denotes `0`, `double b` denotes twice the value of `b`
and `doubleOne b` denotes twice the value of `b` plus one. -/
inductive Bin where
  | zero : Bin
  | double : Bin → Bin
  | doubleOne : Bin → Bin

/-- The natural number denoted by a binary numeral. -/
def toNat : Bin → Nat
  | .zero => 0
  | .double b => 2 * toNat b
  | .doubleOne b => 2 * toNat b + 1

/-- Add one to a binary numeral. -/
def incr : Bin → Bin
  | .zero => .doubleOne .zero
  | .double b => .doubleOne b
  | .doubleOne b => .double (incr b)

/-- The canonical binary numeral of a natural number, obtained by repeatedly
dividing by two and recording the remainders. -/
def fromNat (n : Nat) : Bin :=
  if h : n = 0 then .zero
  else if n % 2 = 0 then .double (fromNat (n / 2))
  else .doubleOne (fromNat (n / 2))
termination_by n
decreasing_by all_goals sorry

/-- Remove the leading zeros of a binary numeral without changing the number it
denotes. -/
def normalize : Bin → Bin
  | .zero => .zero
  | .double b =>
    match normalize b with
    | .zero => .zero
    | nb => .double nb
  | .doubleOne b => .doubleOne (normalize b)

/-- Incrementing a binary numeral increases the denoted number by one. -/
theorem toNat_incr (b : Bin) : toNat (incr b) = toNat b + 1 := by sorry

/-- Converting a natural number to a binary numeral and back returns the number. -/
theorem toNat_fromNat (n : Nat) : toNat (fromNat n) = n := by sorry

/-- Normalization keeps the denoted number. -/
theorem toNat_normalize (b : Bin) : toNat (normalize b) = toNat b := by sorry

/-- Two binary numerals that denote the same number have the same normal form. -/
theorem normalize_unique (a b : Bin) (h : toNat a = toNat b) :
    normalize a = normalize b := by sorry

/-- The normal form of a numeral is the canonical numeral of the number it denotes. -/
theorem normalize_eq_fromNat (b : Bin) : normalize b = fromNat (toNat b) := by sorry
