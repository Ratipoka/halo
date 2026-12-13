/-
Parsing decimal natural numbers from strings.

This file implements the reading side of the decimal notation for natural numbers.
`parseNat` turns a string into a `Nat`. It accepts only non-empty strings made of
decimal digits, and returns `none` as soon as it meets any other character. The
parser works from left to right with an accumulator: each digit multiplies the
value read so far by ten and adds itself. The writing side is the built-in
`toString` on `Nat`, which prints a natural number in decimal notation.

The theorems ask us to check three properties: parsing the decimal form of a
number gives back that number, a successful parse only accepts digit characters,
and the empty string is rejected.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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

/-- Parsing the decimal form of a natural number gives back that number. -/
theorem parseNat_toString (n : Nat) : parseNat (toString n) = some n := sorry

/-- A successful parse only accepts strings whose characters are all decimal
digits. -/
theorem parseNat_digits (s : String) (n : Nat) (h : parseNat s = some n) :
    ∀ c ∈ s.toList, c.isDigit = true := sorry

/-- The empty string does not denote a natural number. -/
theorem parseNat_empty : parseNat "" = none := sorry
