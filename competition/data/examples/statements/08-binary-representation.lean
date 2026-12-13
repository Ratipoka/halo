/-
Binary representation of natural numbers.

The function `toBits n` lists the binary digits of `n`, least significant digit
first, so that `toBits 6 = [0, 1, 1]` stands for `0 + 2 * (1 + 2 * 1)`. The
function `fromBits` goes back from a list of digits to the number it encodes.
Zero is represented by the empty list.

The theorems ask us to check that the two functions are inverse of each other,
that the digits are always `0` or `1`, that the representation is canonical
(its last digit, the most significant one, is never `0`), and that its length
is `log2 n + 1` for positive `n`.

Every theorem below is left as `sorry`, and so is the termination argument of
`toBits`; the complete development is in the matching proofs file.
-/

/-- The binary digits of a natural number, least significant digit first. Zero
has no digits; otherwise the first digit is the parity of `n`, and the remaining
digits are the binary digits of `n / 2`. -/
def toBits (n : Nat) : List Nat :=
  if _h : n = 0 then []
  else (n % 2) :: toBits (n / 2)
termination_by n
decreasing_by sorry

/-- The number encoded by a list of binary digits, given least significant digit
first. -/
def fromBits : List Nat → Nat
  | [] => 0
  | b :: bs => b + 2 * fromBits bs

/-- Converting a number to binary digits and back gives the number again. -/
theorem fromBits_toBits (n : Nat) : fromBits (toBits n) = n := sorry

/-- Every binary digit produced by `toBits` is either `0` or `1`. -/
theorem toBits_digit (n : Nat) : ∀ b ∈ toBits n, b = 0 ∨ b = 1 := sorry

/-- The representation is canonical: its most significant digit is never zero,
so no superfluous leading zeros are produced. -/
theorem toBits_last_ne_zero (n : Nat) : (toBits n).getLast? ≠ some 0 := sorry

/-- For a positive number, the number of binary digits is `log2 n + 1`. -/
theorem toBits_length (n : Nat) (h : 0 < n) : (toBits n).length = Nat.log2 n + 1 := sorry
