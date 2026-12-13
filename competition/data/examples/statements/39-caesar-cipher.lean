/-
The Caesar cipher on strings.

A Caesar cipher shifts every letter of a text by a fixed number of positions in
the alphabet, wrapping around after the last letter. Here the alphabet is the
26 ASCII letters: lowercase letters wrap among themselves, and so do uppercase
letters. Every other character (digits, spaces, punctuation, accented or
non-ASCII characters) is left exactly as it is. `encode k s` shifts the letters
of `s` by `k` positions, and `decode k s` undoes that shift.

The theorems ask us to check the basic properties of this cipher: decoding
undoes encoding, the length of a text does not change, shifting twice is the
same as shifting once by the sum of the amounts, and characters that are not
letters are untouched.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- Shifts a single character by `k` positions in the ASCII alphabet, wrapping
around within lowercase and within uppercase letters. Any other character is
returned unchanged. -/
def shiftChar (k : Nat) (c : Char) : Char :=
  if c.isLower then Char.ofNat ((c.toNat - 97 + k) % 26 + 97)
  else if c.isUpper then Char.ofNat ((c.toNat - 65 + k) % 26 + 65)
  else c

/-- Encodes a string with the Caesar cipher of shift `k`: every letter is shifted
forward by `k` positions and all other characters are kept. -/
def encode (k : Nat) (s : String) : String :=
  String.ofList (s.toList.map (shiftChar k))

/-- Decodes a string encoded with shift `k`, by shifting every letter backward by
`k` positions. -/
def decode (k : Nat) (s : String) : String :=
  encode (26 - k % 26) s

/-- Decoding with the shift used for encoding gives back the original text. -/
theorem decode_encode (k : Nat) (s : String) : decode k (encode k s) = s := sorry

/-- Encoding does not change the length of a text. -/
theorem encode_length (k : Nat) (s : String) : (encode k s).length = s.length := sorry

/-- Encoding twice is the same as encoding once with the sum of the two shifts. -/
theorem encode_encode (a b : Nat) (s : String) :
    encode a (encode b s) = encode (a + b) s := sorry

/-- A character that is neither a lowercase nor an uppercase ASCII letter is
left unchanged by every shift. -/
theorem shiftChar_non_letter (k : Nat) (c : Char) (h : (c.isLower || c.isUpper) = false) :
    shiftChar k c = c := sorry
