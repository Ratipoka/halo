/-
The Caesar cipher on strings: complete proofs.

This file contains the same definitions and theorem statements as the statements
file, now fully proved. The work is organized in layers. First, characterize when
a character is a lowercase or uppercase ASCII letter by its code point, and show
that shifted letters are again letters with the expected code points. Second,
show that shifting by amounts that agree modulo 26 gives the same character, and
that shifts compose by addition. Third, lift these facts from characters to
lists of characters and then to strings.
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

/-- A character is a lowercase ASCII letter exactly when its code point lies
between `a` and `z`. -/
theorem isLower_iff (c : Char) : c.isLower = true ↔ 97 ≤ c.toNat ∧ c.toNat ≤ 122 := by
  unfold Char.isLower
  simp [← Char.toNat_val, UInt32.le_iff_toNat_le]

/-- A character is an uppercase ASCII letter exactly when its code point lies
between `A` and `Z`. -/
theorem isUpper_iff (c : Char) : c.isUpper = true ↔ 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by
  unfold Char.isUpper
  simp [← Char.toNat_val, UInt32.le_iff_toNat_le]

/-- Code points below 128 are preserved by `Char.ofNat`. -/
theorem ofNat_small_toNat (x : Nat) (h : x < 128) : (Char.ofNat x).toNat = x := by
  have hv : x.isValidChar := by
    unfold Nat.isValidChar
    omega
  unfold Char.ofNat
  simp only [hv, ↓reduceDIte]
  rfl

/-- Shifting a lowercase letter gives the character with the wrapped code point. -/
theorem shiftChar_lower (k : Nat) (c : Char) (h : c.isLower = true) :
    shiftChar k c = Char.ofNat ((c.toNat - 97 + k) % 26 + 97) := by
  simp [shiftChar, h]

/-- Shifting an uppercase letter gives the character with the wrapped code point. -/
theorem shiftChar_upper (k : Nat) (c : Char) (h : c.isLower = false) (h' : c.isUpper = true) :
    shiftChar k c = Char.ofNat ((c.toNat - 65 + k) % 26 + 65) := by
  simp [shiftChar, h, h']

/-- A character that is neither a lowercase nor an uppercase ASCII letter is
left unchanged by every shift. -/
theorem shiftChar_non_letter (k : Nat) (c : Char) (h : (c.isLower || c.isUpper) = false) :
    shiftChar k c = c := by
  have h1 : c.isLower = false := by
    cases hl : c.isLower
    · rfl
    · simp [hl] at h
  have h2 : c.isUpper = false := by
    cases hu : c.isUpper
    · rfl
    · simp [hu] at h
  simp [shiftChar, h1, h2]

/-- Shifting by amounts that agree modulo 26 gives the same character. -/
theorem shiftChar_congr_mod (m n : Nat) (c : Char) (h : m % 26 = n % 26) :
    shiftChar m c = shiftChar n c := by
  by_cases hl : c.isLower = true
  · rw [shiftChar_lower m c hl, shiftChar_lower n c hl]
    congr 1
    omega
  · by_cases hu : c.isUpper = true
    · have hl' : c.isLower = false := by simpa using hl
      rw [shiftChar_upper m c hl' hu, shiftChar_upper n c hl' hu]
      congr 1
      omega
    · have hu' : c.isUpper = false := by simpa using hu
      have hl' : c.isLower = false := by simpa using hl
      rw [shiftChar_non_letter m c (by simp [hl', hu']), shiftChar_non_letter n c (by simp [hl', hu'])]

/-- Shifting by `k` and then by `m` is the same as shifting by `k + m`. -/
theorem shiftChar_shiftChar (a b : Nat) (c : Char) :
    shiftChar a (shiftChar b c) = shiftChar (a + b) c := by
  by_cases hl : c.isLower = true
  · have hr := (isLower_iff c).mp hl
    have hu : c.isUpper = false := by
      cases hu0 : c.isUpper
      · rfl
      · have := (isUpper_iff c).mp hu0
        omega
    have hb : shiftChar b c = Char.ofNat ((c.toNat - 97 + b) % 26 + 97) := shiftChar_lower b c hl
    have hbl : (shiftChar b c).isLower = true := by
      rw [hb, isLower_iff, ofNat_small_toNat _ (by omega)]
      omega
    have hbn : (shiftChar b c).toNat = (c.toNat - 97 + b) % 26 + 97 := by
      rw [hb, ofNat_small_toNat _ (by omega)]
    rw [shiftChar_lower a (shiftChar b c) hbl, hbn, shiftChar_lower (a + b) c hl]
    congr 1
    omega
  · by_cases hu : c.isUpper = true
    · have hr := (isUpper_iff c).mp hu
      have hl' : c.isLower = false := by simpa using hl
      have hb : shiftChar b c = Char.ofNat ((c.toNat - 65 + b) % 26 + 65) :=
        shiftChar_upper b c hl' hu
      have hbu : (shiftChar b c).isUpper = true := by
        rw [hb, isUpper_iff, ofNat_small_toNat _ (by omega)]
        omega
      have hbl : (shiftChar b c).isLower = false := by
        rw [hb]
        cases hx : (Char.ofNat ((c.toNat - 65 + b) % 26 + 65)).isLower
        · rfl
        · have := (isLower_iff _).mp hx
          rw [ofNat_small_toNat _ (by omega)] at this
          omega
      have hbn : (shiftChar b c).toNat = (c.toNat - 65 + b) % 26 + 65 := by
        rw [hb, ofNat_small_toNat _ (by omega)]
      rw [shiftChar_upper a (shiftChar b c) hbl hbu, hbn, shiftChar_upper (a + b) c hl' hu]
      congr 1
      omega
    · have hu' : c.isUpper = false := by simpa using hu
      have hl' : c.isLower = false := by simpa using hl
      rw [shiftChar_non_letter b c (by simp [hl', hu']),
        shiftChar_non_letter a c (by simp [hl', hu']),
        shiftChar_non_letter (a + b) c (by simp [hl', hu'])]

/-- Shifting by `26 - k % 26` after shifting by `k` gives back the character. -/
theorem shiftChar_inverse (k : Nat) (c : Char) :
    shiftChar (26 - k % 26) (shiftChar k c) = c := by
  rw [shiftChar_shiftChar]
  have h0 : (26 - k % 26 + k) % 26 = 0 := by omega
  rw [shiftChar_congr_mod (26 - k % 26 + k) 0 c (by omega)]
  by_cases hl : c.isLower = true
  · rw [shiftChar_lower 0 c hl]
    have hr := (isLower_iff c).mp hl
    have : (c.toNat - 97 + 0) % 26 + 97 = c.toNat := by omega
    rw [this, Char.ofNat_toNat]
  · by_cases hu : c.isUpper = true
    · have hl' : c.isLower = false := by simpa using hl
      rw [shiftChar_upper 0 c hl' hu]
      have hr := (isUpper_iff c).mp hu
      have : (c.toNat - 65 + 0) % 26 + 65 = c.toNat := by omega
      rw [this, Char.ofNat_toNat]
    · have hu' : c.isUpper = false := by simpa using hu
      have hl' : c.isLower = false := by simpa using hl
      exact shiftChar_non_letter 0 c (by simp [hl', hu'])

/-- Encoding does not change the length of a text. -/
theorem encode_length (k : Nat) (s : String) : (encode k s).length = s.length := by
  unfold encode
  rw [String.length_ofList, List.length_map, String.length_toList]

/-- Decoding with the shift used for encoding gives back the original text. -/
theorem decode_encode (k : Nat) (s : String) : decode k (encode k s) = s := by
  unfold decode encode
  rw [String.toList_ofList, List.map_map]
  have key : ∀ l : List Char,
      (l.map (shiftChar (26 - k % 26) ∘ shiftChar k)) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, Function.comp_apply, shiftChar_inverse]
      rw [ih]
  rw [key s.toList, String.ofList_toList]

/-- Encoding twice is the same as encoding once with the sum of the two shifts. -/
theorem encode_encode (a b : Nat) (s : String) :
    encode a (encode b s) = encode (a + b) s := by
  unfold encode
  rw [String.toList_ofList, List.map_map]
  have key : ∀ l : List Char,
      (l.map (shiftChar a ∘ shiftChar b)) = l.map (shiftChar (a + b)) := by
    intro l
    induction l with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, Function.comp_apply, shiftChar_shiftChar]
      rw [ih]
  rw [key s.toList]
