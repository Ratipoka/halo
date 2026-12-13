/-!
# Edit distance (Levenshtein distance)

The edit distance between two strings is the smallest number of single-character
operations (insert a character, delete a character, or replace a character by
another one) that turns the first string into the second. Strings are lists of
characters.

The recursive description looks at the first characters of both strings: if they
are equal, they can be matched for free; otherwise one of the three operations is
applied, which costs one unit.

The code below computes the same number with a dynamic programming table. The
table is built one row per character of the first string, from its last character
to its first one; each row stores the distances from that suffix to all suffixes
of the second string.

The theorems state that this distance is a metric: it is zero between a string and
itself, it is symmetric, it satisfies the triangle inequality, and it is at most the
length of the longer string. They also state that the table value equals the
recursive description.

This file contains the same definitions and theorem statements as the statements
file, now fully proved.
-/

/-- The edit distance between two lists of characters, by the recursive description. -/
def editRec : List Char → List Char → Nat
  | [], ys => ys.length
  | x :: xs, [] => (x :: xs).length
  | x :: xs, y :: ys =>
    if x = y then editRec xs ys
    else 1 + min (editRec xs (y :: ys)) (min (editRec (x :: xs) ys) (editRec xs ys))
termination_by xs ys => xs.length + ys.length
decreasing_by
  all_goals simp
  all_goals omega

/-- The row of the table for the empty prefix: the distance from the empty string to
each suffix of `ys` is the length of that suffix. -/
def emptyRow : List Char → List Nat
  | [] => [0]
  | _ :: ys => ((emptyRow ys).headD 0 + 1) :: emptyRow ys

/-- One row of the table, for the character `x` placed in front of the first string.
`prev` is the row of the first string without `x`; the result is indexed by the
suffixes of `ys`. -/
def editRow (x : Char) : List Char → List Nat → List Nat
  | [], prev => [prev.headD 0 + 1]
  | y :: ys, prev =>
    let tailRow := editRow x ys prev.tail
    (if x = y then prev.tail.headD 0
      else 1 + min (prev.headD 0) (min (tailRow.headD 0) (prev.tail.headD 0))) :: tailRow

/-- The edit distance computed with the dynamic programming table, whose rows are
built from the last character of `xs` to the first one. -/
def editDP (xs ys : List Char) : Nat :=
  (xs.foldr (fun x row => editRow x ys row) (emptyRow ys)).headD 0

/-- Recursive equation for two equal first characters. -/
theorem ed_eq_cc (x y : Char) (xs ys : List Char) (h : x = y) :
    editRec (x :: xs) (y :: ys) = editRec xs ys := by
  subst h
  simp [editRec]

/-- Recursive equation for two different first characters. -/
theorem ed_ne_cc (x y : Char) (xs ys : List Char) (h : ¬ x = y) :
    editRec (x :: xs) (y :: ys) =
      1 + min (editRec xs (y :: ys)) (min (editRec (x :: xs) ys) (editRec xs ys)) := by
  simp [editRec, h]

/-- The distance from a list to the empty list is its length. -/
theorem ed_nil_right (xs : List Char) : editRec xs [] = xs.length := by
  cases xs with
  | nil => simp [editRec]
  | cons x xs => simp [editRec]

/-- The distance from the empty list to a list is its length. -/
theorem ed_nil_left (ys : List Char) : editRec [] ys = ys.length := by
  cases ys with
  | nil => simp [editRec]
  | cons y ys => simp [editRec]

/-- The distance from a string to itself is zero. -/
theorem ed_self (xs : List Char) : editRec xs xs = 0 := by
  induction xs with
  | nil => simp [editRec]
  | cons x xs ih =>
    rw [ed_eq_cc x x xs xs rfl]
    exact ih

/-- The recursive distance is symmetric. -/
theorem ed_symm (xs ys : List Char) : editRec xs ys = editRec ys xs := by
  induction xs, ys using editRec.induct with
  | case1 ys => rw [ed_nil_left, ed_nil_right]
  | case2 x xs => rw [ed_nil_right, ed_nil_left]
  | case3 xs y ys ih =>
    rw [ed_eq_cc y y xs ys rfl, ed_eq_cc y y ys xs rfl]
    exact ih
  | case4 x xs y ys h ih1 ih2 ih3 =>
    rw [ed_ne_cc x y xs ys h, ed_ne_cc y x ys xs (Ne.symm h)]
    omega

/-- The recursive distance is at most the length of the longer string. -/
theorem ed_bound (xs ys : List Char) : editRec xs ys ≤ max xs.length ys.length := by
  induction xs, ys using editRec.induct with
  | case1 ys => rw [ed_nil_left]; simp
  | case2 x xs => rw [ed_nil_right]; simp
  | case3 xs y ys ih =>
    rw [ed_eq_cc y y xs ys rfl]
    simp only [List.length_cons]
    omega
  | case4 x xs y ys h ih1 ih2 ih3 =>
    rw [ed_ne_cc x y xs ys h]
    simp only [List.length_cons]
    omega

/-- The distance is at least the difference of the lengths. -/
theorem ed_len_lb (y z : List Char) : (z.length : Int) - y.length ≤ (editRec y z : Int) := by
  induction y, z using editRec.induct with
  | case1 ys => rw [ed_nil_left]; simp
  | case2 x xs =>
    rw [ed_nil_right]
    simp only [List.length_cons, List.length_nil]
    omega
  | case3 xs y ys ih =>
    rw [ed_eq_cc y y xs ys rfl]
    simp only [List.length_cons] at ih ⊢
    push_cast at ih ⊢
    omega
  | case4 x xs y ys h ih1 ih2 ih3 =>
    rw [ed_ne_cc x y xs ys h]
    simp only [List.length_cons] at ih1 ih2 ih3 ⊢
    push_cast at ih1 ih2 ih3 ⊢
    omega

/-- Changing the first string by one character changes the distance by at most one. -/
theorem ed_lip_left (n : Nat) : ∀ (u v : List Char) (a : Char), u.length + v.length ≤ n →
    (editRec (a :: u) v ≤ editRec u v + 1 ∧ editRec u v ≤ editRec (a :: u) v + 1) := by
  induction n with
  | zero =>
    intro u v a hn
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu
    subst hv
    simp [ed_nil_right]
  | succ n ih =>
    intro u v a hn
    cases v with
    | nil =>
      rw [ed_nil_right, ed_nil_right]
      simp only [List.length_cons]
      omega
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        rw [ed_eq_cc a a u v rfl]
        obtain ⟨p1, p2⟩ := ih v u a (by simp at hn; omega)
        have s1 := ed_symm u v
        have s2 := ed_symm u (a :: v)
        omega
      · rw [ed_ne_cc a b u v hab]
        obtain ⟨p1, p2⟩ := ih u v a (by simp at hn; omega)
        obtain ⟨q1, _⟩ := ih v u b (by simp at hn; omega)
        have s1 := ed_symm u v
        have s2 := ed_symm u (b :: v)
        omega

/-- Adding a character to the first string changes the distance by at most one. -/
theorem ed_lip_left_all (u v : List Char) (a : Char) :
    (editRec (a :: u) v ≤ editRec u v + 1 ∧ editRec u v ≤ editRec (a :: u) v + 1) :=
  ed_lip_left _ u v a (Nat.le_refl _)

/-- Adding a character to the second string changes the distance by at most one. -/
theorem ed_lip_right_all (u v : List Char) (b : Char) :
    (editRec u (b :: v) ≤ editRec u v + 1 ∧ editRec u v ≤ editRec u (b :: v) + 1) := by
  have h := ed_lip_left_all v u b
  rw [ed_symm u (b :: v), ed_symm u v]
  exact h

/-- The triangle inequality for the recursive distance, by induction on the total length. -/
theorem ed_triangle_aux (n : Nat) : ∀ (x y z : List Char),
    x.length + y.length + z.length ≤ n → editRec x z ≤ editRec x y + editRec y z := by
  induction n with
  | zero =>
    intro x y z h
    have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hz : z = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx
    subst hy
    subst hz
    simp [ed_nil_left]
  | succ n ih =>
    intro x y z h
    cases x with
    | nil =>
      have hl := ed_len_lb y z
      rw [ed_nil_left, ed_nil_left]
      omega
    | cons a A =>
      cases z with
      | nil =>
        have hl := ed_len_lb y (a :: A)
        rw [ed_symm y (a :: A)] at hl
        rw [ed_nil_right, ed_nil_right]
        simp only [List.length_cons] at hl ⊢
        omega
      | cons c C =>
        cases y with
        | nil =>
          rw [ed_nil_right, ed_nil_left]
          have hb := ed_bound (a :: A) (c :: C)
          simp only [List.length_cons] at hb ⊢
          omega
        | cons b B =>
          have t1 := ih A B C (by simp at h ⊢; omega)
          have t2 := ih A B (c :: C) (by simp at h ⊢; omega)
          have t3 := ih A (b :: B) C (by simp at h ⊢; omega)
          have t4 := ih A (b :: B) (c :: C) (by simp at h ⊢; omega)
          have t5 := ih (a :: A) B C (by simp at h ⊢; omega)
          have t6 := ih (a :: A) B (c :: C) (by simp at h ⊢; omega)
          have t7 := ih (a :: A) (b :: B) C (by simp at h ⊢; omega)
          have L1 := ed_lip_left_all A B a
          have L2 := ed_lip_right_all A B b
          have L3 := ed_lip_left_all A C a
          have L4 := ed_lip_right_all A C c
          have L5 := ed_lip_left_all B C b
          have L6 := ed_lip_right_all B C c
          have L7 := ed_lip_left_all A (b :: B) a
          have L8 := ed_lip_left_all A (c :: C) a
          have L9 := ed_lip_left_all B (c :: C) b
          have L10 := ed_lip_right_all (a :: A) B b
          have L11 := ed_lip_right_all (a :: A) C c
          have L12 := ed_lip_right_all (b :: B) C c
          by_cases hab : a = b
          · by_cases hbc : b = c
            · by_cases hac : a = c
              · have hp := ed_eq_cc a b A B hab
                have hq := ed_eq_cc b c B C hbc
                have hr := ed_eq_cc a c A C hac
                omega
              · exact absurd (hab.trans hbc) hac
            · by_cases hac : a = c
              · exact absurd (hab.symm.trans hac) hbc
              · have hp := ed_eq_cc a b A B hab
                have hq := ed_ne_cc b c B C hbc
                have hr := ed_ne_cc a c A C hac
                omega
          · by_cases hbc : b = c
            · by_cases hac : a = c
              · exact absurd (hac.trans hbc.symm) hab
              · have hp := ed_ne_cc a b A B hab
                have hq := ed_eq_cc b c B C hbc
                have hr := ed_ne_cc a c A C hac
                omega
            · by_cases hac : a = c
              · have hp := ed_ne_cc a b A B hab
                have hq := ed_ne_cc b c B C hbc
                have hr := ed_eq_cc a c A C hac
                omega
              · have hp := ed_ne_cc a b A B hab
                have hq := ed_ne_cc b c B C hbc
                have hr := ed_ne_cc a c A C hac
                omega
/-- The recursive distances from `xs` to all suffixes of `ys`, as a row of the table. -/
def suffixEd (xs : List Char) : List Char → List Nat
  | [] => [editRec xs []]
  | y :: ys => editRec xs (y :: ys) :: suffixEd xs ys

/-- The first entry of `suffixEd` is the distance to the whole of `ys`. -/
theorem suffixEd_head (xs ys : List Char) : (suffixEd xs ys).headD 0 = editRec xs ys := by
  cases ys with
  | nil => simp [suffixEd]
  | cons y ys => simp [suffixEd]

/-- The initial row of the table is the row of the empty string. -/
theorem emptyRow_eq (ys : List Char) : emptyRow ys = suffixEd [] ys := by
  induction ys with
  | nil => simp [emptyRow, suffixEd, ed_nil_left]
  | cons y ys ih =>
    show ((emptyRow ys).headD 0 + 1) :: emptyRow ys = editRec [] (y :: ys) :: suffixEd [] ys
    rw [ih, suffixEd_head, ed_nil_left, ed_nil_left]
    simp

/-- One row of the table, for the character `x` in front of `xs`, is the row of `x :: xs`. -/
theorem editRow_suffix (x : Char) (xs : List Char) : ∀ ys,
    editRow x ys (suffixEd xs ys) = suffixEd (x :: xs) ys := by
  intro ys
  induction ys with
  | nil =>
    show [(suffixEd xs []).headD 0 + 1] = [editRec (x :: xs) []]
    rw [suffixEd_head, ed_nil_right, ed_nil_right]
    simp
  | cons y ys ih =>
    simp only [editRow, suffixEd, List.tail_cons, List.headD_cons]
    rw [ih, suffixEd_head, suffixEd_head]
    by_cases hxy : x = y
    · subst hxy
      simp [ed_eq_cc x x xs ys rfl]
    · simp [hxy, ed_ne_cc x y xs ys hxy]

/-- Folding the rows over the characters of `xs` gives the row of suffixes. -/
theorem foldr_suffix (ys xs : List Char) :
    xs.foldr (fun x row => editRow x ys row) (emptyRow ys) = suffixEd xs ys := by
  induction xs with
  | nil =>
    simp only [List.foldr_nil]
    exact emptyRow_eq ys
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih, editRow_suffix]

/-- The table gives the recursive edit distance. -/
theorem editDP_eq_rec (xs ys : List Char) : editDP xs ys = editRec xs ys := by
  unfold editDP
  rw [foldr_suffix, suffixEd_head]

/-- The distance between a string and itself is zero. -/
theorem editDP_self (xs : List Char) : editDP xs xs = 0 := by
  rw [editDP_eq_rec, ed_self]

/-- The distance is symmetric. -/
theorem editDP_symm (xs ys : List Char) : editDP xs ys = editDP ys xs := by
  rw [editDP_eq_rec, editDP_eq_rec, ed_symm]

/-- The triangle inequality: going from `xs` to `zs` directly is never more expensive
than going through an intermediate string `ys`. -/
theorem editDP_triangle (xs ys zs : List Char) :
    editDP xs zs ≤ editDP xs ys + editDP ys zs := by
  rw [editDP_eq_rec, editDP_eq_rec, editDP_eq_rec]
  exact ed_triangle_aux _ xs ys zs (Nat.le_refl _)

/-- The distance is at most the length of the longer of the two strings. -/
theorem editDP_le_max (xs ys : List Char) :
    editDP xs ys ≤ max xs.length ys.length := by
  rw [editDP_eq_rec]
  exact ed_bound xs ys
