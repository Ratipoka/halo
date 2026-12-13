/-!
# Longest common subsequence

A subsequence of a list is obtained by deleting some of its elements, keeping
the order of the remaining ones. The longest common subsequence (LCS) of two
lists is a common subsequence of maximal length.

The file contains two ways to compute the length of an LCS of two lists of
natural numbers:

* `lcsNaive` follows the recursive description directly. It looks at the first
  elements of both lists: if they are equal they are matched, otherwise we
  either drop the first element of the first list or the first element of the
  second. It is exponential in general.
* `lcsDP` fills a table bottom-up. Each row of the table is computed from the
  row of the next element of the first list, so the table is filled from the
  end of the lists towards the beginning, one row per element.

The theorems state that the table gives the same value as the recursive
description, that this value is at most the length of each list, and that the
value is the length of a common subsequence, and that no common subsequence is
longer.

This file contains the same definitions and theorem statements as the statements
file, now fully proved. The proof shows that the table computes the recursive
values (through the intermediate list `suffixLcs`), and then derives the bounds
and the common subsequence properties from the recursive description.
-/

/-- The length of a longest common subsequence of two lists, computed by the
recursive description. -/
def lcsNaive : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys =>
    if x = y then lcsNaive xs ys + 1
    else max (lcsNaive (x :: xs) ys) (lcsNaive xs (y :: ys))
termination_by xs ys => xs.length + ys.length
decreasing_by
  all_goals simp
  all_goals omega

/-- One row of the table. `prev` is the row of the lists after the first element of
`xs` (for every suffix of `ys`, the LCS length), and the result is the row of the
lists that also contain `x` in front of `xs`. -/
def nextRow (x : Nat) : List Nat → List Nat → List Nat
  | [], _ => [0]
  | y :: ys, prev =>
    let tailRow := nextRow x ys prev.tail
    (if x = y then prev.tail.headD 0 + 1 else max (prev.headD 0) (tailRow.headD 0)) :: tailRow

/-- The length of a longest common subsequence of `xs` and `ys`, read from the
table that is built from the last element of `xs` to the first. -/
def lcsDP (xs ys : List Nat) : Nat :=
  (xs.foldr (fun x row => nextRow x ys row) (List.replicate (ys.length + 1) 0)).headD 0

/-- The recursive description, read off along a list of the second argument: entry
`k` is the LCS length of `xs` and the `k`-th suffix of `ys`. -/
def suffixLcs (xs : List Nat) : List Nat → List Nat
  | [] => [lcsNaive xs []]
  | y :: ys => lcsNaive xs (y :: ys) :: suffixLcs xs ys

/-- The LCS of a list and the empty list is empty. -/
theorem lcsNaive_nil_right (xs : List Nat) : lcsNaive xs [] = 0 := by
  cases xs <;> simp [lcsNaive]

/-- The first entry of `suffixLcs` is the LCS length. -/
theorem suffixLcs_head (xs ys : List Nat) : (suffixLcs xs ys).headD 0 = lcsNaive xs ys := by
  cases ys with
  | nil => simp [suffixLcs, lcsNaive_nil_right]
  | cons y ys => simp [suffixLcs]

/-- One step of the table reproduces the recursive values for `x :: xs`. -/
theorem nextRow_suffixLcs (x : Nat) (xs : List Nat) : ∀ ys,
    nextRow x ys (suffixLcs xs ys) = suffixLcs (x :: xs) ys := by
  intro ys
  induction ys with
  | nil =>
    simp [nextRow, suffixLcs, lcsNaive_nil_right]
  | cons y ys ih =>
    have e1 : nextRow x (y :: ys) (suffixLcs xs (y :: ys)) =
        (if x = y then (suffixLcs xs ys).headD 0 + 1
          else max (lcsNaive xs (y :: ys)) ((nextRow x ys (suffixLcs xs ys)).headD 0))
          :: nextRow x ys (suffixLcs xs ys) := by
      simp [nextRow, suffixLcs]
    rw [e1, ih]
    simp only [suffixLcs]
    congr 1
    rw [suffixLcs_head, suffixLcs_head]
    by_cases hxy : x = y
    · subst hxy
      simp [lcsNaive]
    · simp only [lcsNaive, hxy, ↓reduceIte]
      rw [Nat.max_comm]

/-- The row of the empty list of the first argument is made of zeros. -/
theorem base_eq (ys : List Nat) : List.replicate (ys.length + 1) 0 = suffixLcs [] ys := by
  induction ys with
  | nil => simp [suffixLcs, lcsNaive]
  | cons y ys ih =>
    have e : lcsNaive [] (y :: ys) = 0 := by simp [lcsNaive]
    simp only [List.length_cons, suffixLcs]
    rw [e, List.replicate_succ, ih]

/-- The table, built from the last element of `xs` to the first, has the
recursive values. -/
theorem foldr_eq_suffix (ys xs : List Nat) :
    xs.foldr (fun x row => nextRow x ys row) (List.replicate (ys.length + 1) 0) =
      suffixLcs xs ys := by
  induction xs with
  | nil =>
    simp only [List.foldr_nil]
    exact base_eq ys
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih, nextRow_suffixLcs]

/-- The table gives the same length as the recursive description. -/
theorem lcsDP_eq_naive (xs ys : List Nat) : lcsDP xs ys = lcsNaive xs ys := by
  unfold lcsDP
  rw [foldr_eq_suffix ys xs, suffixLcs_head]

/-- The length is at most each list length, for the recursive description. -/
theorem naive_le (xs ys : List Nat) : lcsNaive xs ys ≤ xs.length ∧ lcsNaive xs ys ≤ ys.length := by
  induction xs, ys using lcsNaive.induct with
  | case1 ys => simp [lcsNaive]
  | case2 x xs => simp [lcsNaive]
  | case3 xs y ys ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : lcsNaive (y :: xs) (y :: ys) = lcsNaive xs ys + 1 := by
      simp [lcsNaive]
    rw [e]
    simp only [List.length_cons]
    exact ⟨by omega, by omega⟩
  | case4 x xs y ys h ih1 ih2 =>
    simp only [lcsNaive, h, ↓reduceIte, List.length_cons]
    rw [Nat.max_def]
    obtain ⟨a1, a2⟩ := ih1
    obtain ⟨b1, b2⟩ := ih2
    split
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩

/-- The common subsequence length is at most the length of each list. -/
theorem lcsDP_le_min (xs ys : List Nat) : lcsDP xs ys ≤ min xs.length ys.length := by
  rw [lcsDP_eq_naive]
  exact Nat.le_min.mpr (naive_le xs ys)

/-- A common subsequence of the length of the recursive description exists. -/
theorem naive_exists (xs ys : List Nat) :
    ∃ s, List.Sublist s xs ∧ List.Sublist s ys ∧ s.length = lcsNaive xs ys := by
  induction xs, ys using lcsNaive.induct with
  | case1 ys => exact ⟨[], List.nil_sublist _, List.nil_sublist _, by simp [lcsNaive]⟩
  | case2 x xs => exact ⟨[], List.nil_sublist _, List.nil_sublist _, by simp [lcsNaive]⟩
  | case3 xs y ys ih =>
    obtain ⟨s, h1, h2, h3⟩ := ih
    refine ⟨y :: s, List.Sublist.cons_cons y h1, List.Sublist.cons_cons y h2, ?_⟩
    simp [lcsNaive, h3]
  | case4 x xs y ys h ih1 ih2 =>
    simp only [lcsNaive, h, ↓reduceIte]
    rw [Nat.max_def]
    split
    · obtain ⟨s, h1, h2, h3⟩ := ih2
      exact ⟨s, List.Sublist.cons x h1, h2, h3⟩
    · obtain ⟨s, h1, h2, h3⟩ := ih1
      exact ⟨s, h1, List.Sublist.cons y h2, h3⟩

/-- There is a common subsequence of length `lcsDP xs ys`. -/
theorem lcs_exists (xs ys : List Nat) :
    ∃ s, List.Sublist s xs ∧ List.Sublist s ys ∧ s.length = lcsDP xs ys := by
  rw [lcsDP_eq_naive]
  exact naive_exists xs ys

/-- No common subsequence is longer than the recursive value. -/
theorem naive_max (xs ys : List Nat) : ∀ s, List.Sublist s xs → List.Sublist s ys →
    s.length ≤ lcsNaive xs ys := by
  induction xs, ys using lcsNaive.induct with
  | case1 ys =>
    intro s hx _
    rw [List.sublist_nil] at hx
    subst hx
    simp [lcsNaive]
  | case2 x xs =>
    intro s _ hy
    rw [List.sublist_nil] at hy
    subst hy
    simp [lcsNaive]
  | case3 xs y ys ih =>
    intro s hx hy
    have e : lcsNaive (y :: xs) (y :: ys) = lcsNaive xs ys + 1 := by
      simp [lcsNaive]
    rw [e]
    rcases List.sublist_cons_iff.mp hx with hx1 | ⟨r1, rfl, hx2⟩
    · rcases List.sublist_cons_iff.mp hy with hy1 | ⟨r2, rfl, hy2⟩
      · have := ih s hx1 hy1
        omega
      · have := ih r2 (List.Sublist.trans (List.sublist_cons_self y r2) hx1) hy2
        simp only [List.length_cons]
        omega
    · rcases List.sublist_cons_iff.mp hy with hy1 | ⟨r2, hr2, hy2⟩
      · have := ih r1 hx2 (List.Sublist.trans (List.sublist_cons_self y r1) hy1)
        simp only [List.length_cons]
        omega
      · obtain rfl := (List.cons.inj hr2).2
        have := ih r1 hx2 hy2
        simp only [List.length_cons]
        omega
  | case4 x xs y ys h ih1 ih2 =>
    intro s hx hy
    simp only [lcsNaive, h, ↓reduceIte]
    rcases List.sublist_cons_iff.mp hy with hy1 | ⟨r, rfl, hy2⟩
    · exact Nat.le_trans (ih1 s hx hy1) (Nat.le_max_left _ _)
    · rcases List.sublist_cons_iff.mp hx with hx1 | ⟨r', hr', hx2⟩
      · exact Nat.le_trans (ih2 (y :: r) hx1 (List.Sublist.cons_cons y hy2))
          (Nat.le_max_right _ _)
      · exact absurd (List.cons.inj hr').1.symm h

/-- No common subsequence of `xs` and `ys` is longer than `lcsDP xs ys`. -/
theorem lcs_maximal (xs ys s : List Nat) (hx : List.Sublist s xs) (hy : List.Sublist s ys) :
    s.length ≤ lcsDP xs ys := by
  rw [lcsDP_eq_naive]
  exact naive_max xs ys s hx hy
