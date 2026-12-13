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
longer. Every theorem is left as `sorry`; the complete development is in the
matching proofs file.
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
  all_goals sorry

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

/-- The table gives the same length as the recursive description. -/
theorem lcsDP_eq_naive (xs ys : List Nat) : lcsDP xs ys = lcsNaive xs ys :=
  by sorry

/-- The common subsequence length is at most the length of each list. -/
theorem lcsDP_le_min (xs ys : List Nat) : lcsDP xs ys ≤ min xs.length ys.length :=
  by sorry

/-- There is a common subsequence of length `lcsDP xs ys`. -/
theorem lcs_exists (xs ys : List Nat) :
    ∃ s, List.Sublist s xs ∧ List.Sublist s ys ∧ s.length = lcsDP xs ys :=
  by sorry

/-- No common subsequence of `xs` and `ys` is longer than `lcsDP xs ys`. -/
theorem lcs_maximal (xs ys s : List Nat) (hx : List.Sublist s xs) (hy : List.Sublist s ys) :
    s.length ≤ lcsDP xs ys :=
  by sorry
