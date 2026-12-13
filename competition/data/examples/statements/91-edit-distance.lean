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
recursive description. Every theorem is left as `sorry`; the complete development
is in the matching proofs file.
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
  all_goals sorry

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

/-- The table gives the recursive edit distance. -/
theorem editDP_eq_rec (xs ys : List Char) : editDP xs ys = editRec xs ys :=
  by sorry

/-- The distance between a string and itself is zero. -/
theorem editDP_self (xs : List Char) : editDP xs xs = 0 :=
  by sorry

/-- The distance is symmetric. -/
theorem editDP_symm (xs ys : List Char) : editDP xs ys = editDP ys xs :=
  by sorry

/-- The triangle inequality: going from `xs` to `zs` directly is never more expensive
than going through an intermediate string `ys`. -/
theorem editDP_triangle (xs ys zs : List Char) :
    editDP xs zs ≤ editDP xs ys + editDP ys zs :=
  by sorry

/-- The distance is at most the length of the longer of the two strings. -/
theorem editDP_le_max (xs ys : List Char) :
    editDP xs ys ≤ max xs.length ys.length :=
  by sorry
