/-!
# Selection sort on `List Nat`

Selection sort repeatedly extracts the smallest remaining element. Here
`minOf m l` computes the smallest element of `m :: l`, and `removeOne x l`
deletes the first occurrence of `x` from `l`. Then `selectionSort` outputs the
minimum of the current list and recurses on what is left.

To be proven:
* the output of `selectionSort` is sorted (`List.Pairwise (· ≤ ·)`),
* the output is a permutation of the input (`List.Perm`),
* the function terminates; the recursive call is on a strictly shorter list,
  and this termination argument must be supplied (`decreasing_by`),
* the extracted minimum is less than or equal to every element that remains.
-/

/-- Delete the first occurrence of `x` from the list, if there is one. -/
def removeOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: removeOne x ys

/-- The smallest element of `m :: l`, where `m` is a candidate minimum. -/
def minOf (m : Nat) : List Nat → Nat
  | [] => m
  | y :: ys => minOf (min m y) ys

/-- Selection sort: output the minimum of the list, then sort what remains
after removing that minimum. -/
def selectionSort (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | x :: xs => minOf x xs :: selectionSort (removeOne (minOf x xs) (x :: xs))
termination_by l.length
decreasing_by sorry

/-- The output of selection sort is sorted in non-decreasing order. -/
theorem selectionSort_sorted (l : List Nat) :
    List.Pairwise (· ≤ ·) (selectionSort l) := by sorry

/-- The output of selection sort is a rearrangement of the input. -/
theorem selectionSort_perm (l : List Nat) :
    List.Perm (selectionSort l) l := by sorry

/-- The minimum extracted in one step is at most every element that remains
in the list after its removal. -/
theorem minOf_le_remaining (x : Nat) (xs : List Nat) :
    ∀ a ∈ removeOne (minOf x xs) (x :: xs), minOf x xs ≤ a := by sorry
