/-!
# Merge sort on `List Nat` (with a sort key)

Merge sort splits the input into two halves, sorts each half recursively and
merges the two sorted results.

To make stability meaningful on natural numbers, the sort is parameterized by a
key `key : Nat → Nat`: elements are ordered by their key, and elements with equal
keys must keep their original relative order. Choosing `key := id` gives the
ordinary sort on values.

To be proven:
* the output of `mergeSortBy` is sorted by key (`List.Pairwise`),
* the output is a permutation of the input (`List.Perm`),
* the function terminates: both halves are strictly shorter than the input, and
  this argument must be supplied (`decreasing_by`),
* `merge` of two sorted lists is sorted and is a permutation of their append,
* stability: for every key value `k`, the elements with key `k` appear in the
  output in the same relative order as in the input.
-/

/-- Merge two lists, each already sorted by `key`, into one list sorted by `key`.
When the keys of the two current heads are equal, the head of the first list is
taken first. -/
def merge (key : Nat → Nat) (xs ys : List Nat) : List Nat :=
  match xs, ys with
  | [], ys => ys
  | x :: xs', [] => x :: xs'
  | x :: xs', y :: ys' =>
    if key x ≤ key y then x :: merge key xs' (y :: ys')
    else y :: merge key (x :: xs') ys'
termination_by xs.length + ys.length
decreasing_by all_goals sorry

/-- Sort a list by `key` using merge sort: split in two halves, sort each half,
and merge the results. -/
def mergeSortBy (key : Nat → Nat) (l : List Nat) : List Nat :=
  if h : l.length < 2 then l
  else merge key (mergeSortBy key (l.take (l.length / 2)))
    (mergeSortBy key (l.drop (l.length / 2)))
termination_by l.length
decreasing_by all_goals sorry

/-- Merging two lists sorted by key gives a list sorted by key. -/
theorem merge_sorted (key : Nat → Nat) (xs ys : List Nat)
    (hx : List.Pairwise (fun a b => key a ≤ key b) xs)
    (hy : List.Pairwise (fun a b => key a ≤ key b) ys) :
    List.Pairwise (fun a b => key a ≤ key b) (merge key xs ys) := by sorry

/-- Merging two lists gives a rearrangement of their concatenation. -/
theorem merge_perm (key : Nat → Nat) (xs ys : List Nat) :
    List.Perm (merge key xs ys) (xs ++ ys) := by sorry

/-- Merging two lists sorted by key keeps, for each key value, the elements of
that key in their original order. -/
theorem merge_stable (key : Nat → Nat) (xs ys : List Nat) (k : Nat)
    (hx : List.Pairwise (fun a b => key a ≤ key b) xs)
    (hy : List.Pairwise (fun a b => key a ≤ key b) ys) :
    (merge key xs ys).filter (fun x => key x == k)
      = xs.filter (fun x => key x == k) ++ ys.filter (fun x => key x == k) := by sorry

/-- The output of merge sort is sorted by key. -/
theorem mergeSortBy_sorted (key : Nat → Nat) (l : List Nat) :
    List.Pairwise (fun a b => key a ≤ key b) (mergeSortBy key l) := by sorry

/-- The ordinary sort on values: with the identity key the output is sorted. -/
theorem mergeSortBy_id_sorted (l : List Nat) :
    List.Pairwise (· ≤ ·) (mergeSortBy id l) := by sorry

/-- The output of merge sort is a rearrangement of the input. -/
theorem mergeSortBy_perm (key : Nat → Nat) (l : List Nat) :
    List.Perm (mergeSortBy key l) l := by sorry

/-- Stability: for every key value `k`, the elements with key `k` keep their
original relative order. -/
theorem mergeSortBy_stable (key : Nat → Nat) (l : List Nat) (k : Nat) :
    (mergeSortBy key l).filter (fun x => key x == k) = l.filter (fun x => key x == k) := by
  sorry
