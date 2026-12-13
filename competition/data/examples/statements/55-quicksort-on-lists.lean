/-!
# Quicksort on `List Nat`

Quicksort takes the head of a non-empty list as the pivot, splits the tail into
the elements smaller than the pivot and the elements not smaller than it, sorts
both parts recursively, and places the pivot between the two sorted parts.

The insertion sort below is included only as a reference: quicksort must agree
with it on every input.

To be proven:
* the output of `quicksort` is sorted (`List.Pairwise (· ≤ ·)`),
* the output is a permutation of the input (`List.Perm`),
* the function terminates: each recursive call is on a list strictly shorter
  than the input, and this argument must be supplied (`decreasing_by`),
* quicksort and insertion sort return the same list on every input.
-/

/-- Insert `x` into the sorted list `ys` so that the result is still sorted. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Sort a list of natural numbers by inserting its elements one by one into the
sorted list built from the rest of the input. -/
def insertionSort : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (insertionSort xs)

/-- The elements of `xs` that are strictly smaller than the pivot `p`. -/
def smaller (p : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun x => decide (x < p))

/-- The elements of `xs` that are not strictly smaller than the pivot `p`. -/
def notSmaller (p : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun x => !decide (x < p))

/-- Quicksort: the head is the pivot, the tail is partitioned into elements below
the pivot and elements not below it, and the two parts are sorted recursively
around the pivot. -/
def quicksort (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | p :: xs => quicksort (smaller p xs) ++ (p :: quicksort (notSmaller p xs))
termination_by l.length
decreasing_by all_goals sorry

/-- The output of quicksort is sorted in non-decreasing order. -/
theorem quicksort_sorted (l : List Nat) :
    List.Pairwise (· ≤ ·) (quicksort l) := by sorry

/-- The output of quicksort is a rearrangement of the input. -/
theorem quicksort_perm (l : List Nat) :
    List.Perm (quicksort l) l := by sorry

/-- Quicksort and insertion sort agree on every input. -/
theorem quicksort_eq_insertionSort (l : List Nat) :
    quicksort l = insertionSort l := by sorry
