/-!
# Insertion sort on `List Nat`

Insertion sort builds a sorted list one element at a time. `insertSorted x ys`
places `x` into an already sorted list `ys` at its correct position, and
`insertionSort` inserts every element of its input into the empty list.

To be proven:
* the output of `insertionSort` is sorted (`List.Pairwise (· ≤ ·)`),
* the output is a permutation of the input (`List.Perm`),
* inserting into a sorted list gives a sorted list that contains the new element,
* sorting a list that is already sorted returns it unchanged.

Termination needs no separate argument: both functions recurse structurally on
their list argument, so Lean accepts them directly.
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

/-- The output of insertion sort is sorted in non-decreasing order. -/
theorem insertionSort_sorted (xs : List Nat) :
    List.Pairwise (· ≤ ·) (insertionSort xs) := by sorry

/-- The output of insertion sort is a rearrangement of the input. -/
theorem insertionSort_perm (xs : List Nat) :
    List.Perm (insertionSort xs) xs := by sorry

/-- Inserting an element into a sorted list gives a sorted list. -/
theorem insertSorted_sorted (x : Nat) (ys : List Nat)
    (h : List.Pairwise (· ≤ ·) ys) :
    List.Pairwise (· ≤ ·) (insertSorted x ys) := by sorry

/-- The inserted element belongs to the resulting list. -/
theorem mem_insertSorted (x : Nat) (ys : List Nat) :
    x ∈ insertSorted x ys := by sorry

/-- Sorting an already sorted list returns the same list. -/
theorem insertionSort_of_sorted (xs : List Nat)
    (h : List.Pairwise (· ≤ ·) xs) :
    insertionSort xs = xs := by sorry
