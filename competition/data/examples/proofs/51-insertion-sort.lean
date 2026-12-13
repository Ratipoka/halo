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

/-- Inserting `x` into `ys` only rearranges the elements of `x :: ys`. -/
theorem insertSorted_perm (x : Nat) (ys : List Nat) :
    List.Perm (insertSorted x ys) (x :: ys) := by
  induction ys with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

/-- Inserting an element into a sorted list gives a sorted list. -/
theorem insertSorted_sorted (x : Nat) (ys : List Nat)
    (h : List.Pairwise (· ≤ ·) ys) :
    List.Pairwise (· ≤ ·) (insertSorted x ys) := by
  induction ys with
  | nil => simp [insertSorted]
  | cons y ys ih2 =>
    have hy : List.Pairwise (· ≤ ·) (y :: ys) := h
    rw [List.pairwise_cons] at h
    simp only [insertSorted]
    split
    · rename_i hxy
      rw [List.pairwise_cons]
      refine ⟨?_, hy⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hxy
      · exact Nat.le_trans hxy (h.1 a ha)
    · rename_i hxy
      rw [List.pairwise_cons]
      refine ⟨?_, ih2 h.2⟩
      intro a ha
      have hmem := (insertSorted_perm x ys).mem_iff.mp ha
      rcases List.mem_cons.mp hmem with rfl | ha'
      · omega
      · exact h.1 a ha'

/-- The output of insertion sort is sorted in non-decreasing order. -/
theorem insertionSort_sorted (xs : List Nat) :
    List.Pairwise (· ≤ ·) (insertionSort xs) := by
  induction xs with
  | nil => simp [insertionSort]
  | cons x xs ih =>
    simp only [insertionSort]
    exact insertSorted_sorted x _ ih

/-- The inserted element belongs to the resulting list. -/
theorem mem_insertSorted (x : Nat) (ys : List Nat) :
    x ∈ insertSorted x ys :=
  (insertSorted_perm x ys).mem_iff.mpr (List.mem_cons_self)

/-- The output of insertion sort is a rearrangement of the input. -/
theorem insertionSort_perm (xs : List Nat) :
    List.Perm (insertionSort xs) xs := by
  induction xs with
  | nil => simp [insertionSort]
  | cons x xs ih =>
    simp only [insertionSort]
    exact (insertSorted_perm x _).trans (List.Perm.cons x ih)

/-- Sorting an already sorted list returns the same list. -/
theorem insertionSort_of_sorted (xs : List Nat)
    (h : List.Pairwise (· ≤ ·) xs) :
    insertionSort xs = xs := by
  induction xs with
  | nil => simp [insertionSort]
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    simp only [insertionSort]
    rw [ih h.2]
    have key : insertSorted x xs = x :: xs := by
      cases xs with
      | nil => simp [insertSorted]
      | cons y ys => simp [insertSorted, h.1 y (by simp)]
    exact key
