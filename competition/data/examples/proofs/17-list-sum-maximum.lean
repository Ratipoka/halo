/-!
# Lists: sum and maximum (proofs)

Complete proofs of the basic properties of `mySum` and `myMaximum`: the sum of
a concatenation, the bounds given by the maximum and by the sum on each
element, and membership of the maximum of a nonempty list. Same definitions and
statements as the exercise file, with every theorem fully proved.
-/

/-- Concatenation of two lists: the elements of the first list followed by the elements of the second. -/
def myAppend : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

/-- The sum of the elements of a list of natural numbers. -/
def mySum : List Nat → Nat
  | [] => 0
  | x :: xs => x + mySum xs

/-- The largest element of a list of natural numbers, with the convention that the empty list has maximum `0`. -/
def myMaximum : List Nat → Nat
  | [] => 0
  | x :: xs => max x (myMaximum xs)

/-- The sum of a concatenation is the sum of the sums of its two parts. -/
theorem mySum_myAppend (xs ys : List Nat) :
    mySum (myAppend xs ys) = mySum xs + mySum ys := by
  induction xs with
  | nil => simp [myAppend, mySum]
  | cons x xs ih =>
    simp [myAppend, mySum, ih] <;> omega

/-- Every element of a list is at most the maximum of the list. -/
theorem le_myMaximum_of_mem (x : Nat) (xs : List Nat) (h : x ∈ xs) :
    x ≤ myMaximum xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    simp only [myMaximum]
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- The maximum of a nonempty list is one of the elements of the list. -/
theorem myMaximum_mem (xs : List Nat) (h : xs ≠ []) :
    myMaximum xs ∈ xs := by
  induction xs with
  | nil => exact absurd rfl h
  | cons y ys ih =>
    simp only [myMaximum]
    cases ys with
    | nil => simp [myMaximum]
    | cons z zs =>
      have hm : myMaximum (z :: zs) ∈ z :: zs := ih (by simp)
      rcases Nat.le_total y (myMaximum (z :: zs)) with hle | hle
      · rw [Nat.max_eq_right hle]
        exact List.mem_cons_of_mem _ hm
      · rw [Nat.max_eq_left hle]
        exact List.mem_cons_self

/-- Every element of a list is at most the sum of the list. -/
theorem le_mySum_of_mem (x : Nat) (xs : List Nat) (h : x ∈ xs) :
    x ≤ mySum xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    simp only [mySum]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega
