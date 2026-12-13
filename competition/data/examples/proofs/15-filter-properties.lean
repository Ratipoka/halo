/-!
# Lists: filter properties (proofs)

Complete proofs of the properties of `myFilter`: soundness and completeness with
respect to the predicate, order preservation (sublist), the length bound, and
fusion of two filters. Same definitions and statements as the exercise file,
with every theorem fully proved.
-/

/-- The number of elements of a list of natural numbers. -/
def myLength : List Nat → Nat
  | [] => 0
  | _ :: xs => myLength xs + 1

/-- Keeps the elements of a list of natural numbers that satisfy the Boolean predicate `p`, in their original order. -/
def myFilter (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => if p x then x :: myFilter p xs else myFilter p xs

/-- Every element kept by the filter satisfies the predicate. -/
theorem myFilter_satisfies (p : Nat → Bool) (xs : List Nat) (x : Nat)
    (h : x ∈ myFilter p xs) : p x = true := by
  induction xs with
  | nil => simp [myFilter] at h
  | cons y ys ih =>
    by_cases hy : p y = true
    · simp [myFilter, hy] at h
      rcases h with rfl | h
      · exact hy
      · exact ih h
    · simp [myFilter, hy] at h
      exact ih h

/-- Every element of the list that satisfies the predicate is kept by the filter. -/
theorem mem_myFilter_of_satisfies (p : Nat → Bool) (xs : List Nat) (x : Nat)
    (hx : x ∈ xs) (hp : p x = true) : x ∈ myFilter p xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [myFilter, hp]
    · by_cases hy : p y = true
      · simp [myFilter, hy, ih hx]
      · simp [myFilter, hy, ih hx]

/-- The filtered list is a sublist of the original one: it keeps the relative order of the elements. -/
theorem myFilter_sublist (p : Nat → Bool) (xs : List Nat) :
    List.Sublist (myFilter p xs) xs := by
  induction xs with
  | nil => simp [myFilter]
  | cons y ys ih =>
    by_cases hy : p y = true
    · simp only [myFilter, hy, ↓reduceIte]
      exact List.Sublist.cons_cons y ih
    · simp only [myFilter, hy]
      exact List.Sublist.cons y ih

/-- Filtering never makes a list longer. -/
theorem myLength_myFilter_le (p : Nat → Bool) (xs : List Nat) :
    myLength (myFilter p xs) ≤ myLength xs := by
  induction xs with
  | nil => simp [myFilter, myLength]
  | cons y ys ih =>
    by_cases hy : p y = true
    · simp [myFilter, myLength, hy] <;> omega
    · simp [myFilter, myLength, hy] <;> omega

/-- Filtering twice is the same as filtering once with the conjunction of the two predicates. -/
theorem myFilter_myFilter (p q : Nat → Bool) (xs : List Nat) :
    myFilter p (myFilter q xs) = myFilter (fun x => p x && q x) xs := by
  induction xs with
  | nil => simp [myFilter]
  | cons y ys ih =>
    by_cases hq : q y = true <;> by_cases hp : p y = true <;>
      simp [myFilter, hq, hp, ih]
