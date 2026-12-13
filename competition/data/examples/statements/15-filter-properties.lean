/-!
# Lists: filter properties

`myFilter p xs` keeps the elements of `xs` for which the Boolean predicate `p`
returns `true`, in their original order. The theorems at the end state what
that means: every kept element satisfies the predicate, every satisfying
element is kept, the result is a sublist of the input, it is never longer than
the input, and two successive filters merge into one filter with a conjunction
of the predicates. They are to be proved.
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
  sorry

/-- Every element of the list that satisfies the predicate is kept by the filter. -/
theorem mem_myFilter_of_satisfies (p : Nat → Bool) (xs : List Nat) (x : Nat)
    (hx : x ∈ xs) (hp : p x = true) : x ∈ myFilter p xs := by
  sorry

/-- The filtered list is a sublist of the original one: it keeps the relative order of the elements. -/
theorem myFilter_sublist (p : Nat → Bool) (xs : List Nat) :
    List.Sublist (myFilter p xs) xs := by
  sorry

/-- Filtering never makes a list longer. -/
theorem myLength_myFilter_le (p : Nat → Bool) (xs : List Nat) :
    myLength (myFilter p xs) ≤ myLength xs := by
  sorry

/-- Filtering twice is the same as filtering once with the conjunction of the two predicates. -/
theorem myFilter_myFilter (p q : Nat → Bool) (xs : List Nat) :
    myFilter p (myFilter q xs) = myFilter (fun x => p x && q x) xs := by
  sorry
