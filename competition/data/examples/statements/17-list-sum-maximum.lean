/-!
# Lists: sum and maximum

`mySum` adds up the elements of a list of natural numbers, and `myMaximum`
returns their largest element. By convention `myMaximum` returns `0` on the
empty list, which is the smallest natural number. The theorems at the end
state the basic properties of these two functions: the sum of a concatenation,
the bounds that the maximum and the sum give on each element, and the fact that
the maximum of a nonempty list is one of its elements. They are to be proved.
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
  sorry

/-- Every element of a list is at most the maximum of the list. -/
theorem le_myMaximum_of_mem (x : Nat) (xs : List Nat) (h : x ∈ xs) :
    x ≤ myMaximum xs := by
  sorry

/-- The maximum of a nonempty list is one of the elements of the list. -/
theorem myMaximum_mem (xs : List Nat) (h : xs ≠ []) :
    myMaximum xs ∈ xs := by
  sorry

/-- Every element of a list is at most the sum of the list. -/
theorem le_mySum_of_mem (x : Nat) (xs : List Nat) (h : x ∈ xs) :
    x ≤ mySum xs := by
  sorry
