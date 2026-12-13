/-!
# Lists: append

Concatenation of lists of natural numbers, defined by recursion on the first
list. The theorems at the end state the algebraic laws of concatenation (the
empty list is a neutral element on both sides, and concatenation is
associative) and how membership interacts with it. They are to be proved.
-/

/-- Concatenation of two lists: the elements of the first list followed by the elements of the second. -/
def myAppend : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

/-- The empty list is a left identity for concatenation. -/
theorem nil_myAppend (xs : List Nat) : myAppend [] xs = xs := by
  sorry

/-- The empty list is a right identity for concatenation. -/
theorem myAppend_nil (xs : List Nat) : myAppend xs [] = xs := by
  sorry

/-- Concatenation is associative. -/
theorem myAppend_assoc (xs ys zs : List Nat) :
    myAppend (myAppend xs ys) zs = myAppend xs (myAppend ys zs) := by
  sorry

/-- An element belongs to a concatenation exactly when it belongs to one of the two lists. -/
theorem mem_myAppend (x : Nat) (xs ys : List Nat) :
    x ∈ myAppend xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  sorry
