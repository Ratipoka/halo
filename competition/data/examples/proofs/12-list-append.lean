/-!
# Lists: append (proofs)

Complete proofs of the algebraic laws of `myAppend`: identity elements,
associativity, and membership. Same definitions and statements as the exercise
file, with every theorem fully proved.
-/

/-- Concatenation of two lists: the elements of the first list followed by the elements of the second. -/
def myAppend : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

/-- The empty list is a left identity for concatenation. -/
theorem nil_myAppend (xs : List Nat) : myAppend [] xs = xs := by
  rfl

/-- The empty list is a right identity for concatenation. -/
theorem myAppend_nil (xs : List Nat) : myAppend xs [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [myAppend, ih]

/-- Concatenation is associative. -/
theorem myAppend_assoc (xs ys zs : List Nat) :
    myAppend (myAppend xs ys) zs = myAppend xs (myAppend ys zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [myAppend, ih]

/-- An element belongs to a concatenation exactly when it belongs to one of the two lists. -/
theorem mem_myAppend (x : Nat) (xs ys : List Nat) :
    x ∈ myAppend xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp [myAppend]
  | cons y xs ih =>
    simp [myAppend, ih, or_assoc]
