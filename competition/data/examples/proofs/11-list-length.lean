/-!
# Lists: length (proofs)

Complete proofs of the length theorems for `myLength`, `myAppend`, `myMap` and
`myReverse`. Same definitions and statements as the exercise file, with every theorem fully proved.
-/

/-- The number of elements of a list of natural numbers. -/
def myLength : List Nat → Nat
  | [] => 0
  | _ :: xs => myLength xs + 1

/-- Concatenation of two lists: the elements of the first list followed by the elements of the second. -/
def myAppend : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

/-- Applies a function to every element of a list, keeping the order of the elements. -/
def myMap (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x :: myMap f xs

/-- Reverses the order of the elements of a list. -/
def myReverse : List Nat → List Nat
  | [] => []
  | x :: xs => myAppend (myReverse xs) [x]

/-- The length of a concatenation is the sum of the lengths of its two parts. -/
theorem myLength_append (xs ys : List Nat) :
    myLength (myAppend xs ys) = myLength xs + myLength ys := by
  induction xs with
  | nil => simp [myAppend, myLength]
  | cons x xs ih =>
    simp [myAppend, myLength, ih] <;> omega

/-- Mapping a function over a list does not change its length. -/
theorem myLength_map (f : Nat → Nat) (xs : List Nat) :
    myLength (myMap f xs) = myLength xs := by
  induction xs with
  | nil => simp [myMap, myLength]
  | cons x xs ih =>
    simp [myMap, myLength, ih]

/-- Reversing a list does not change its length. -/
theorem myLength_reverse (xs : List Nat) :
    myLength (myReverse xs) = myLength xs := by
  induction xs with
  | nil => simp [myReverse, myLength]
  | cons x xs ih =>
    simp [myReverse, myLength_append, myLength, ih] <;> omega
