/-!
# Lists: length

Lists of natural numbers, built from `[]` and `x :: xs`. This file defines the
length of a list by recursion, together with the list operations whose
interaction with length is studied here: concatenation (`myAppend`),
element-wise transformation (`myMap`) and reversal (`myReverse`).

The theorems at the end state how the length behaves with respect to these
operations. They are to be proved.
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
  sorry

/-- Mapping a function over a list does not change its length. -/
theorem myLength_map (f : Nat → Nat) (xs : List Nat) :
    myLength (myMap f xs) = myLength xs := by
  sorry

/-- Reversing a list does not change its length. -/
theorem myLength_reverse (xs : List Nat) :
    myLength (myReverse xs) = myLength xs := by
  sorry
