/-!
# Lists: map and fusion

`myMap` applies a function of natural numbers to every element of a list of
natural numbers. The theorems at the end describe its algebra: the identity
law, fusion of two successive maps into one, the interaction with
concatenation, and the meaning of indexing into a mapped list. They are to be
proved.
-/

/-- Concatenation of two lists: the elements of the first list followed by the elements of the second. -/
def myAppend : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

/-- Applies a function to every element of a list, keeping the order of the elements. -/
def myMap (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x :: myMap f xs

/-- Mapping the identity function leaves a list unchanged. -/
theorem myMap_id (xs : List Nat) : myMap id xs = xs := by
  sorry

/-- Two successive maps are the same as one map with the composed function (fusion). -/
theorem myMap_comp (f g : Nat → Nat) (xs : List Nat) :
    myMap f (myMap g xs) = myMap (f ∘ g) xs := by
  sorry

/-- Mapping a function over a concatenation is the concatenation of the mapped lists. -/
theorem myMap_myAppend (f : Nat → Nat) (xs ys : List Nat) :
    myMap f (myAppend xs ys) = myAppend (myMap f xs) (myMap f ys) := by
  sorry

/-- The element at index `i` of a mapped list is the image of the element at index `i` of the original list, when that element exists. -/
theorem myMap_getElem? (f : Nat → Nat) (xs : List Nat) (i : Nat) :
    (myMap f xs)[i]? = Option.map f (xs[i]?) := by
  sorry
