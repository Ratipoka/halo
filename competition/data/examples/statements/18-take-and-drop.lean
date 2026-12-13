/-!
# Lists: take and drop

`myTake n xs` returns the first `n` elements of `xs` (or all of them if the
list is shorter), and `myDrop n xs` returns what remains after removing those
first `n` elements. The theorems at the end state how the two functions split
a list: putting the two parts back together gives the original list, and the
lengths of the parts are fixed by the length of the list and by `n`. They are
to be proved.
-/

/-- Concatenation of two lists: the elements of the first list followed by the elements of the second. -/
def myAppend : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

/-- The number of elements of a list of natural numbers. -/
def myLength : List Nat → Nat
  | [] => 0
  | _ :: xs => myLength xs + 1

/-- The first `n` elements of a list of natural numbers, or the whole list if it has fewer than `n` elements. -/
def myTake : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: myTake n xs

/-- The list obtained by removing the first `n` elements, or the empty list if there are fewer than `n` elements. -/
def myDrop : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => myDrop n xs

/-- Taking the first `n` elements followed by dropping them gives back the original list. -/
theorem take_append_drop (n : Nat) (xs : List Nat) :
    myAppend (myTake n xs) (myDrop n xs) = xs := by
  sorry

/-- The number of elements kept by `myTake` is the smaller of `n` and the length of the list. -/
theorem myLength_take (n : Nat) (xs : List Nat) :
    myLength (myTake n xs) = min n (myLength xs) := by
  sorry

/-- Dropping the first `n` elements removes exactly `n` elements, or everything if the list is shorter. -/
theorem myLength_drop (n : Nat) (xs : List Nat) :
    myLength (myDrop n xs) = myLength xs - n := by
  sorry
