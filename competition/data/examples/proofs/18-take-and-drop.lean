/-!
# Lists: take and drop (proofs)

Complete proofs that `myTake` and `myDrop` split a list into two parts that can
be concatenated back, and of the lengths of these parts. Same definitions and
statements as the exercise file, with every theorem fully proved.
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
  induction xs generalizing n with
  | nil => cases n <;> simp [myTake, myDrop, myAppend]
  | cons x xs ih =>
    cases n with
    | zero => simp [myTake, myDrop, myAppend]
    | succ m => simp [myTake, myDrop, myAppend, ih]

/-- The number of elements kept by `myTake` is the smaller of `n` and the length of the list. -/
theorem myLength_take (n : Nat) (xs : List Nat) :
    myLength (myTake n xs) = min n (myLength xs) := by
  induction xs generalizing n with
  | nil => cases n <;> simp [myTake, myLength]
  | cons x xs ih =>
    cases n with
    | zero => simp [myTake, myLength]
    | succ m => simp [myTake, myLength, ih] <;> omega

/-- Dropping the first `n` elements removes exactly `n` elements, or everything if the list is shorter. -/
theorem myLength_drop (n : Nat) (xs : List Nat) :
    myLength (myDrop n xs) = myLength xs - n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [myDrop, myLength]
  | cons x xs ih =>
    cases n with
    | zero => simp [myDrop]
    | succ m => simp [myDrop, myLength, ih] <;> omega
