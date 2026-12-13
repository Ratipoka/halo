/-!
# Lists: naive and fast reverse (proofs)

Complete proofs that the naive (quadratic) and fast (linear) reversals agree,
together with the involution and concatenation laws. Same definitions and
statements as the exercise file, with every theorem fully proved.
-/

/-- Concatenation of two lists: the elements of the first list followed by the elements of the second. -/
def myAppend : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

/-- Quadratic reversal: the reverse of a list is obtained by appending the reversed tail to the singleton list of the head. -/
def naiveReverse : List Nat → List Nat
  | [] => []
  | x :: xs => myAppend (naiveReverse xs) [x]

/-- Helper for the fast reversal: moves the elements of the first list, in order, onto the front of the accumulator. -/
def reverseAux : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => reverseAux xs (x :: acc)

/-- Linear reversal, using an accumulator that collects the elements in reverse order. -/
def fastReverse (xs : List Nat) : List Nat :=
  reverseAux xs []

/-- Concatenation with the empty list on the right does nothing. -/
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

/-- The accumulator version of reversal prepends the reverse of the first list to the accumulator. -/
theorem reverseAux_eq (xs acc : List Nat) :
    reverseAux xs acc = myAppend (naiveReverse xs) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp [reverseAux, naiveReverse, ih, myAppend_assoc, myAppend]

/-- The naive reversal of a concatenation is the concatenation of the reversed lists, in swapped order. -/
theorem naiveReverse_myAppend (xs ys : List Nat) :
    naiveReverse (myAppend xs ys) = myAppend (naiveReverse ys) (naiveReverse xs) := by
  induction xs with
  | nil => simp [myAppend, naiveReverse, myAppend_nil]
  | cons x xs ih =>
    simp [myAppend, naiveReverse, ih, myAppend_assoc]

/-- The naive and the fast reversal return the same list. -/
theorem naive_eq_fast (xs : List Nat) : naiveReverse xs = fastReverse xs := by
  simp [fastReverse, reverseAux_eq, myAppend_nil]

/-- Reversing twice with the naive method gives back the original list. -/
theorem naiveReverse_naiveReverse (xs : List Nat) :
    naiveReverse (naiveReverse xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [naiveReverse, naiveReverse_myAppend, ih, myAppend]

/-- Reversing twice with the fast method gives back the original list. -/
theorem fastReverse_fastReverse (xs : List Nat) :
    fastReverse (fastReverse xs) = xs := by
  rw [← naive_eq_fast (fastReverse xs), ← naive_eq_fast xs]
  exact naiveReverse_naiveReverse xs

/-- The fast reversal of a concatenation is the concatenation of the reversed lists, in swapped order. -/
theorem fastReverse_myAppend (xs ys : List Nat) :
    fastReverse (myAppend xs ys) = myAppend (fastReverse ys) (fastReverse xs) := by
  simp only [← naive_eq_fast]
  exact naiveReverse_myAppend xs ys
