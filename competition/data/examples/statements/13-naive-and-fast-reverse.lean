/-!
# Lists: naive and fast reverse

Two ways of reversing a list of natural numbers:

- `naiveReverse` reverses the tail and appends the head at the end. Each step
  costs a full append, so it is quadratic in the length of the list.
- `fastReverse` is linear: it moves the elements one by one onto an
  accumulator, which ends up holding the reversed list.

The theorems at the end state that both versions compute the same list, and
the usual laws of reversal (involution, and the reversal of a concatenation).
They are to be proved.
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

/-- The naive and the fast reversal return the same list. -/
theorem naive_eq_fast (xs : List Nat) : naiveReverse xs = fastReverse xs := by
  sorry

/-- Reversing twice with the naive method gives back the original list. -/
theorem naiveReverse_naiveReverse (xs : List Nat) :
    naiveReverse (naiveReverse xs) = xs := by
  sorry

/-- Reversing twice with the fast method gives back the original list. -/
theorem fastReverse_fastReverse (xs : List Nat) :
    fastReverse (fastReverse xs) = xs := by
  sorry

/-- The naive reversal of a concatenation is the concatenation of the reversed lists, in swapped order. -/
theorem naiveReverse_myAppend (xs ys : List Nat) :
    naiveReverse (myAppend xs ys) = myAppend (naiveReverse ys) (naiveReverse xs) := by
  sorry

/-- The fast reversal of a concatenation is the concatenation of the reversed lists, in swapped order. -/
theorem fastReverse_myAppend (xs ys : List Nat) :
    fastReverse (myAppend xs ys) = myAppend (fastReverse ys) (fastReverse xs) := by
  sorry
