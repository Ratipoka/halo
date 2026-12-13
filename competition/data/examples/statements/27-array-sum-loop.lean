/-!
Summing an array with an index loop.

We sum the elements of an `Array Nat` with a tail-recursive loop. The loop walks
an index `i` from left to right and carries an accumulator. The indexing `arr[i]`
is justified by the test `i < arr.size` in the same branch, so no default value
is needed.

The theorems say that the loop computes the sum of the whole array, and that
when the loop is entered at index `i` with accumulator equal to the sum of the
first `i` elements, it finishes with the total sum.

The statements below are proved with `sorry`; the complete development is in the
matching proofs file. Termination of the loop is part of the exercise.
-/

/-- Index loop over an array of naturals. At index `i` it adds `arr[i]` to the
accumulator and moves to the next index, stopping when the index reaches the
size of the array. -/
def sumLoop (arr : Array Nat) (i acc : Nat) : Nat :=
  if h : i < arr.size then sumLoop arr (i + 1) (acc + arr[i]) else acc
termination_by arr.size - i
decreasing_by sorry

/-- Sum of all the elements of an array of naturals, computed by starting the
index loop at position `0` with accumulator `0`. -/
def sumArray (arr : Array Nat) : Nat :=
  sumLoop arr 0 0

/-- The loop computes the sum of the elements of the array. -/
theorem sumArray_eq_sum (arr : Array Nat) : sumArray arr = arr.toList.sum := sorry

/-- Entering the loop at index `i` with accumulator equal to the sum of the first
`i` elements, the loop returns the sum of the whole array. -/
theorem sumLoop_prefix_sum (arr : Array Nat) (i : Nat) :
    sumLoop arr i (arr.toList.take i).sum = arr.toList.sum := sorry
