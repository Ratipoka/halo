/-!
Summing an array with an index loop: complete proofs.

This file has the same definitions and theorem statements as the statements
file. The loop is proved to add up the elements from its current index onward,
which gives the sum from any starting index and the final result.
-/

/-- Index loop over an array of naturals. At index `i` it adds `arr[i]` to the
accumulator and moves to the next index, stopping when the index reaches the
size of the array. -/
def sumLoop (arr : Array Nat) (i acc : Nat) : Nat :=
  if h : i < arr.size then sumLoop arr (i + 1) (acc + arr[i]) else acc
termination_by arr.size - i
decreasing_by
  omega

/-- Sum of all the elements of an array of naturals, computed by starting the
index loop at position `0` with accumulator `0`. -/
def sumArray (arr : Array Nat) : Nat :=
  sumLoop arr 0 0

/-- Starting at index `i` with accumulator `acc`, the loop returns `acc` plus the
sum of the elements from index `i` onward. This general form implies the
results below. -/
theorem sumLoop_general (arr : Array Nat) (i acc : Nat) :
    sumLoop arr i acc = acc + (arr.toList.drop i).sum := by
  rw [sumLoop]
  split
  · rename_i h
    rw [sumLoop_general arr (i + 1) (acc + arr[i])]
    rw [List.drop_eq_getElem_cons (i := i) (l := arr.toList) (by simp; omega)]
    rw [List.sum_cons]
    rw [Array.getElem_toList]
    omega
  · rename_i h
    have hlen : arr.toList.length ≤ i := by
      simp only [Array.length_toList]
      omega
    rw [List.drop_of_length_le hlen]
    simp
termination_by arr.size - i
decreasing_by
  omega

/-- The loop computes the sum of the elements of the array. -/
theorem sumArray_eq_sum (arr : Array Nat) : sumArray arr = arr.toList.sum := by
  unfold sumArray
  rw [sumLoop_general]
  simp

/-- Entering the loop at index `i` with accumulator equal to the sum of the first
`i` elements, the loop returns the sum of the whole array. -/
theorem sumLoop_prefix_sum (arr : Array Nat) (i : Nat) :
    sumLoop arr i (arr.toList.take i).sum = arr.toList.sum := by
  rw [sumLoop_general]
  rw [← List.sum_append, List.take_append_drop]
