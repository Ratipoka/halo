/-!
Reversing an array in place.

The array is reversed by a loop that swaps the entries `a[i]` and
`a[size - 1 - i]` for `i = 0, 1, ...`, stopping when `i` reaches `size / 2`.
Every swap uses bound proofs, so the loop never reads outside the array.

The theorems say that the loop terminates (the termination argument is part of
the exercise), that the size of the array is unchanged, and that the result is
the list reversal of the input.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- Loop that reverses the part of the array that starts at index `i`. At each
step it exchanges the entries at positions `i` and `size - 1 - i`, then moves to
the next index. It stops once the index passes the middle of the array. -/
def reverseLoop (a : Array Nat) (i : Nat) : Array Nat :=
  if h : i < a.size / 2 then
    reverseLoop (a.swap i (a.size - 1 - i) (by omega) (by omega)) (i + 1)
  else a
termination_by a.size / 2 - i
decreasing_by sorry

/-- Reverses an array of naturals in place by running the swap loop from index `0`. -/
def reverseInPlace (a : Array Nat) : Array Nat :=
  reverseLoop a 0

/-- Reversing an array keeps its size. -/
theorem reverseInPlace_size (a : Array Nat) : (reverseInPlace a).size = a.size := sorry

/-- The in-place reversal produces the list reversal of the original contents. -/
theorem reverseInPlace_toList (a : Array Nat) :
    (reverseInPlace a).toList = a.toList.reverse := sorry
