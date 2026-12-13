/-!
Prefix sums of an array.

For an array `a` of naturals, the prefix sum array `p` has one more entry than
`a`, and `p[i]` is the sum `a[0] + ... + a[i - 1]` (so `p[0] = 0`). The array is
built by a loop that runs through `a` from left to right, keeping a running total
and pushing each new total onto the output.

The theorems say that `p` has size `a.size + 1`, that the sum of any slice
`a[i..j)` is the difference `p[j] - p[i]` for `i <= j`, and that `p` is
monotone.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file. Termination of the loop is part of the exercise.
-/

/-- Loop that extends the output of running totals. At index `i`, with `acc` the
total of the elements before `i`, it pushes `acc + a[i]` and moves to the next
index. It stops at the end of the array and returns the output. -/
def prefixLoop (a : Array Nat) (i acc : Nat) (out : Array Nat) : Array Nat :=
  if h : i < a.size then prefixLoop a (i + 1) (acc + a[i]) (out.push (acc + a[i])) else out
termination_by a.size - i
decreasing_by sorry

/-- Prefix sums of an array of naturals. Entry `j` of the result is the sum of the
first `j` entries of the input, so the output starts with `0` and has one more
entry than the input. -/
def prefixSums (a : Array Nat) : Array Nat :=
  prefixLoop a 0 0 #[0]

/-- The prefix sum array has one more entry than the input array. -/
theorem prefixSums_size (a : Array Nat) : (prefixSums a).size = a.size + 1 := sorry

/-- The sum of the slice `a[i..j)` is the difference of two prefix sums. -/
theorem prefixSums_diff (a : Array Nat) (i j : Nat) (hij : i ≤ j)
    (hi : i < (prefixSums a).size) (hj : j < (prefixSums a).size) :
    (prefixSums a)[j] - (prefixSums a)[i] = ((a.toList.drop i).take (j - i)).sum := sorry

/-- Prefix sums are monotone, because the entries of the input are natural numbers. -/
theorem prefixSums_monotone (a : Array Nat) (i j : Nat) (hij : i ≤ j)
    (hi : i < (prefixSums a).size) (hj : j < (prefixSums a).size) :
    (prefixSums a)[i] ≤ (prefixSums a)[j] := sorry
