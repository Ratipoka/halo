/-!
Two sum on a sorted array, by two pointers.

Given an array `a` of naturals sorted in non-decreasing order and a target
value, we look for positions `i < j` with `a[i] + a[j] = target`. The search keeps
two pointers, `lo` starting at the left end and `hi` at the right end. If the sum
at the two pointers equals the target, the pair is returned. If the sum is too
small, the left pointer moves right; if it is too large, the right pointer moves
left. The search stops when the pointers cross or leave the array.

Each array access is justified by the bound test `lo < hi` and `hi < a.size`
in the same branch, so no default value is used. The theorems say that a returned pair is a genuine solution, and
that when nothing is returned, no pair of the sorted array sums to the target.
The termination of the search is part of the exercise.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- Two-pointer scan between positions `lo` (moving right) and `hi` (moving left)
of the array. At each step the sum of the two entries is compared with the
target. The result is the first pair found, or `none` once the pointers no
longer describe a valid pair. -/
def twoSumLoop (a : Array Nat) (target lo hi : Nat) : Option (Nat × Nat) :=
  if h : lo < hi ∧ hi < a.size then
    if a[lo]'(by omega) + a[hi]'(by omega) = target then some (lo, hi)
    else if a[lo]'(by omega) + a[hi]'(by omega) < target then twoSumLoop a target (lo + 1) hi
    else twoSumLoop a target lo (hi - 1)
  else none
termination_by hi - lo
decreasing_by all_goals sorry

/-- Searches a sorted array for two distinct positions whose entries add up to
the target, starting with the whole array. -/
def twoSum (a : Array Nat) (target : Nat) : Option (Nat × Nat) :=
  twoSumLoop a target 0 (a.size - 1)

/-- Every pair returned by the search is a pair of distinct valid positions, in
increasing order, whose entries add up to the target. -/
theorem twoSum_some (a : Array Nat) (target i j : Nat) (h : twoSum a target = some (i, j)) :
    ∃ (hi : i < a.size) (hj : j < a.size), i < j ∧ a[i] + a[j] = target := sorry

/-- If the search returns nothing on a sorted array, no two distinct positions of the
array have entries adding up to the target. -/
theorem twoSum_none (a : Array Nat) (target : Nat)
    (hsort : ∀ i j (hi : i < a.size) (hj : j < a.size), i ≤ j → a[i] ≤ a[j])
    (h : twoSum a target = none) :
    ∀ i j (hi : i < a.size) (hj : j < a.size), i < j → a[i] + a[j] ≠ target := sorry
