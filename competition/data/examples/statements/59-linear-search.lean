/-!
# Linear search

Linear search scans an array of natural numbers from left to right and returns
the index of the first element that satisfies a predicate `p : Nat → Bool`, or
`none` when no element does. The scan is written as a recursion on the starting
position `i`, which moves one step to the right at each call until the end of the
array is reached.

Termination is part of the exercise: the recursion must make progress towards the
end of the array.

The theorems at the end are to be proven: a returned index is a genuine match,
every earlier element fails the predicate, and when `none` is returned every
element fails the predicate.
-/

/-- Scan the array `a` from position `i` onwards and return the index of the first
position where the predicate `p` holds. Positions past the end of the array are
never examined, and the result is `none` when the scan reaches the end. -/
def linearSearchFrom (p : Nat → Bool) (a : Array Nat) (i : Nat) : Option Nat :=
  if h : i < a.size then
    if p a[i] then some i else linearSearchFrom p a (i + 1)
  else none
termination_by a.size - i
decreasing_by sorry

/-- Return the index of the first element of the array `a` that satisfies the
predicate `p`, or `none` if no element satisfies it. -/
def linearSearch (p : Nat → Bool) (a : Array Nat) : Option Nat :=
  linearSearchFrom p a 0

/-- If the search returns an index `i`, then `i` is a valid index of `a`, the
element at `i` satisfies the predicate, and every element before `i` does not. -/
theorem linearSearch_some (p : Nat → Bool) (a : Array Nat) (i : Nat)
    (h : linearSearch p a = some i) :
    ∃ hi : i < a.size, p a[i] = true ∧
      ∀ (j : Nat) (hj : j < i), p (a[j]'(Nat.lt_trans hj hi)) = false := by
  sorry

/-- If the search returns `none`, then the predicate fails on every element of the
array. -/
theorem linearSearch_none (p : Nat → Bool) (a : Array Nat)
    (h : linearSearch p a = none) :
    ∀ (i : Nat) (hi : i < a.size), p a[i] = false := by
  sorry
