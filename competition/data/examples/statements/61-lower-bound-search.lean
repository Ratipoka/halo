/-!
# Lower bound search in a sorted array

Given a sorted array `a` of natural numbers and a value `target`, the lower bound
is the first index `i` such that `a[i] ≥ target`. If every element is smaller
than `target`, the lower bound is the size of the array. Unlike ordinary binary
search, the lower bound is well defined even when the target does not occur, and
it is the position where `target` would be inserted to keep the array sorted.

The search narrows a window `[lo, hi)`, starting from the whole array. It inspects
the middle position `mid`: if `a[mid] < target` the window becomes `(mid, hi)`,
otherwise it becomes `[lo, mid)`. The window shrinks until it is empty, and then its
left end is the answer.

The window is passed together with the proof `hi ≤ a.size`, so every array access
is checked to be in bounds by the type checker.

Termination is part of the exercise: the window must shrink at every recursive
call.

The theorems at the end are to be proven: the answer never exceeds the size of
the array, all elements before the answer are smaller than the target, and all
elements from the answer on are at least the target.
-/

/-- Lower bound search restricted to the window `[lo, hi)` of the array `a`. The middle
element of the window decides which half is searched next, and the left end of the
window is returned once the window is empty. -/
def lowerBoundIn (a : Array Nat) (target : Nat) (lo hi : Nat) (hhi : hi ≤ a.size) : Nat :=
  if h : lo < hi then
    if a[lo + (hi - lo) / 2] < target then
      lowerBoundIn a target (lo + (hi - lo) / 2 + 1) hi hhi
    else
      lowerBoundIn a target lo (lo + (hi - lo) / 2) (by omega)
  else lo
termination_by hi - lo
decreasing_by all_goals sorry

/-- The lower bound of `target` in the whole array `a`: the first index whose element
is at least `target`, or the size of the array if every element is smaller. -/
def lowerBound (a : Array Nat) (target : Nat) : Nat :=
  lowerBoundIn a target 0 a.size (Nat.le_refl _)

/-- The lower bound never exceeds the size of the array. -/
theorem lowerBound_le_size (a : Array Nat) (target : Nat) :
    lowerBound a target ≤ a.size := by
  sorry

/-- In a sorted array, every element strictly before the lower bound is smaller than
the target. -/
theorem lowerBound_prefix_lt (a : Array Nat)
    (hsorted : ∀ (i j : Nat) (hi : i < a.size) (hj : j < a.size), i < j → a[i] ≤ a[j])
    (target : Nat) (j : Nat) (hj : j < lowerBound a target) (hja : j < a.size) :
    a[j] < target := by
  sorry

/-- In a sorted array, every element from the lower bound onwards is at least the
target. -/
theorem lowerBound_suffix_ge (a : Array Nat)
    (hsorted : ∀ (i j : Nat) (hi : i < a.size) (hj : j < a.size), i < j → a[i] ≤ a[j])
    (target : Nat) (j : Nat) (hj : lowerBound a target ≤ j) (hja : j < a.size) :
    target ≤ a[j] := by
  sorry
