/-!
# Binary search in a sorted array

Binary search looks for a value `target` in an array `a` of natural numbers that
is sorted in non-decreasing order. It keeps a window `[lo, hi)` of candidate
positions. At each step it inspects the middle position `mid` of the window: if
`a[mid]` is smaller than the target the search continues in the right half, if it
is larger it continues in the left half, and if it is equal the search succeeds.
The window shrinks until it is empty, and then the search returns `none`.

The window is passed together with the proof `hi ≤ a.size`, so every access to
the array is checked to be in bounds by the type checker. The midpoint is
computed as `lo + (hi - lo) / 2`, which cannot overflow.

Termination is part of the exercise, and the window `[lo, hi)` must shrink at
every recursive call.

The theorems at the end are to be proven: a returned index holds the target, a
`none` answer means the target is absent (this uses the sortedness of the array),
and the midpoint always lies inside the window.
-/

/-- Binary search in the window `[lo, hi)` of the array `a`, for the value `target`.
The proof `hhi` guarantees that the window lies inside the array. The result is
the index of a position holding `target`, or `none` if the window does not contain
it. -/
def binarySearchIn (a : Array Nat) (target : Nat) (lo hi : Nat) (hhi : hi ≤ a.size) :
    Option Nat :=
  if h : lo < hi then
    if a[lo + (hi - lo) / 2] < target then
      binarySearchIn a target (lo + (hi - lo) / 2 + 1) hi hhi
    else if a[lo + (hi - lo) / 2] = target then
      some (lo + (hi - lo) / 2)
    else
      binarySearchIn a target lo (lo + (hi - lo) / 2) (by omega)
  else none
termination_by hi - lo
decreasing_by all_goals sorry

/-- Search for `target` in the whole of the sorted array `a`. -/
def binarySearch (a : Array Nat) (target : Nat) : Option Nat :=
  binarySearchIn a target 0 a.size (Nat.le_refl _)

/-- The midpoint of a non-empty window `[lo, hi)` lies inside the window, so the
search never reads outside it and the computation of the midpoint cannot overflow. -/
theorem midpoint_in_window (lo hi : Nat) (h : lo < hi) :
    lo ≤ lo + (hi - lo) / 2 ∧ lo + (hi - lo) / 2 < hi := by
  sorry

/-- If the search returns an index `i`, then `i` is a valid index of the array and
the element stored there is the target. -/
theorem binarySearch_some (a : Array Nat) (target : Nat) (i : Nat)
    (h : binarySearch a target = some i) :
    ∃ hi : i < a.size, a[i] = target := by
  sorry

/-- If the array is sorted and the search returns `none`, then the target does not
occur anywhere in the array. -/
theorem binarySearch_none (a : Array Nat)
    (hsorted : ∀ (i j : Nat) (hi : i < a.size) (hj : j < a.size), i < j → a[i] ≤ a[j])
    (target : Nat) (h : binarySearch a target = none) :
    ∀ (i : Nat) (hi : i < a.size), a[i] ≠ target := by
  sorry
