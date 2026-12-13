/-!
Index of the maximum of a nonempty array.

`argMax a h` returns the position of a largest entry of the nonempty array `a`
of naturals. The argument `h : 0 < a.size` is the proof that the array is
nonempty, so no default value is needed. The search is a loop that walks the
array from left to right and remembers the best position seen so far. The
position is replaced only when a strictly larger entry is found, so the first
occurrence of the maximum is kept.

The theorems say that the returned position is a valid index, that no entry is
larger than the entry at that position, and that every entry before that
position is strictly smaller than the maximum.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file. Termination of the loop is part of the exercise.
-/

/-- Loop that scans the array from index `i` on, keeping the position `best` of the
largest entry seen so far. An entry replaces the current best only if it is
strictly larger. The loop stops at the end of the array. -/
def argMaxLoop (a : Array Nat) (i best : Nat) (hbest : best < a.size) : Nat :=
  if h : i < a.size then
    if a[best] < a[i] then argMaxLoop a (i + 1) i h
    else argMaxLoop a (i + 1) best hbest
  else best
termination_by a.size - i
decreasing_by all_goals sorry

/-- Position of the first largest entry of a nonempty array of naturals. -/
def argMax (a : Array Nat) (h : 0 < a.size) : Nat :=
  argMaxLoop a 1 0 h

/-- The returned position is a valid index of the array. -/
theorem argMax_lt (a : Array Nat) (h : 0 < a.size) : argMax a h < a.size := sorry

/-- No entry of the array is larger than the entry at the returned position. -/
theorem argMax_ge (a : Array Nat) (h : 0 < a.size) (hr : argMax a h < a.size)
    (j : Nat) (hj : j < a.size) : a[j] ≤ a[argMax a h]'hr := sorry

/-- If several entries share the maximum, the returned position is the smallest one:
every entry before it is strictly smaller than the maximum. -/
theorem argMax_first (a : Array Nat) (h : 0 < a.size) (hr : argMax a h < a.size)
    (j : Nat) (hj : j < a.size) (hjr : j < argMax a h) : a[j] < a[argMax a h]'hr := sorry
