/-!
Building a mapped array by pushing.

`mapPush f a` builds a new array by visiting the entries of `a` from left to
right and pushing `f a[i]` onto an output array that starts empty. The loop
carries the output array as an accumulator and stops when the input index
reaches the size of `a`.

The theorems say that the result has the same size as the input, that its
entry at each valid index is `f` applied to the input entry, and that the
result is exactly the built-in `Array.map f a`.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file. Termination of the loop is part of the exercise.
-/

/-- Loop that pushes `f a[i]` onto the accumulator `out` for every index `i`
from the current position up to the size of `a`. -/
def mapPushLoop (f : Nat → Nat) (a : Array Nat) (i : Nat) (out : Array Nat) : Array Nat :=
  if h : i < a.size then mapPushLoop f a (i + 1) (out.push (f a[i])) else out
termination_by a.size - i
decreasing_by sorry

/-- Maps a function over an array of naturals by pushing the transformed entries
one by one onto an initially empty array. -/
def mapPush (f : Nat → Nat) (a : Array Nat) : Array Nat :=
  mapPushLoop f a 0 #[]

/-- Mapping by pushing keeps the number of entries. -/
theorem mapPush_size (f : Nat → Nat) (a : Array Nat) : (mapPush f a).size = a.size := sorry

/-- Each entry of the result is the function applied to the corresponding entry of
the input. -/
theorem mapPush_getElem (f : Nat → Nat) (a : Array Nat) (i : Nat) (hi : i < a.size)
    (hi' : i < (mapPush f a).size) :
    (mapPush f a)[i]'hi' = f a[i] := sorry

/-- The push-based construction agrees with the built-in `Array.map`. -/
theorem mapPush_eq_map (f : Nat → Nat) (a : Array Nat) : mapPush f a = a.map f := sorry
