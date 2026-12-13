/-!
Building a mapped array by pushing: complete proofs.

This file has the same definitions and theorem statements as the statements
file. The key fact is a loop invariant on lists: when the loop starts at index
`i` with output `out`, it finishes with `out` followed by the image under `f` of
the input entries from index `i` onward. Everything else follows from this by
comparing lists.
-/

/-- Loop that pushes `f a[i]` onto the accumulator `out` for every index `i`
from the current position up to the size of `a`. -/
def mapPushLoop (f : Nat → Nat) (a : Array Nat) (i : Nat) (out : Array Nat) : Array Nat :=
  if h : i < a.size then mapPushLoop f a (i + 1) (out.push (f a[i])) else out
termination_by a.size - i
decreasing_by
  omega

/-- Maps a function over an array of naturals by pushing the transformed entries
one by one onto an initially empty array. -/
def mapPush (f : Nat → Nat) (a : Array Nat) : Array Nat :=
  mapPushLoop f a 0 #[]

/-- Loop invariant: the loop started at index `i` with output `out` ends with the
output followed by the mapped entries from index `i` onward. -/
theorem mapPushLoop_toList (f : Nat → Nat) (a : Array Nat) (i : Nat) (out : Array Nat) :
    (mapPushLoop f a i out).toList = out.toList ++ (a.toList.drop i).map f := by
  rw [mapPushLoop]
  split
  · rename_i h
    rw [mapPushLoop_toList f a (i + 1)]
    rw [List.drop_eq_getElem_cons (i := i) (l := a.toList) (by simp; omega)]
    simp [Array.toList_push]
  · rename_i h
    have hlen : a.toList.length ≤ i := by
      simp
      omega
    rw [List.drop_of_length_le hlen]
    simp
termination_by a.size - i
decreasing_by
  omega

/-- The list of the result is the mapped list of the input. -/
theorem mapPush_toList (f : Nat → Nat) (a : Array Nat) :
    (mapPush f a).toList = a.toList.map f := by
  unfold mapPush
  rw [mapPushLoop_toList]
  simp

/-- The push-based construction agrees with the built-in `Array.map`. -/
theorem mapPush_eq_map (f : Nat → Nat) (a : Array Nat) : mapPush f a = a.map f :=
  Array.toList_inj.mp (by rw [mapPush_toList, Array.toList_map])

/-- Mapping by pushing keeps the number of entries. -/
theorem mapPush_size (f : Nat → Nat) (a : Array Nat) : (mapPush f a).size = a.size := by
  rw [mapPush_eq_map]
  simp

/-- Each entry of the result is the function applied to the corresponding entry of
the input. -/
theorem mapPush_getElem (f : Nat → Nat) (a : Array Nat) (i : Nat) (hi : i < a.size)
    (hi' : i < (mapPush f a).size) :
    (mapPush f a)[i]'hi' = f a[i] := by
  simp [mapPush_eq_map, Array.getElem_map]
