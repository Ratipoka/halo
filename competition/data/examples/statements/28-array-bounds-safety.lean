/-!
Array access justified by proofs instead of runtime checks.

Reading or writing `arr[i]` normally needs a bound check. Here the functions take
explicit proofs `i < arr.size` and `j < arr.size` as arguments, so the accesses
are always in bounds and no default value is needed (no runtime-checked access is used).

The example is a swap of two positions of an `Array Nat`. The theorems say that
swapping preserves the size, that swapping the same two positions twice gives
back the original array, and that the result is a permutation of the input.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- Exchanges the entries at positions `i` and `j` of an array of naturals. The
two bound proofs make both reads and writes safe without runtime checks. -/
def swapAt (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) : Array Nat :=
  let v₁ := a[i]
  let v₂ := a[j]
  let a' := a.set i v₂
  a'.set j v₁ (by rw [Array.size_set]; exact hj)

/-- Swapping two positions does not change the number of entries. -/
theorem swapAt_size (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    (swapAt a i j hi hj).size = a.size := sorry

/-- Swapping the same two positions a second time restores the original array. -/
theorem swapAt_swapAt (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size)
    (hi' : i < (swapAt a i j hi hj).size) (hj' : j < (swapAt a i j hi hj).size) :
    swapAt (swapAt a i j hi hj) i j hi' hj' = a := sorry

/-- A swap only rearranges the entries: the result is a permutation of the input. -/
theorem swapAt_perm (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    (swapAt a i j hi hj).Perm a := sorry
