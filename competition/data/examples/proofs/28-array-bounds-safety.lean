/-!
Array access justified by proofs instead of runtime checks: complete proofs.

This file has the same definition and theorem statements as the statements file.
The swap is written with explicit bound proofs, so no runtime-checked or default-valued
access appears. Its properties are proved by showing that it agrees with the library
operation `Array.swap`, which comes with lemmas for size, involution and
permutation.
-/

/-- Exchanges the entries at positions `i` and `j` of an array of naturals. The
two bound proofs make both reads and writes safe without runtime checks. -/
def swapAt (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) : Array Nat :=
  let v₁ := a[i]
  let v₂ := a[j]
  let a' := a.set i v₂
  a'.set j v₁ (by rw [Array.size_set]; exact hj)

/-- The local definition agrees with the library swap on the same arguments. -/
theorem swapAt_eq_swap (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    swapAt a i j hi hj = a.swap i j hi hj := rfl

/-- Swapping two positions does not change the number of entries. -/
theorem swapAt_size (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    (swapAt a i j hi hj).size = a.size := by
  rw [swapAt_eq_swap]
  simp

/-- Swapping the same two positions a second time restores the original array. -/
theorem swapAt_swapAt (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size)
    (hi' : i < (swapAt a i j hi hj).size) (hj' : j < (swapAt a i j hi hj).size) :
    swapAt (swapAt a i j hi hj) i j hi' hj' = a :=
  Array.swap_swap hi hj

/-- A swap only rearranges the entries: the result is a permutation of the input. -/
theorem swapAt_perm (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    (swapAt a i j hi hj).Perm a := by
  rw [swapAt_eq_swap]
  exact Array.swap_perm hi hj
