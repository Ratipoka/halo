/-!
Two sum on a sorted array, by two pointers: complete proofs.

This file has the same definitions and theorem statements as the statements
file. The proofs use a helper `valAt` that reads an entry with a default value
outside the array, so that comparisons can be stated for all indices.

The correctness argument for the "nothing found" case uses an invariant on the
pointers `lo` and `hi`: every pair that lies outside the current window, meaning
its left index is below `lo` or its right index is above `hi`, has a sum different
from the target. Moving `lo` right is safe because the entries are sorted, and
the sum at the pair `(lo, j)` with `j <= hi` is at most the current sum, which is
too small. Moving `hi` left is safe for the symmetric reason.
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
decreasing_by all_goals omega

/-- Searches a sorted array for two distinct positions whose entries add up to
the target, starting with the whole array. -/
def twoSum (a : Array Nat) (target : Nat) : Option (Nat × Nat) :=
  twoSumLoop a target 0 (a.size - 1)

/-- Reads entry `j` of the array, with the value `0` outside the array. Used only
in proofs, to state comparisons at indices that may be out of range. -/
def valAt (a : Array Nat) (j : Nat) : Nat :=
  if h : j < a.size then a[j] else 0

/-- On valid indices, the helper reading function agrees with the array access. -/
theorem valAt_eq (a : Array Nat) (j : Nat) (hj : j < a.size) : valAt a j = a[j] := by
  unfold valAt
  simp [hj]

/-- A pair returned by the scan is a pair of distinct valid positions in increasing
order whose entries add up to the target. -/
theorem twoSumLoop_some (a : Array Nat) (target lo hi i j : Nat)
    (h : twoSumLoop a target lo hi = some (i, j)) :
    i < j ∧ j < a.size ∧ valAt a i + valAt a j = target := by
  rw [twoSumLoop] at h
  split at h
  · rename_i hh
    obtain ⟨hlh, hha⟩ := hh
    split at h
    · rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hlh, hha, ?_⟩
      rw [valAt_eq a lo (by omega), valAt_eq a hi (by omega)]
      exact heq
    · split at h
      · exact twoSumLoop_some a target (lo + 1) hi i j h
      · exact twoSumLoop_some a target lo (hi - 1) i j h
  · cases h
termination_by hi - lo
decreasing_by all_goals omega

/-- Loop invariant for the two-pointer scan. Either the right pointer is inside the
array, or the array is empty. Every pair outside the window `[lo, hi]`, that is,
with left index below `lo` or right index above `hi`, has a sum different from the
target. -/
def TInv (a : Array Nat) (target lo hi : Nat) : Prop :=
  (hi < a.size ∨ a.size = 0) ∧
    ∀ i j, i < j → j < a.size → (i < lo ∨ hi < j) → valAt a i + valAt a j ≠ target

/-- If the scan returns nothing, then under the invariant no pair of the array sums to
the target. The array is sorted, as recorded by `hsort`. -/
theorem twoSumLoop_none (a : Array Nat) (target lo hi : Nat)
    (hsort : ∀ i j, i ≤ j → j < a.size → valAt a i ≤ valAt a j)
    (hinv : TInv a target lo hi)
    (h : twoSumLoop a target lo hi = none) :
    ∀ i j, i < j → j < a.size → valAt a i + valAt a j ≠ target := by
  obtain ⟨hn, hpairs⟩ := hinv
  rw [twoSumLoop] at h
  split at h
  · rename_i hh
    obtain ⟨hlh, hha⟩ := hh
    split at h
    · cases h
    · split at h
      · rename_i hlt
        have hsum : valAt a lo + valAt a hi < target := by
          rw [valAt_eq a lo (by omega), valAt_eq a hi (by omega)]
          exact hlt
        refine twoSumLoop_none a target (lo + 1) hi hsort ⟨by omega, ?_⟩ h
        intro i j hij hj hexc
        by_cases hil : i < lo
        · exact hpairs i j hij hj (Or.inl hil)
        · by_cases hjh : hi < j
          · exact hpairs i j hij hj (Or.inr hjh)
          · have hi' : i = lo := by omega
            subst hi'
            have := hsort j hi (by omega) hha
            omega
      · rename_i hnlt
        have hsum : target < valAt a lo + valAt a hi := by
          rw [valAt_eq a lo (by omega), valAt_eq a hi (by omega)]
          omega
        refine twoSumLoop_none a target lo (hi - 1) hsort ⟨by omega, ?_⟩ h
        intro i j hij hj hexc
        by_cases hil : i < lo
        · exact hpairs i j hij hj (Or.inl hil)
        · by_cases hjh : hi < j
          · exact hpairs i j hij hj (Or.inr hjh)
          · have hj' : j = hi := by omega
            subst hj'
            have := hsort lo i (by omega) (by omega)
            omega
  · rename_i hnot
    intro i j hij hj
    by_cases hil : i < lo
    · exact hpairs i j hij hj (Or.inl hil)
    · by_cases hlh : lo < hi
      · have hhn : hi < a.size := by omega
        exact absurd ⟨hlh, hhn⟩ hnot
      · exact hpairs i j hij hj (Or.inr (by omega))
termination_by hi - lo
decreasing_by all_goals omega

/-- Every pair returned by the search is a pair of distinct valid positions, in
increasing order, whose entries add up to the target. -/
theorem twoSum_some (a : Array Nat) (target i j : Nat) (h : twoSum a target = some (i, j)) :
    ∃ (hi : i < a.size) (hj : j < a.size), i < j ∧ a[i] + a[j] = target := by
  obtain ⟨hij, hj, hsum⟩ := twoSumLoop_some a target 0 (a.size - 1) i j h
  refine ⟨by omega, hj, hij, ?_⟩
  rw [← valAt_eq a i (by omega), ← valAt_eq a j hj]
  exact hsum

/-- If the search returns nothing on a sorted array, no two distinct positions of the
array have entries adding up to the target. -/
theorem twoSum_none (a : Array Nat) (target : Nat)
    (hsort : ∀ i j (hi : i < a.size) (hj : j < a.size), i ≤ j → a[i] ≤ a[j])
    (h : twoSum a target = none) :
    ∀ i j (hi : i < a.size) (hj : j < a.size), i < j → a[i] + a[j] ≠ target := by
  have hs' : ∀ i j, i ≤ j → j < a.size → valAt a i ≤ valAt a j := by
    intro i j hij hj
    rw [valAt_eq a i (by omega), valAt_eq a j hj]
    exact hsort i j (by omega) hj hij
  have hinv : TInv a target 0 (a.size - 1) := by
    refine ⟨?_, ?_⟩
    · by_cases h0 : a.size = 0
      · exact Or.inr h0
      · exact Or.inl (by omega)
    · intro i j _ hj hc
      exfalso
      omega
  intro i j hi hj hij
  rw [← valAt_eq a i hi, ← valAt_eq a j hj]
  exact twoSumLoop_none a target 0 (a.size - 1) hs' hinv h i j hij hj
