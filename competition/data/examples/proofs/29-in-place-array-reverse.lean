/-!
Reversing an array in place: complete proofs.

This file has the same definitions and theorem statements as the statements
file. The loop is correct because of an invariant that relates the current
array `b` at index `i` to the original array `orig`: the entries outside the
window `[i, size - i)` have already been placed at their final positions, and
the entries inside the window are untouched. The invariant is preserved by each
swap, and when the loop stops it says that `b` is the reversal of `orig`.
-/

/-- Loop that reverses the part of the array that starts at index `i`. At each
step it exchanges the entries at positions `i` and `size - 1 - i`, then moves to
the next index. It stops once the index passes the middle of the array. -/
def reverseLoop (a : Array Nat) (i : Nat) : Array Nat :=
  if h : i < a.size / 2 then
    reverseLoop (a.swap i (a.size - 1 - i) (by omega) (by omega)) (i + 1)
  else a
termination_by a.size / 2 - i
decreasing_by
  simp
  omega

/-- Reverses an array of naturals in place by running the swap loop from index `0`. -/
def reverseInPlace (a : Array Nat) : Array Nat :=
  reverseLoop a 0

/-- Loop invariant for the swap loop. The current array `b` has the size of the
original array `orig`. Inside the window `[i, size - i)` the entries are still the
original ones. Outside the window they are already the reversed entries. -/
def RevInv (orig b : Array Nat) (i : Nat) : Prop :=
  b.size = orig.size ∧
  (∀ k, i ≤ k → k < orig.size - i → b[k]? = orig[k]?) ∧
  (∀ k, k < orig.size → (k < i ∨ orig.size - i ≤ k) → b[k]? = orig[orig.size - 1 - k]?)

/-- The invariant holds before the first swap, when the current array is the original. -/
theorem revInv_init (a : Array Nat) : RevInv a a 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro k _ _
    rfl
  · intro k hk hc
    omega

/-- One swap of the window ends preserves the invariant and moves the index forward. -/
theorem revInv_step (orig b : Array Nat) (i : Nat) (hinv : RevInv orig b i)
    (hi : i < b.size) (hj : b.size - 1 - i < b.size) (h : i < b.size / 2) :
    RevInv orig (b.swap i (b.size - 1 - i) hi hj) (i + 1) := by
  obtain ⟨hs, h1, h2⟩ := hinv
  have hbi : b[i]? = orig[i]? := h1 i (by omega) (by omega)
  have hbj : b[b.size - 1 - i]? = orig[b.size - 1 - i]? :=
    h1 (b.size - 1 - i) (by omega) (by omega)
  refine ⟨by simp [hs], ?_, ?_⟩
  · intro k hk1 hk2
    rw [Array.getElem?_swap]
    split
    · omega
    · split
      · omega
      · exact h1 k (by omega) (by omega)
  · intro k hk hc
    rw [Array.getElem?_swap]
    split
    · rename_i c1
      subst c1
      rw [← Array.getElem?_eq_getElem, hbi, show orig.size - 1 - (b.size - 1 - i) = i by omega]
    · split
      · rename_i c2
        subst c2
        rw [← Array.getElem?_eq_getElem, hbj, hs]
      · rename_i c1 c2
        exact h2 k hk (by omega)

/-- Correctness of the swap loop: if the invariant holds at index `i`, the loop
returns an array of the same size whose entry at each position `k` is the
original entry at position `size - 1 - k`. -/
theorem reverseLoop_correct (orig b : Array Nat) (i : Nat) (hinv : RevInv orig b i) :
    (reverseLoop b i).size = orig.size ∧
    ∀ k, k < orig.size → (reverseLoop b i)[k]? = orig[orig.size - 1 - k]? := by
  rw [reverseLoop]
  split
  · rename_i h
    exact reverseLoop_correct orig _ (i + 1) (revInv_step orig b i hinv (by omega) (by omega) h)
  · rename_i h
    obtain ⟨hs, h1, h2⟩ := hinv
    refine ⟨hs, ?_⟩
    intro k hk
    by_cases hc : k < i ∨ orig.size - i ≤ k
    · exact h2 k hk hc
    · rw [show orig.size - 1 - k = k by omega]
      exact h1 k (by omega) (by omega)
termination_by b.size / 2 - i
decreasing_by
  simp
  omega

/-- Reversing an array keeps its size. -/
theorem reverseInPlace_size (a : Array Nat) : (reverseInPlace a).size = a.size :=
  (reverseLoop_correct a a 0 (revInv_init a)).1

/-- The in-place reversal produces the list reversal of the original contents. -/
theorem reverseInPlace_toList (a : Array Nat) :
    (reverseInPlace a).toList = a.toList.reverse := by
  unfold reverseInPlace
  have hk := (reverseLoop_correct a a 0 (revInv_init a)).2
  have hs := (reverseLoop_correct a a 0 (revInv_init a)).1
  apply List.ext_getElem?
  intro k
  rw [Array.getElem?_toList]
  by_cases hk' : k < a.size
  · rw [hk k hk', List.getElem?_reverse (by rw [Array.length_toList]; exact hk'),
      Array.length_toList, Array.getElem?_toList]
  · rw [List.getElem?_eq_none (by rw [List.length_reverse, Array.length_toList]; omega)]
    rw [Array.getElem?_eq_none (by omega)]
