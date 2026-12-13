/-!
# Bubble sort on `Array Nat`

Bubble sort repeatedly swaps adjacent elements that are out of order. Here the
array is sorted in place by *passes*:

* `bubbleStep a i` compares the entries at positions `i` and `i + 1` and swaps
  them if they are out of order.
* `bubblePass a m` performs the compare-and-swap steps at positions
  `0, 1, …, m - 1` in this order. The effect is that the largest of the first
  `m + 1` entries moves to position `m`.
* `bubblePasses a top k` performs `k` passes with bounds `top, top - 1, …`.
* `bubbleSort a` performs `a.size - 1` passes with decreasing bounds, starting
  from `a.size - 1`. Every definition here recurses structurally, so each one
  terminates.

To be proven:
* the result of `bubbleSort` is sorted (`List.Pairwise (· ≤ ·)` on `toList`),
* the result is a permutation of the input,
* the size of the array is unchanged,
* after `k` passes, the last `k` entries are sorted and occupy the final
  positions, that is, every entry before them is at most each of them.
-/

/-- Compare the entries at positions `i` and `i + 1` of the array and swap them if
the entry at `i` is larger. Positions outside the array leave the array unchanged. -/
def bubbleStep (a : Array Nat) (i : Nat) : Array Nat :=
  if h : i + 1 < a.size then
    if a[i]'(by omega) > a[i + 1]'h then a.swap i (i + 1) (by omega) h else a
  else a

/-- One pass with bound `m`: compare-and-swap steps at positions `0, 1, …, m - 1`,
applied from left to right. -/
def bubblePass (a : Array Nat) : Nat → Array Nat
  | 0 => a
  | m + 1 => bubbleStep (bubblePass a m) m

/-- `k` passes with bounds `top`, `top - 1`, …, `top - k + 1`. -/
def bubblePasses (a : Array Nat) (top : Nat) : Nat → Array Nat
  | 0 => a
  | k + 1 => bubblePasses (bubblePass a top) (top - 1) k

/-- Bubble sort: `a.size - 1` passes with decreasing bounds, so that every pass
leaves the largest remaining entry in its final position. -/
def bubbleSort (a : Array Nat) : Array Nat :=
  bubblePasses a (a.size - 1) (a.size - 1)

/-- Agreement of `getD` with indexing inside the bounds of the list. -/
theorem getD_eq_of_lt (l : List Nat) (j : Nat) (h : j < l.length) :
    l.getD j 0 = l[j] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Reading `getD` after a `set` at position `i` inside the bounds. -/
theorem getD_set (l : List Nat) (i j a : Nat) (hi : i < l.length) :
    (l.set i a).getD j 0 = if i = j then a else l.getD j 0 := by
  by_cases h : i = j
  · subst h
    simp [List.getD_eq_getElem?_getD, hi]
  · simp [List.getD_eq_getElem?_getD, h]

/-- List version of one compare-and-swap step at positions `i` and `i + 1`. -/
def stepL (l : List Nat) (i : Nat) : List Nat :=
  if i + 1 < l.length ∧ l.getD (i + 1) 0 < l.getD i 0 then
    (l.set i (l.getD (i + 1) 0)).set (i + 1) (l.getD i 0)
  else l

/-- List version of a pass with bound `m`. -/
def passL (l : List Nat) : Nat → List Nat
  | 0 => l
  | m + 1 => stepL (passL l m) m

/-- List version of `k` passes with bounds `top`, `top - 1`, …. -/
def passesL (l : List Nat) (top : Nat) : Nat → List Nat
  | 0 => l
  | k + 1 => passesL (passL l top) (top - 1) k

/-- A compare-and-swap step keeps the length of the list. -/
theorem stepL_length (l : List Nat) (i : Nat) :
    (stepL l i).length = l.length := by
  unfold stepL
  split <;> simp [List.length_set]

/-- A compare-and-swap step rearranges the list. -/
theorem stepL_perm (l : List Nat) (i : Nat) :
    List.Perm (stepL l i) l := by
  unfold stepL
  split
  · rename_i h
    have h1 : i < l.length := by omega
    have h2 : i + 1 < l.length := h.1
    rw [getD_eq_of_lt l (i + 1) h2, getD_eq_of_lt l i h1]
    exact List.set_set_perm h1 h2
  · exact List.Perm.refl _

/-- A compare-and-swap step leaves the positions other than `i` and `i + 1` unchanged. -/
theorem stepL_getD_other (l : List Nat) (i p : Nat) (h1 : p ≠ i) (h2 : p ≠ i + 1) :
    (stepL l i).getD p 0 = l.getD p 0 := by
  unfold stepL
  split
  · have hi : i < l.length := by omega
    rw [getD_set _ _ _ _ (by simp [List.length_set]; omega)]
    rw [getD_set _ _ _ _ hi]
    simp [Ne.symm h1, Ne.symm h2]
  · rfl

/-- After a compare-and-swap at `i`, position `i` holds the smaller of the two entries. -/
theorem stepL_getD_i (l : List Nat) (i : Nat) (h : i + 1 < l.length) :
    (stepL l i).getD i 0 = min (l.getD i 0) (l.getD (i + 1) 0) := by
  unfold stepL
  split
  · rename_i hc
    have hi : i < l.length := by omega
    have hlen : i + 1 < (l.set i (l.getD (i + 1) 0)).length := by
      simp only [List.length_set]
      omega
    have hne : ¬ (i + 1 = i) := by omega
    rw [getD_set _ (i + 1) i _ hlen, getD_set l i i _ hi]
    simp only [hne, ↓reduceIte]
    omega
  · omega

/-- After a compare-and-swap at `i`, position `i + 1` holds the larger of the two entries. -/
theorem stepL_getD_succ (l : List Nat) (i : Nat) (h : i + 1 < l.length) :
    (stepL l i).getD (i + 1) 0 = max (l.getD i 0) (l.getD (i + 1) 0) := by
  unfold stepL
  split
  · rename_i hc
    have hi : i < l.length := by omega
    have hlen : i + 1 < (l.set i (l.getD (i + 1) 0)).length := by
      simp only [List.length_set]
      omega
    rw [getD_set _ (i + 1) (i + 1) _ hlen]
    simp only [↓reduceIte]
    omega
  · omega

/-- A pass keeps the length of the list. -/
theorem passL_length (l : List Nat) (m : Nat) :
    (passL l m).length = l.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (stepL (passL l m) m).length = l.length
    rw [stepL_length, ih]

/-- A pass rearranges the list. -/
theorem passL_perm (l : List Nat) (m : Nat) :
    List.Perm (passL l m) l := by
  induction m with
  | zero => exact List.Perm.refl _
  | succ m ih =>
    show List.Perm (stepL (passL l m) m) l
    exact (stepL_perm _ _).trans ih

/-- A pass with bound `m` leaves every position above `m` unchanged. -/
theorem passL_getD_gt (l : List Nat) (m : Nat) :
    ∀ p, m < p → (passL l m).getD p 0 = l.getD p 0 := by
  induction m with
  | zero => intro p _; rfl
  | succ m ih =>
    intro p hp
    show (stepL (passL l m) m).getD p 0 = l.getD p 0
    rw [stepL_getD_other _ _ _ (by omega) (by omega), ih p (by omega)]

/-- After a pass with bound `m`, position `m` holds the maximum of the first `m + 1`
entries of the input. -/
theorem passL_max (l : List Nat) (m : Nat) :
    m < l.length → ∀ j, j ≤ m → l.getD j 0 ≤ (passL l m).getD m 0 := by
  induction m with
  | zero =>
    intro _ j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact Nat.le_refl _
  | succ m ih =>
    intro hm j hj
    have hlenL : m + 1 < (passL l m).length := by
      rw [passL_length]
      exact hm
    have hsucc : (passL l (m + 1)).getD (m + 1) 0
        = max ((passL l m).getD m 0) (l.getD (m + 1) 0) := by
      show (stepL (passL l m) m).getD (m + 1) 0 = _
      rw [stepL_getD_succ _ _ hlenL, passL_getD_gt l m (m + 1) (by omega)]
    rw [hsucc]
    rcases Nat.lt_or_ge j (m + 1) with hlt | hge
    · have := ih (by omega) j (by omega)
      omega
    · have hj' : j = m + 1 := by omega
      subst hj'
      omega

/-- Every entry in the first `m + 1` positions after a pass with bound `m` is an entry
of the input that sits in the first `m + 1` positions. -/
theorem passL_src (l : List Nat) (m : Nat) :
    m < l.length → ∀ i, i ≤ m → ∃ k, k ≤ m ∧ (passL l m).getD i 0 = l.getD k 0 := by
  induction m with
  | zero =>
    intro _ i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨0, Nat.le_refl _, rfl⟩
  | succ m ih =>
    intro hm i hi
    have hlenL : m + 1 < (passL l m).length := by
      rw [passL_length]
      exact hm
    rcases Nat.lt_or_ge i m with hlt | hge
    · obtain ⟨k, hk, hval⟩ := ih (by omega) i (by omega)
      refine ⟨k, by omega, ?_⟩
      show (stepL (passL l m) m).getD i 0 = _
      rw [stepL_getD_other _ _ _ (by omega) (by omega), hval]
    · have hcase : i = m ∨ i = m + 1 := by omega
      obtain ⟨k, hk, hval⟩ := ih (by omega) m (Nat.le_refl _)
      have hL1 : (passL l m).getD (m + 1) 0 = l.getD (m + 1) 0 :=
        passL_getD_gt l m (m + 1) (by omega)
      rcases hcase with h | h
      · rw [h]
        have hmin : (passL l (m + 1)).getD m 0 = min (l.getD k 0) (l.getD (m + 1) 0) := by
          show (stepL (passL l m) m).getD m 0 = _
          rw [stepL_getD_i _ _ hlenL, hval, hL1]
        rcases Nat.le_total (l.getD k 0) (l.getD (m + 1) 0) with hle | hle
        · exact ⟨k, by omega, by rw [hmin]; omega⟩
        · exact ⟨m + 1, Nat.le_refl _, by rw [hmin]; omega⟩
      · rw [h]
        have hmax : (passL l (m + 1)).getD (m + 1) 0 = max (l.getD k 0) (l.getD (m + 1) 0) := by
          show (stepL (passL l m) m).getD (m + 1) 0 = _
          rw [stepL_getD_succ _ _ hlenL, hval, hL1]
        rcases Nat.le_total (l.getD k 0) (l.getD (m + 1) 0) with hle | hle
        · exact ⟨m + 1, Nat.le_refl _, by rw [hmax]; omega⟩
        · exact ⟨k, by omega, by rw [hmax]; omega⟩

/-- Loop invariant on a list, for a boundary `t`: the entries from position `t` on are
sorted, and every entry before `t` is at most each entry from `t` on. -/
def GoodL (l : List Nat) (t : Nat) : Prop :=
  (∀ i j, t ≤ i → i < j → j < l.length → l.getD i 0 ≤ l.getD j 0) ∧
  (∀ i j, i < t → t ≤ j → j < l.length → l.getD i 0 ≤ l.getD j 0)

/-- One pass with bound `top` establishes the invariant with boundary `top`. -/
theorem passL_good (l : List Nat) (top : Nat) (hg : GoodL l (top + 1))
    (htop : top < l.length) : GoodL (passL l top) top := by
  obtain ⟨hA, hB⟩ := hg
  constructor
  · intro i j hi hij hj
    rcases Nat.lt_or_ge top i with hgt | hge
    · rw [passL_getD_gt l top i hgt, passL_getD_gt l top j (by omega)]
      exact hA i j (by omega) hij (by rwa [passL_length] at hj)
    · have hit : i = top := by omega
      rw [hit]
      obtain ⟨k, hk, hval⟩ := passL_src l top htop top (Nat.le_refl _)
      rw [hval, passL_getD_gt l top j (by omega)]
      exact hB k j (by omega) (by omega) (by rwa [passL_length] at hj)
  · intro i j hi hj hjlen
    obtain ⟨k, hk, hval⟩ := passL_src l top htop i (by omega)
    rw [hval]
    rcases Nat.lt_or_ge top j with hgt | hge
    · rw [passL_getD_gt l top j hgt]
      exact hB k j (by omega) (by omega) (by rwa [passL_length] at hjlen)
    · have hjt : j = top := by omega
      rw [hjt]
      exact passL_max l top htop k hk

/-- `k` passes with bounds `top, top - 1, …` maintain the invariant with boundary
`top + 1 - k`, as long as `k ≤ top`. -/
theorem passesL_good (k : Nat) : ∀ (l : List Nat) (top : Nat), k ≤ top → top < l.length →
    GoodL l (top + 1) → GoodL (passesL l top k) (top + 1 - k) := by
  induction k with
  | zero =>
    intro l top _ _ hg
    simpa [passesL] using hg
  | succ k ih =>
    intro l top hk htop hg
    have h1 : 1 ≤ top := by omega
    have hp := passL_good l top hg htop
    have hlen : top - 1 < (passL l top).length := by
      rw [passL_length]
      omega
    have hp' : GoodL (passL l top) (top - 1 + 1) := by
      rw [show top - 1 + 1 = top by omega]
      exact hp
    have hres := ih (passL l top) (top - 1) (by omega) hlen hp'
    have e : top - 1 + 1 - k = top + 1 - (k + 1) := by omega
    rw [e] at hres
    show GoodL (passesL (passL l top) (top - 1) k) (top + 1 - (k + 1))
    exact hres

/-- Passes keep the length of the list. -/
theorem passesL_length (k : Nat) :
    ∀ (l : List Nat) (top : Nat), (passesL l top k).length = l.length := by
  induction k with
  | zero => intro l top; rfl
  | succ k ih =>
    intro l top
    show (passesL (passL l top) (top - 1) k).length = l.length
    rw [ih, passL_length]

/-- Passes rearrange the list. -/
theorem passesL_perm (k : Nat) :
    ∀ (l : List Nat) (top : Nat), List.Perm (passesL l top k) l := by
  induction k with
  | zero => intro l top; exact List.Perm.refl _
  | succ k ih =>
    intro l top
    show List.Perm (passesL (passL l top) (top - 1) k) l
    exact (ih _ _).trans (passL_perm l top)

/-- A list satisfying the invariant with boundary `1` is sorted. -/
theorem goodL_pairwise (l : List Nat) (hg : GoodL l 1) :
    List.Pairwise (· ≤ ·) l := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [← getD_eq_of_lt l i hi, ← getD_eq_of_lt l j hj]
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    exact hg.2 0 j (by omega) (by omega) hj
  · exact hg.1 i j (by omega) hij hj

/-- The list step is the array step, read as a list. -/
theorem bubbleStep_toList (a : Array Nat) (i : Nat) :
    (bubbleStep a i).toList = stepL a.toList i := by
  unfold bubbleStep stepL
  by_cases h : i + 1 < a.size
  · simp only [h, ↓reduceDIte]
    have hl : i + 1 < a.toList.length := by
      rw [Array.length_toList]
      exact h
    have hi : i < a.toList.length := by omega
    by_cases hc : a[i]'(by omega) > a[i + 1]'h
    · simp only [hc, ↓reduceIte]
      rw [Array.toList_swap]
      have hcond : i + 1 < a.toList.length ∧ a.toList.getD (i + 1) 0 < a.toList.getD i 0 := by
        rw [getD_eq_of_lt _ _ hl, getD_eq_of_lt _ _ hi]
        refine ⟨hl, ?_⟩
        simpa using hc
      simp only [hcond]
      rw [getD_eq_of_lt _ _ hl, getD_eq_of_lt _ _ hi]
      simp
    · simp only [hc, ↓reduceIte]
      have hncond : ¬ (i + 1 < a.toList.length ∧ a.toList.getD (i + 1) 0 < a.toList.getD i 0) := by
        rintro ⟨_, h2⟩
        rw [getD_eq_of_lt _ _ hl, getD_eq_of_lt _ _ hi] at h2
        apply hc
        simpa using h2
      simp only [hncond, ↓reduceIte]
  · simp only [h, ↓reduceDIte]
    have hncond : ¬ (i + 1 < a.toList.length ∧ a.toList.getD (i + 1) 0 < a.toList.getD i 0) := by
      rintro ⟨h2, _⟩
      rw [Array.length_toList] at h2
      exact h h2
    simp only [hncond, ↓reduceIte]

/-- The list of a pass on an array is the list pass. -/
theorem bubblePass_toList (a : Array Nat) (m : Nat) :
    (bubblePass a m).toList = passL a.toList m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (bubbleStep (bubblePass a m) m).toList = stepL (passL a.toList m) m
    rw [bubbleStep_toList, ih]

/-- The list of several passes on an array is the list version of the passes. -/
theorem bubblePasses_toList (a : Array Nat) (top k : Nat) :
    (bubblePasses a top k).toList = passesL a.toList top k := by
  induction k generalizing a top with
  | zero => rfl
  | succ k ih =>
    show (bubblePasses (bubblePass a top) (top - 1) k).toList
      = passesL (passL a.toList top) (top - 1) k
    rw [ih, bubblePass_toList]

/-- Reading an array through `toList` with `getD` gives the same entry as reading the array. -/
theorem getD_toList (b : Array Nat) (i : Nat) :
    b.toList.getD i 0 = b.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList]

/-- Entries of the array after passes are entries of the list version of the passes. -/
theorem bubblePasses_getD (a : Array Nat) (top k i : Nat) :
    (bubblePasses a top k).getD i 0 = (passesL a.toList top k).getD i 0 := by
  rw [← bubblePasses_toList, getD_toList]

/-- The starting array satisfies the invariant with boundary `size`, which is vacuous. -/
theorem bubbleStart_good (a : Array Nat) (hn : 0 < a.size) :
    GoodL a.toList (a.size - 1 + 1) := by
  rw [show a.size - 1 + 1 = a.size by omega]
  constructor
  · intro i j hi _ hj
    rw [Array.length_toList] at hj
    omega
  · intro i j hi hj _
    rw [Array.length_toList] at *
    omega

/-- The output of bubble sort is a rearrangement of the input. -/
theorem bubbleSort_perm (a : Array Nat) :
    List.Perm (bubbleSort a).toList a.toList := by
  unfold bubbleSort
  rw [bubblePasses_toList]
  exact passesL_perm _ _ _

/-- Bubble sort does not change the number of entries. -/
theorem bubbleSort_size (a : Array Nat) :
    (bubbleSort a).size = a.size := by
  have h := (bubbleSort_perm a).length_eq
  simpa [Array.length_toList] using h

/-- The output of bubble sort is sorted in non-decreasing order. -/
theorem bubbleSort_sorted (a : Array Nat) :
    List.Pairwise (· ≤ ·) (bubbleSort a).toList := by
  rcases Nat.eq_zero_or_pos a.size with hn | hn
  · have hlen : (bubbleSort a).toList.length = 0 := by
      rw [(bubbleSort_perm a).length_eq, Array.length_toList, hn]
    exact List.pairwise_iff_getElem.mpr (fun i j hi hj _ => by omega)
  · have hG := passesL_good (a.size - 1) a.toList (a.size - 1) (by omega)
      (by rw [Array.length_toList]; omega) (bubbleStart_good a hn)
    rw [show a.size - 1 + 1 - (a.size - 1) = 1 by omega] at hG
    unfold bubbleSort
    rw [bubblePasses_toList]
    exact goodL_pairwise _ hG

/-- After `k` passes, the last `k` entries are sorted. -/
theorem bubblePasses_suffix_sorted (a : Array Nat) (k : Nat) (hk : k < a.size) :
    ∀ i j, a.size - k ≤ i → i < j → j < a.size →
      (bubblePasses a (a.size - 1) k).getD i 0 ≤ (bubblePasses a (a.size - 1) k).getD j 0 := by
  intro i j hi hij hj
  have hG := passesL_good k a.toList (a.size - 1) (by omega)
    (by rw [Array.length_toList]; omega) (bubbleStart_good a (by omega))
  rw [show a.size - 1 + 1 - k = a.size - k by omega] at hG
  rw [bubblePasses_getD, bubblePasses_getD]
  exact hG.1 i j hi hij (by rw [passesL_length, Array.length_toList]; exact hj)

/-- After `k` passes, every entry before the last `k` entries is at most each of
those last `k` entries, so they hold the `k` largest values in their final
positions. -/
theorem bubblePasses_prefix_le (a : Array Nat) (k : Nat) (hk : k < a.size) :
    ∀ i j, i < a.size - k → a.size - k ≤ j → j < a.size →
      (bubblePasses a (a.size - 1) k).getD i 0 ≤ (bubblePasses a (a.size - 1) k).getD j 0 := by
  intro i j hi hj hjlen
  have hG := passesL_good k a.toList (a.size - 1) (by omega)
    (by rw [Array.length_toList]; omega) (bubbleStart_good a (by omega))
  rw [show a.size - 1 + 1 - k = a.size - k by omega] at hG
  rw [bubblePasses_getD, bubblePasses_getD]
  exact hG.2 i j hi hj (by rw [passesL_length, Array.length_toList]; exact hjlen)
