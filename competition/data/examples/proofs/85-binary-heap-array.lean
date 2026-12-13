/-
  Example 85: Binary Min-Heap in an Array (proofs)

  A min-heap of natural numbers stored in an array. The element at position i has
  its children at positions 2i+1 and 2i+2 (when these lie inside the array), and
  the heap property says that no child is smaller than its parent.

  Insertion appends the new element at the end and moves it up (`siftUp`) until
  its parent is no larger. Extraction of the minimum takes the root, moves the
  last element to the root and moves it down (`siftDown`), always swapping with
  the smallest child that is smaller than it.

  To be proven: insertion and extraction preserve the heap property; extraction
  returns the minimum of the stored elements; and insertion and extraction change
  the multiset of stored elements exactly by adding the inserted value, or by
  removing the returned minimum.
-/

/-- A min-heap: every position is no larger than each of its children that exists. -/
def IsHeap (a : Array Nat) : Prop :=
  ∀ i, (2 * i + 1 < a.size → a.getD i 0 ≤ a.getD (2 * i + 1) 0) ∧
    (2 * i + 2 < a.size → a.getD i 0 ≤ a.getD (2 * i + 2) 0)

/-- Exchange the entries stored at positions i and j. -/
def swapAt (a : Array Nat) (i j : Nat) : Array Nat :=
  let vi := a.getD i 0
  let vj := a.getD j 0
  (a.setIfInBounds i vj).setIfInBounds j vi

/-- Move the entry at position i up, swapping with its parent, while it is smaller than the parent. -/
def siftUp (a : Array Nat) (i : Nat) : Array Nat :=
  if h : 0 < i then
    if a.getD i 0 < a.getD ((i - 1) / 2) 0 then
      siftUp (swapAt a i ((i - 1) / 2)) ((i - 1) / 2)
    else a
  else a
termination_by i
decreasing_by omega

/-- Position c replaces the running position m when c is an existing position holding a strictly smaller entry than m. -/
def lessAt (a : Array Nat) (c m : Nat) : Nat :=
  if c < a.size ∧ a.getD c 0 < a.getD m 0 then c else m

/-- The position among i and its existing children that holds the smallest entry; ties keep the earlier position. -/
def smallestAt (a : Array Nat) (i : Nat) : Nat :=
  lessAt a (2 * i + 2) (lessAt a (2 * i + 1) i)

/-- Specification of lessAt: either c is chosen (and holds a strictly smaller entry than m), or m is kept. -/
theorem lessAt_spec (a : Array Nat) (c m : Nat) :
    (c < a.size ∧ a.getD c 0 < a.getD m 0 ∧ lessAt a c m = c) ∨
      (lessAt a c m = m ∧ (c < a.size → a.getD m 0 ≤ a.getD c 0)) := by
  unfold lessAt
  by_cases h : c < a.size ∧ a.getD c 0 < a.getD m 0
  · left
    rw [ite_eq_left h]
    exact ⟨h.1, h.2, rfl⟩
  · right
    rw [ite_eq_right h]
    exact ⟨rfl, fun hc => Nat.le_of_not_lt (fun hlt => h ⟨hc, hlt⟩)⟩

/-- The smallest position is i, or an existing child of i. -/
theorem smallestAt_cases (a : Array Nat) (i : Nat) :
    smallestAt a i = i ∨ (smallestAt a i = 2 * i + 1 ∧ 2 * i + 1 < a.size) ∨
      (smallestAt a i = 2 * i + 2 ∧ 2 * i + 2 < a.size) := by
  have hm := lessAt_spec a (2 * i + 1) i
  unfold smallestAt
  rcases lessAt_spec a (2 * i + 2) (lessAt a (2 * i + 1) i) with ⟨h1, _, h2⟩ | ⟨h2, _⟩
  · right; right; exact ⟨h2, h1⟩
  · rw [h2]
    rcases hm with ⟨h3, _, h4⟩ | ⟨h4, _⟩
    · right; left; exact ⟨h4, h3⟩
    · left; exact h4

/-- Move the entry at position i down, swapping with its smallest child, while a child is smaller. -/
def siftDown (a : Array Nat) (i : Nat) : Array Nat :=
  if smallestAt a i ≠ i then siftDown (swapAt a i (smallestAt a i)) (smallestAt a i) else a
termination_by a.size - i
decreasing_by
  have hc := smallestAt_cases a i
  simp only [swapAt, Array.size_setIfInBounds]
  omega

/-- Insert a value: place it at the end of the heap and move it up into position. -/
def heapInsert (x : Nat) (a : Array Nat) : Array Nat :=
  siftUp (a.push x) a.size

/-- Remove the minimum: return it together with the heap that remains, or none for an empty heap. -/
def extractMin (a : Array Nat) : Option (Nat × Array Nat) :=
  if 0 < a.size then
    some (a.getD 0 0, siftDown ((a.pop).setIfInBounds 0 (a.getD (a.size - 1) 0)) 0)
  else none

/-- The smallest position is not larger than any existing child of i, nor than i itself. -/
theorem smallestAt_le (a : Array Nat) (i : Nat) :
    (2 * i + 1 < a.size → a.getD (smallestAt a i) 0 ≤ a.getD (2 * i + 1) 0) ∧
    (2 * i + 2 < a.size → a.getD (smallestAt a i) 0 ≤ a.getD (2 * i + 2) 0) ∧
    a.getD (smallestAt a i) 0 ≤ a.getD i 0 := by
  have hm := lessAt_spec a (2 * i + 1) i
  have hc := lessAt_spec a (2 * i + 2) (lessAt a (2 * i + 1) i)
  unfold smallestAt
  generalize lessAt a (2 * i + 1) i = m at hm hc ⊢
  generalize lessAt a (2 * i + 2) m = c at hc ⊢
  rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> rcases hm with ⟨h4, h5, h6⟩ | ⟨h4, h5⟩ <;>
    subst_vars <;> omega

/-- A non-root smallest position holds an entry strictly smaller than the entry at i. -/
theorem smallestAt_lt (a : Array Nat) (i : Nat) :
    smallestAt a i ≠ i → a.getD (smallestAt a i) 0 < a.getD i 0 := by
  have hm := lessAt_spec a (2 * i + 1) i
  have hc := lessAt_spec a (2 * i + 2) (lessAt a (2 * i + 1) i)
  unfold smallestAt
  generalize lessAt a (2 * i + 1) i = m at hm hc ⊢
  generalize lessAt a (2 * i + 2) m = c at hc ⊢
  rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> rcases hm with ⟨h4, h5, h6⟩ | ⟨h4, h5⟩ <;>
    subst_vars <;> omega

/-- Reading a position of an array after setIfInBounds: the written value at i, the old value elsewhere. -/
theorem getD_setIfInBounds (p : Array Nat) (i v x d : Nat) :
    (p.setIfInBounds i v).getD x d =
      if i = x then (if i < p.size then v else d) else p.getD x d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : i = x
  · subst h1
    by_cases h2 : i < p.size
    · simp [h2]
    · simp [h2]
  · simp [h1]

/-- Reading a position of the swapped array: the entries at i and j are exchanged. -/
theorem getD_swapAt (a : Array Nat) (i j k : Nat) (hi : i < a.size) (hj : j < a.size) :
    (swapAt a i j).getD k 0 =
      if k = i then a.getD j 0 else if k = j then a.getD i 0 else a.getD k 0 := by
  unfold swapAt
  dsimp only
  rw [getD_setIfInBounds, getD_setIfInBounds, Array.size_setIfInBounds]
  by_cases h1 : j = k
  · subst h1
    by_cases h2 : i = j
    · subst h2
      simp [hi]
    · simp [hi, hj, Ne.symm h2]
  · by_cases h2 : i = k
    · subst h2
      simp [hi, hj, h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Swapping keeps the size of the array. -/
theorem swapAt_size (a : Array Nat) (i j : Nat) : (swapAt a i j).size = a.size := by
  unfold swapAt
  dsimp only
  rw [Array.size_setIfInBounds, Array.size_setIfInBounds]

/-- Counting one occurrence of an element at position i is at most the count of the list. -/
theorem count_le_of_getElem (l : List Nat) (i : Nat) (hi : i < l.length) (b : Nat) :
    (if (l[i] == b) = true then 1 else 0) ≤ List.count b l := by
  split
  · rename_i h
    have hmem : b ∈ l := by
      have h2 := List.getElem_mem (l := l) (n := i) hi
      have h3 : l[i] = b := by simpa using h
      rw [← h3]; exact h2
    have := List.count_pos_iff.mpr hmem
    omega
  · exact Nat.zero_le _

/-- Swapping two positions of an array permutes its elements. -/
theorem swapAt_perm (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    (swapAt a i j).toList.Perm a.toList := by
  unfold swapAt
  dsimp only
  rw [Array.toList_setIfInBounds, Array.toList_setIfInBounds]
  have hlen : i < a.toList.length := by simpa using hi
  have hlenj : j < a.toList.length := by simpa using hj
  have hvi : a.getD i 0 = a.toList[i] := by
    simp [Array.getD_eq_getD_getElem?, hi]
  have hvj : a.getD j 0 = a.toList[j] := by
    simp [Array.getD_eq_getD_getElem?, hj]
  rw [hvi, hvj, List.perm_iff_count]
  intro b
  have hlen2 : j < (a.toList.set i a.toList[j]).length := by
    simp only [List.length_set]
    exact hlenj
  have hget : (a.toList.set i a.toList[j])[j]'hlen2 = a.toList[j] := by
    rw [List.getElem_set]
    split
    · rename_i h
      subst h
      rfl
    · rfl
  rw [List.count_set hlen2, List.count_set hlen]
  have hu := count_le_of_getElem a.toList i hlen b
  simp only [hget]
  omega

/-- The heap property restated with parents: every non-root entry is at least its parent. -/
theorem isHeap_iff_parent (a : Array Nat) :
    IsHeap a ↔ ∀ c, 0 < c → c < a.size → a.getD ((c - 1) / 2) 0 ≤ a.getD c 0 := by
  constructor
  · intro h c hc0 hcs
    have hk := h ((c - 1) / 2)
    by_cases hodd : c = 2 * ((c - 1) / 2) + 1
    · have := hk.1 (by omega)
      rw [← hodd] at this
      exact this
    · have := hk.2 (by omega)
      have e : c = 2 * ((c - 1) / 2) + 2 := by omega
      rw [← e] at this
      exact this
  · intro h k
    constructor
    · intro hc
      have := h (2 * k + 1) (by omega) hc
      have e : (2 * k + 1 - 1) / 2 = k := by omega
      rw [e] at this
      exact this
    · intro hc
      have := h (2 * k + 2) (by omega) hc
      have e : (2 * k + 2 - 1) / 2 = k := by omega
      rw [e] at this
      exact this

/-- Invariant of sift-up at position i: all non-root edges except the one into i hold, and the grandparent of i is below the children of i. -/
def UpOK (a : Array Nat) (i : Nat) : Prop :=
  (∀ c, 0 < c → c ≠ i → c < a.size → a.getD ((c - 1) / 2) 0 ≤ a.getD c 0) ∧
  (∀ c, 0 < i → (c = 2 * i + 1 ∨ c = 2 * i + 2) → c < a.size → a.getD ((i - 1) / 2) 0 ≤ a.getD c 0)

/-- One sift-up step: swapping i with its parent p keeps the sift-up invariant at p. -/
theorem upOK_swap (a : Array Nat) (i p : Nat) (hi : i < a.size) (hpdef : p = (i - 1) / 2)
    (hup : UpOK a i) (h0 : 0 < i) (hlt : a.getD i 0 < a.getD p 0) :
    UpOK (swapAt a i p) p := by
  obtain ⟨hA, hB⟩ := hup
  have hp : p < a.size := by omega
  have hpi : p < i := by omega
  constructor
  · intro c hc0 hcp hcs
    rw [swapAt_size] at hcs
    rw [getD_swapAt a i p _ hi hp, getD_swapAt a i p c hi hp]
    by_cases hci : c = i
    · have hk : (c - 1) / 2 ≠ i := by omega
      have hk2 : (c - 1) / 2 = p := by omega
      rw [ite_eq_right hk, ite_eq_left hk2, ite_eq_left hci]
      exact Nat.le_of_lt hlt
    · rw [ite_eq_right hci, ite_eq_right hcp]
      by_cases hk : (c - 1) / 2 = i
      · rw [ite_eq_left hk]
        have hc1 : c = 2 * i + 1 ∨ c = 2 * i + 2 := by omega
        have h1 := hB c h0 hc1 hcs
        have e : (i - 1) / 2 = p := by omega
        rw [e] at h1
        exact h1
      · rw [ite_eq_right hk]
        by_cases hk2 : (c - 1) / 2 = p
        · rw [ite_eq_left hk2]
          have h1 := hA c hc0 hci hcs
          rw [hk2] at h1
          omega
        · rw [ite_eq_right hk2]
          exact hA c hc0 hci hcs
  · intro c hc0 hc1 hcs
    rw [swapAt_size] at hcs
    have hgi : (p - 1) / 2 ≠ i := by omega
    have hgp : (p - 1) / 2 ≠ p := by omega
    rw [getD_swapAt a i p _ hi hp, getD_swapAt a i p c hi hp, ite_eq_right hgi, ite_eq_right hgp]
    have hAp := hA p hc0 (by omega) hp
    by_cases hci : c = i
    · rw [ite_eq_left hci]
      exact hAp
    · rw [ite_eq_right hci, ite_eq_right (by omega : c ≠ p)]
      have hpc := hA c (by omega) hci hcs
      have e : (c - 1) / 2 = p := by omega
      rw [e] at hpc
      omega

/-- Sift-up from a position satisfying the invariant yields a heap. -/
theorem siftUp_heap (i : Nat) : ∀ (a : Array Nat), i < a.size → UpOK a i → IsHeap (siftUp a i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro a hi hup
    rw [siftUp]
    by_cases h0 : 0 < i
    · rw [dite_eq_left h0]
      by_cases hlt : a.getD i 0 < a.getD ((i - 1) / 2) 0
      · rw [ite_eq_left hlt]
        have hp : (i - 1) / 2 < i := by omega
        have hpsz : (i - 1) / 2 < a.size := by omega
        apply ih ((i - 1) / 2) hp (swapAt a i ((i - 1) / 2)) (by rw [swapAt_size]; exact hpsz)
        exact upOK_swap a i _ hi rfl hup h0 hlt
      · rw [ite_eq_right hlt]
        apply (isHeap_iff_parent a).mpr
        intro c hc0 hcs
        by_cases hci : c = i
        · rw [hci]
          exact Nat.le_of_not_lt hlt
        · exact hup.1 c hc0 hci hcs
    · rw [dite_eq_right h0]
      apply (isHeap_iff_parent a).mpr
      intro c hc0 hcs
      exact hup.1 c hc0 (by omega) hcs

/-- Invariant of sift-down at position i: every edge not leaving i holds, and the grandparent of i is below the children of i. -/
def DownOK (a : Array Nat) (i : Nat) : Prop :=
  (∀ c, 0 < c → (c - 1) / 2 ≠ i → c < a.size → a.getD ((c - 1) / 2) 0 ≤ a.getD c 0) ∧
  (∀ c, 0 < i → (c = 2 * i + 1 ∨ c = 2 * i + 2) → c < a.size → a.getD ((i - 1) / 2) 0 ≤ a.getD c 0)

/-- One sift-down step: swapping i with its smallest child c keeps the invariant at c. -/
theorem downOK_swap (a : Array Nat) (i c : Nat) (hi : i < a.size)
    (hcc : c = 2 * i + 1 ∨ c = 2 * i + 2) (hcs : c < a.size) (hcl : a.getD c 0 < a.getD i 0)
    (hmin : ∀ x, (x = 2 * i + 1 ∨ x = 2 * i + 2) → x < a.size → a.getD c 0 ≤ a.getD x 0)
    (hdn : DownOK a i) :
    DownOK (swapAt a i c) c := by
  obtain ⟨hA, hB⟩ := hdn
  constructor
  · intro x hx0 hxc hxs
    rw [swapAt_size] at hxs
    rw [getD_swapAt a i c _ hi hcs, getD_swapAt a i c x hi hcs]
    by_cases hxi : x = i
    · have hk1 : (x - 1) / 2 ≠ i := by omega
      have hk2 : (x - 1) / 2 ≠ c := by omega
      rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hxi]
      have := hB c (by omega) hcc hcs
      rw [hxi]
      exact this
    · by_cases hxc' : x = c
      · have hk : (x - 1) / 2 = i := by omega
        rw [ite_eq_left hk, ite_eq_right hxi, ite_eq_left hxc']
        exact Nat.le_of_lt hcl
      · rw [ite_eq_right hxc', ite_eq_right hxi]
        by_cases hk : (x - 1) / 2 = i
        · rw [ite_eq_left hk]
          have hx1 : x = 2 * i + 1 ∨ x = 2 * i + 2 := by omega
          exact hmin x hx1 hxs
        · rw [ite_eq_right hk, ite_eq_right (by omega : (x - 1) / 2 ≠ c)]
          exact hA x hx0 hk hxs
  · intro x hc0 hx hxs
    rw [swapAt_size] at hxs
    rw [getD_swapAt a i c _ hi hcs, getD_swapAt a i c x hi hcs]
    have hk : (c - 1) / 2 = i := by omega
    rw [ite_eq_left hk, ite_eq_right (by omega : x ≠ i), ite_eq_right (by omega : x ≠ c)]
    have h1 := hA x (by omega) (by omega) hxs
    have e : (x - 1) / 2 = c := by omega
    rw [e] at h1
    exact h1

/-- Sift-down from a position satisfying the invariant yields a heap (induction on the remaining room). -/
theorem siftDown_heap : ∀ (n : Nat) (a : Array Nat) (i : Nat), a.size - i ≤ n →
    DownOK a i → IsHeap (siftDown a i)
  | 0, a, i, hn, hd => by
    have hc := smallestAt_cases a i
    have hsd : siftDown a i = a := by
      rw [siftDown, ite_eq_right (by omega)]
    rw [hsd]
    apply (isHeap_iff_parent a).mpr
    intro c hc0 hcs
    by_cases hk : (c - 1) / 2 = i
    · omega
    · exact hd.1 c hc0 hk hcs
  | n + 1, a, i, hn, hd => by
    have hc := smallestAt_cases a i
    by_cases hne : smallestAt a i = i
    · rw [siftDown, ite_eq_right (fun h => h hne)]
      apply (isHeap_iff_parent a).mpr
      intro c hc0 hcs
      by_cases hk : (c - 1) / 2 = i
      · have hle := smallestAt_le a i
        rw [hne] at hle
        have hcc : c = 2 * i + 1 ∨ c = 2 * i + 2 := by omega
        rw [hk]
        rcases hcc with rfl | rfl
        · exact hle.1 hcs
        · exact hle.2.1 hcs
      · exact hd.1 c hc0 hk hcs
    · rw [siftDown, ite_eq_left hne]
      have hcc : smallestAt a i = 2 * i + 1 ∨ smallestAt a i = 2 * i + 2 := by omega
      have hcs : smallestAt a i < a.size := by omega
      have hl := smallestAt_lt a i hne
      have hle := smallestAt_le a i
      apply siftDown_heap n (swapAt a i (smallestAt a i)) (smallestAt a i)
      · rw [swapAt_size]
        omega
      · apply downOK_swap a i (smallestAt a i) (by omega) hcc hcs hl
        · intro x hx hxs
          rcases hx with rfl | rfl
          · exact hle.1 hxs
          · exact hle.2.1 hxs
        · exact hd

/-- Reading a position of the array with the last element popped. -/
theorem getD_pop (a : Array Nat) (k : Nat) (hk : k < a.size - 1) :
    a.pop.getD k 0 = a.getD k 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_pop]
  simp [hk]

/-- Reading a position of an array after push: the old entries are unchanged. -/
theorem getD_push (a : Array Nat) (x k : Nat) (hk : k < a.size) :
    (a.push x).getD k 0 = a.getD k 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hk,
    Array.getElem?_eq_getElem hk]

/-- The minimum value sits at the root of a heap: it is not larger than any entry. -/
theorem root_le (a : Array Nat) (h : IsHeap a) : ∀ j, j < a.size → a.getD 0 0 ≤ a.getD j 0 := by
  have hp := (isHeap_iff_parent a).mp h
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    by_cases hj0 : j = 0
    · rw [hj0]
      exact Nat.le_refl _
    · have h1 := ih ((j - 1) / 2) (by omega) (by omega)
      have h2 := hp j (by omega) hj
      omega

/-- Removing the root and filling it with the last entry, the list of entries keeps the others. -/
theorem list_root_perm (L : List Nat) (hL : L ≠ []) :
    L.Perm (L.head hL :: (L.dropLast.set 0 (L.getLast hL))) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons x T ih =>
    cases T with
    | nil => simp
    | cons y U =>
      simp only [List.head_cons, List.dropLast_cons_cons, List.set_cons_zero, List.getLast_cons_cons]
      refine List.Perm.cons x ?_
      have hperm := List.perm_middle (a := (y :: U).getLast (by simp))
        (l₁ := (y :: U).dropLast) (l₂ := [])
      rw [List.dropLast_concat_getLast] at hperm
      simpa using hperm

/-- Sift-up keeps the multiset of entries. -/
theorem siftUp_perm (a : Array Nat) (i : Nat) : i < a.size → (siftUp a i).toList.Perm a.toList := by
  induction i using Nat.strongRecOn generalizing a with
  | ind i ih =>
    intro hi
    rw [siftUp]
    by_cases h0 : 0 < i
    · rw [dite_eq_left h0]
      by_cases hlt : a.getD i 0 < a.getD ((i - 1) / 2) 0
      · rw [ite_eq_left hlt]
        have hp : (i - 1) / 2 < i := by omega
        have hpsz : (i - 1) / 2 < a.size := by omega
        exact (ih _ hp (swapAt a i ((i - 1) / 2)) (by rw [swapAt_size]; exact hpsz)).trans
          (swapAt_perm a i _ hi hpsz)
      · rw [ite_eq_right hlt]
    · rw [dite_eq_right h0]

/-- Sift-down keeps the multiset of entries. -/
theorem siftDown_perm : ∀ (n : Nat) (a : Array Nat) (i : Nat), a.size - i ≤ n →
    (siftDown a i).toList.Perm a.toList
  | 0, a, i, hn => by
    have hc := smallestAt_cases a i
    have hsd : siftDown a i = a := by
      rw [siftDown, ite_eq_right (by omega)]
    rw [hsd]
  | n + 1, a, i, hn => by
    have hc := smallestAt_cases a i
    by_cases hne : smallestAt a i = i
    · rw [siftDown, ite_eq_right (fun h => h hne)]
    · rw [siftDown, ite_eq_left hne]
      have hcs : smallestAt a i < a.size := by omega
      have hi : i < a.size := by omega
      exact (siftDown_perm n _ _ (by rw [swapAt_size]; omega)).trans (swapAt_perm a i _ hi hcs)

/-- Inserting into a heap gives a heap. -/
theorem heapInsert_isHeap (x : Nat) (a : Array Nat) (h : IsHeap a) :
    IsHeap (heapInsert x a) := by
  unfold heapInsert
  have hsz : a.size < (a.push x).size := by simp
  apply siftUp_heap a.size (a.push x) hsz
  refine ⟨fun c hc0 hci hcs => ?_, fun c hc0 hc hcs => ?_⟩
  · have hcs' : c < a.size := by
      simp only [Array.size_push] at hcs
      omega
    rw [getD_push a x ((c - 1) / 2) (by omega), getD_push a x c hcs']
    exact (isHeap_iff_parent a).mp h c hc0 hcs'
  · simp only [Array.size_push] at hcs
    omega

/-- Inserting a value adds exactly that value to the multiset of stored elements. -/
theorem heapInsert_perm (x : Nat) (a : Array Nat) :
    (heapInsert x a).toList.Perm (x :: a.toList) := by
  unfold heapInsert
  have h1 := siftUp_perm (a.push x) a.size (by simp)
  have h2 : (a.push x).toList.Perm (x :: a.toList) := by
    rw [Array.toList_push]
    simp
  exact h1.trans h2

/-- Extracting the minimum from a heap leaves a heap. -/
theorem extractMin_isHeap (a : Array Nat) (h : IsHeap a) (m : Nat) (a' : Array Nat)
    (hx : extractMin a = some (m, a')) :
    IsHeap a' := by
  unfold extractMin at hx
  by_cases hs : 0 < a.size
  · rw [ite_eq_left hs] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨-, rfl⟩ := hx
    have hpar := (isHeap_iff_parent a).mp h
    have hsz : ((a.pop).setIfInBounds 0 (a.getD (a.size - 1) 0)).size = a.size - 1 := by
      simp
    refine siftDown_heap (((a.pop).setIfInBounds 0 (a.getD (a.size - 1) 0)).size) _ 0 (by omega) ?_
    constructor
    · intro c hc0 hk hcs
      rw [hsz] at hcs
      rw [getD_setIfInBounds, getD_setIfInBounds, ite_eq_right (by omega), ite_eq_right (by omega),
        getD_pop a _ (by omega), getD_pop a _ (by omega)]
      exact hpar c hc0 (by omega)
    · intro c hc
      exact absurd hc (Nat.lt_irrefl 0)
  · rw [ite_eq_right hs] at hx
    simp at hx

/-- The extracted value is the minimum of the stored elements. -/
theorem extractMin_is_min (a : Array Nat) (h : IsHeap a) (m : Nat) (a' : Array Nat)
    (hx : extractMin a = some (m, a')) :
    m ∈ a.toList ∧ ∀ y ∈ a.toList, m ≤ y := by
  unfold extractMin at hx
  by_cases hs : 0 < a.size
  · rw [ite_eq_left hs] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    constructor
    · rw [List.mem_iff_getElem]
      refine ⟨0, by simpa using hs, ?_⟩
      simp [Array.getD_eq_getD_getElem?, hs]
    · intro y hy
      rw [List.mem_iff_getElem] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      have hj' : j < a.size := by simpa using hj
      have e : a.toList[j] = a.getD j 0 := by simp [Array.getD_eq_getD_getElem?, hj']
      rw [e]
      exact root_le a h j hj'
  · rw [ite_eq_right hs] at hx
    simp at hx

/-- Extracting the minimum removes exactly that value from the multiset of stored elements. -/
theorem extractMin_perm (a : Array Nat) (m : Nat) (a' : Array Nat)
    (hx : extractMin a = some (m, a')) :
    a.toList.Perm (m :: a'.toList) := by
  unfold extractMin at hx
  by_cases hs : 0 < a.size
  · rw [ite_eq_left hs] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    have hsd := siftDown_perm (((a.pop).setIfInBounds 0 (a.getD (a.size - 1) 0)).size)
      ((a.pop).setIfInBounds 0 (a.getD (a.size - 1) 0)) 0 (by simp)
    have hne : a.toList ≠ [] := by
      intro e
      have : a.toList.length = a.size := by simp
      rw [e] at this
      simp at this
      omega
    have hL := list_root_perm a.toList hne
    have hlast : a.getD (a.size - 1) 0 = a.toList.getLast hne := by
      rw [List.getLast_eq_getElem, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega)]
      simp
    have hhead : a.toList.head hne = a.getD 0 0 := by
      rw [List.head_eq_getElem, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs]
      simp
    have ha0 : ((a.pop).setIfInBounds 0 (a.getD (a.size - 1) 0)).toList =
        a.toList.dropLast.set 0 (a.toList.getLast hne) := by
      rw [Array.toList_setIfInBounds, Array.toList_pop, hlast]
    rw [hhead] at hL
    refine (hL.trans ?_)
    refine List.Perm.cons _ ?_
    refine List.Perm.trans ?_ hsd.symm
    rw [ha0]
  · rw [ite_eq_right hs] at hx
    simp at hx
