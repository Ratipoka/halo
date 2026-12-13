/-!
# Heap sort with a binary min-heap (complete proofs)

Same definitions and theorem statements as the statements file, now proved.

The proof has four layers, each built on the previous one.

1. `heapMerge` preserves the number of values (`heapSize_merge`) and the multiset
   of values (`heapElems_merge`, stated as a permutation).
2. `heapMerge` preserves the heap property (`heapMerge_isMinHeap`). When the
   roots compare, the smaller root stays on top, and its new subtrees still have
   every value at least as large as that root.
3. Insertion, building from a list, and extraction of the minimum inherit the
   heap property and the permutation facts.
4. `heapDrain` outputs a permutation of the heap's values and, on a min-heap,
   outputs them in non-decreasing order, because the root is the least value
   and the rest of the output comes from the merged subtrees.

Permutations are compared through element counts (`List.perm_iff_count`).
-/

/-- A binary tree of natural numbers used as a heap. `empty` is the empty tree;
`node x l r` has value `x` at its root, `l` as left subtree and `r` as right
subtree. -/
inductive Heap where
  | empty : Heap
  | node : Nat → Heap → Heap → Heap

/-- The number of nodes of a heap. -/
def heapSize : Heap → Nat
  | .empty => 0
  | .node _ l r => heapSize l + 1 + heapSize r

/-- The list of all values stored in a heap, in some order. -/
def heapElems : Heap → List Nat
  | .empty => []
  | .node x l r => x :: (heapElems l ++ heapElems r)

/-- The list of all subtrees of a heap, the heap itself included, in some order. -/
def heapSubtrees : Heap → List Heap
  | .empty => []
  | .node x l r => .node x l r :: (heapSubtrees l ++ heapSubtrees r)

/-- A heap-ordered binary tree, that is, a min-heap: the value stored at every node
is at most every value stored in its two subtrees. -/
def IsMinHeap : Heap → Prop
  | .empty => True
  | .node x l r =>
    (∀ y ∈ heapElems l, x ≤ y) ∧ (∀ y ∈ heapElems r, x ≤ y) ∧ IsMinHeap l ∧ IsMinHeap r

/-- A min-heap in the explicit form used by the statements: every node's value is at
most all the values in its two subtrees. -/
theorem isMinHeap_iff (h : Heap) : IsMinHeap h ↔
    (∀ (y : Nat) (l r : Heap), Heap.node y l r ∈ heapSubtrees h →
      ∀ z ∈ heapElems l ++ heapElems r, y ≤ z) := by
  induction h with
  | empty => simp [IsMinHeap, heapSubtrees]
  | node x l r ihl ihr =>
    constructor
    · intro hh y l' r' hmem z hz
      have hh' : (∀ z ∈ heapElems l, x ≤ z) ∧ (∀ z ∈ heapElems r, x ≤ z) ∧
          IsMinHeap l ∧ IsMinHeap r := hh
      simp only [heapSubtrees, List.mem_cons, List.mem_append] at hmem
      rcases hmem with heq | hmem | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := Heap.node.inj heq
        rcases List.mem_append.1 hz with hz1 | hz2
        · exact hh'.1 z hz1
        · exact hh'.2.1 z hz2
      · exact (ihl.1 hh'.2.2.1) y l' r' hmem z hz
      · exact (ihr.1 hh'.2.2.2) y l' r' hmem z hz
    · intro hP
      have h1 : ∀ z ∈ heapElems l, x ≤ z := fun z hz =>
        hP x l r (by simp [heapSubtrees]) z (List.mem_append.2 (Or.inl hz))
      have h2 : ∀ z ∈ heapElems r, x ≤ z := fun z hz =>
        hP x l r (by simp [heapSubtrees]) z (List.mem_append.2 (Or.inr hz))
      have hl : IsMinHeap l := ihl.2 (fun y l' r' hmem z hz =>
        hP y l' r' (by simp [heapSubtrees, hmem]) z hz)
      have hr : IsMinHeap r := ihr.2 (fun y l' r' hmem z hz =>
        hP y l' r' (by simp [heapSubtrees, hmem]) z hz)
      show (∀ z ∈ heapElems l, x ≤ z) ∧ (∀ z ∈ heapElems r, x ≤ z) ∧
        IsMinHeap l ∧ IsMinHeap r
      exact ⟨h1, h2, hl, hr⟩

/-- Merges two heaps into one heap containing all their values. The merge walks down
the left-most path of the two heaps, comparing roots, and keeps the smaller root on
top. It swaps the children along the way, which keeps the work balanced. -/
def heapMerge : Heap → Heap → Heap
  | .empty, h => h
  | .node x l1 r1, .empty => .node x l1 r1
  | .node x l1 r1, .node y l2 r2 =>
    if x ≤ y then .node x (heapMerge r1 (.node y l2 r2)) l1
    else .node y (heapMerge r2 (.node x l1 r1)) l2
termination_by h1 h2 => heapSize h1 + heapSize h2
decreasing_by all_goals simp [heapSize] <;> omega

/-- The merge of two heaps has as many nodes as the two heaps together. -/
theorem heapSize_merge (h1 h2 : Heap) :
    heapSize (heapMerge h1 h2) = heapSize h1 + heapSize h2 := by
  induction h1, h2 using heapMerge.induct with
  | case1 h => simp [heapMerge, heapSize]
  | case2 x l1 r1 => simp [heapMerge, heapSize]
  | case3 x l1 r1 y l2 r2 hxy ih =>
    simp only [heapMerge, hxy, ↓reduceIte]
    simp only [heapSize] at ih ⊢
    omega
  | case4 x l1 r1 y l2 r2 hxy ih =>
    simp only [heapMerge, hxy, ↓reduceIte]
    simp only [heapSize] at ih ⊢
    omega

/-- The merge of two heaps holds exactly the values of the two heaps. -/
theorem heapElems_merge (h1 h2 : Heap) :
    List.Perm (heapElems (heapMerge h1 h2)) (heapElems h1 ++ heapElems h2) := by
  induction h1, h2 using heapMerge.induct with
  | case1 h => simp [heapMerge, heapElems]
  | case2 x l1 r1 => simp [heapMerge, heapElems]
  | case3 x l1 r1 y l2 r2 hxy ih =>
    simp only [heapMerge, hxy, ↓reduceIte]
    rw [List.perm_iff_count] at ih ⊢
    intro a
    have ha := ih a
    by_cases hxa : x = a <;> by_cases hya : y = a <;>
      simp [heapElems, List.count_append, hxa, hya] at ha ⊢ <;> omega
  | case4 x l1 r1 y l2 r2 hxy ih =>
    simp only [heapMerge, hxy, ↓reduceIte]
    rw [List.perm_iff_count] at ih ⊢
    intro a
    have ha := ih a
    by_cases hxa : x = a <;> by_cases hya : y = a <;>
      simp [heapElems, List.count_append, hxa, hya] at ha ⊢ <;> omega

/-- Merging two min-heaps gives a min-heap. -/
theorem heapMerge_isMinHeap (h1 h2 : Heap) :
    IsMinHeap h1 → IsMinHeap h2 → IsMinHeap (heapMerge h1 h2) := by
  induction h1, h2 using heapMerge.induct with
  | case1 h =>
    intro _ hh2
    rw [heapMerge]
    exact hh2
  | case2 x l1 r1 =>
    intro hh1 _
    rw [heapMerge]
    exact hh1
  | case3 x l1 r1 y l2 r2 hxy ih =>
    intro hh1 hh2
    have hh1' : (∀ z ∈ heapElems l1, x ≤ z) ∧ (∀ z ∈ heapElems r1, x ≤ z) ∧
        IsMinHeap l1 ∧ IsMinHeap r1 := hh1
    have hh2' : (∀ z ∈ heapElems l2, y ≤ z) ∧ (∀ z ∈ heapElems r2, y ≤ z) ∧
        IsMinHeap l2 ∧ IsMinHeap r2 := hh2
    simp only [heapMerge, hxy, ↓reduceIte]
    refine ⟨?_, hh1'.1, ih hh1'.2.2.2 hh2, hh1'.2.2.1⟩
    intro z hz
    rcases List.mem_append.1 ((heapElems_merge r1 (.node y l2 r2)).mem_iff.1 hz) with hz1 | hz2
    · exact hh1'.2.1 z hz1
    · simp only [heapElems, List.mem_cons, List.mem_append] at hz2
      rcases hz2 with rfl | hz2 | hz2
      · exact hxy
      · exact Nat.le_trans hxy (hh2'.1 z hz2)
      · exact Nat.le_trans hxy (hh2'.2.1 z hz2)
  | case4 x l1 r1 y l2 r2 hxy ih =>
    intro hh1 hh2
    have hh1' : (∀ z ∈ heapElems l1, x ≤ z) ∧ (∀ z ∈ heapElems r1, x ≤ z) ∧
        IsMinHeap l1 ∧ IsMinHeap r1 := hh1
    have hh2' : (∀ z ∈ heapElems l2, y ≤ z) ∧ (∀ z ∈ heapElems r2, y ≤ z) ∧
        IsMinHeap l2 ∧ IsMinHeap r2 := hh2
    simp only [heapMerge, hxy, ↓reduceIte]
    refine ⟨?_, hh2'.1, ih hh2'.2.2.2 hh1, hh2'.2.2.1⟩
    intro z hz
    rcases List.mem_append.1 ((heapElems_merge r2 (.node x l1 r1)).mem_iff.1 hz) with hz1 | hz2
    · exact hh2'.2.1 z hz1
    · simp only [heapElems, List.mem_cons, List.mem_append] at hz2
      rcases hz2 with rfl | hz2 | hz2
      · omega
      · exact Nat.le_trans (by omega) (hh1'.1 z hz2)
      · exact Nat.le_trans (by omega) (hh1'.2.1 z hz2)

/-- Inserts a value into a heap, by merging it with a one-node heap. -/
def heapInsert (x : Nat) (h : Heap) : Heap :=
  heapMerge (.node x .empty .empty) h

/-- Removes the minimum of a heap, returning it together with the remaining heap.
The minimum is the root; it is removed by merging the two subtrees of the root.
An empty heap has no minimum. -/
def heapExtractMin : Heap → Option (Nat × Heap)
  | .empty => none
  | .node x l r => some (x, heapMerge l r)

/-- Builds a heap containing the values of a list, inserting them one by one. -/
def heapOfList : List Nat → Heap
  | [] => .empty
  | x :: xs => heapInsert x (heapOfList xs)

/-- Repeatedly extracts the minimum of a heap, listing the extracted values in the
order they come out. -/
def heapDrain : Heap → List Nat
  | .empty => []
  | .node x l r => x :: heapDrain (heapMerge l r)
termination_by h => heapSize h
decreasing_by all_goals simp [heapSize_merge, heapSize] <;> omega

/-- Heap sort: builds a heap from the list and drains it, which lists its values in
increasing order. -/
def heapSort (xs : List Nat) : List Nat :=
  heapDrain (heapOfList xs)

/-- Inserting a value into a min-heap gives a min-heap. -/
theorem heapInsert_isMinHeap (x : Nat) (h : Heap) (hh : IsMinHeap h) :
    IsMinHeap (heapInsert x h) := by
  exact heapMerge_isMinHeap (.node x .empty .empty) h (by simp [IsMinHeap, heapElems]) hh

/-- Removing the minimum from a min-heap leaves a min-heap. -/
theorem heapExtractMin_isMinHeap (h h' : Heap) (x : Nat)
    (hh : IsMinHeap h) (hex : heapExtractMin h = some (x, h')) :
    IsMinHeap h' := by
  cases h with
  | empty => simp [heapExtractMin] at hex
  | node y l r =>
    simp only [heapExtractMin, Option.some.injEq, Prod.mk.injEq] at hex
    obtain ⟨_, rfl⟩ := hex
    have hh' : (∀ z ∈ heapElems l, y ≤ z) ∧ (∀ z ∈ heapElems r, y ≤ z) ∧
        IsMinHeap l ∧ IsMinHeap r := hh
    exact heapMerge_isMinHeap l r hh'.2.2.1 hh'.2.2.2

/-- The values of a heap built from a list are exactly the values of the list. -/
theorem heapOfList_elems (xs : List Nat) : List.Perm (heapElems (heapOfList xs)) xs := by
  induction xs with
  | nil => simp [heapOfList, heapElems]
  | cons x xs ih =>
    have h1 := heapElems_merge (.node x .empty .empty) (heapOfList xs)
    have h2 : List.Perm (heapElems (.node x .empty .empty) ++ heapElems (heapOfList xs)) (x :: xs) := by
      simpa [heapElems] using List.Perm.cons x ih
    exact h1.trans h2

/-- A heap built from a list is a min-heap. -/
theorem heapOfList_isMinHeap (xs : List Nat) : IsMinHeap (heapOfList xs) := by
  induction xs with
  | nil => simp [heapOfList, IsMinHeap]
  | cons x xs ih => exact heapInsert_isMinHeap x (heapOfList xs) ih

/-- Draining a heap lists exactly the values stored in it. -/
theorem heapDrain_perm (h : Heap) : List.Perm (heapDrain h) (heapElems h) := by
  induction h using heapDrain.induct with
  | case1 => simp [heapDrain, heapElems]
  | case2 x l r ih =>
    rw [heapDrain, heapElems]
    exact List.Perm.cons x (ih.trans (heapElems_merge l r))

/-- Draining a min-heap lists its values in non-decreasing order. -/
theorem heapDrain_sorted (h : Heap) : IsMinHeap h → List.Pairwise (· ≤ ·) (heapDrain h) := by
  induction h using heapDrain.induct with
  | case1 => intro _; simp [heapDrain]
  | case2 x l r ih =>
    intro hh
    have hh' : (∀ z ∈ heapElems l, x ≤ z) ∧ (∀ z ∈ heapElems r, x ≤ z) ∧
        IsMinHeap l ∧ IsMinHeap r := hh
    rw [heapDrain, List.pairwise_cons]
    refine ⟨?_, ih (heapMerge_isMinHeap l r hh'.2.2.1 hh'.2.2.2)⟩
    intro z hz
    have hz' := (heapElems_merge l r).mem_iff.1 ((heapDrain_perm (heapMerge l r)).mem_iff.1 hz)
    rcases List.mem_append.1 hz' with hz1 | hz2
    · exact hh'.1 z hz1
    · exact hh'.2.1 z hz2

/-- The output of heap sort is sorted in non-decreasing order. -/
theorem heapSort_sorted (xs : List Nat) : List.Pairwise (· ≤ ·) (heapSort xs) :=
  heapDrain_sorted (heapOfList xs) (heapOfList_isMinHeap xs)

/-- The output of heap sort is a permutation of its input. -/
theorem heapSort_perm (xs : List Nat) : List.Perm (heapSort xs) xs :=
  (heapDrain_perm (heapOfList xs)).trans (heapOfList_elems xs)

/-- Inserting a value into a heap whose every node has a value at most all the values
in its two subtrees gives a heap with the same property. -/
theorem heapInsert_preserves_order (x : Nat) (h : Heap)
    (hh : ∀ (y : Nat) (l r : Heap), Heap.node y l r ∈ heapSubtrees h →
      ∀ z ∈ heapElems l ++ heapElems r, y ≤ z) :
    ∀ (y : Nat) (l r : Heap), Heap.node y l r ∈ heapSubtrees (heapInsert x h) →
      ∀ z ∈ heapElems l ++ heapElems r, y ≤ z :=
  (isMinHeap_iff (heapInsert x h)).1 (heapInsert_isMinHeap x h ((isMinHeap_iff h).2 hh))

/-- Removing the minimum from a heap whose every node has a value at most all the
values in its two subtrees leaves a heap with the same property. -/
theorem heapExtractMin_preserves_order (h h' : Heap) (x : Nat)
    (hh : ∀ (y : Nat) (l r : Heap), Heap.node y l r ∈ heapSubtrees h →
      ∀ z ∈ heapElems l ++ heapElems r, y ≤ z)
    (hex : heapExtractMin h = some (x, h')) :
    ∀ (y : Nat) (l r : Heap), Heap.node y l r ∈ heapSubtrees h' →
      ∀ z ∈ heapElems l ++ heapElems r, y ≤ z :=
  (isMinHeap_iff h').1 (heapExtractMin_isMinHeap h h' x ((isMinHeap_iff h).2 hh) hex)
