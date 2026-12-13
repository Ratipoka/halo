/-!
# Heap sort with a binary min-heap

Heap sort builds a min-heap from the input list and then repeatedly removes the
minimum until the heap is empty. The removed values come out in non-decreasing
order, which sorts the list.

Here a heap is a binary tree of natural numbers. The heap operations are built on
one primitive, `heapMerge`, which combines two heaps into one. Inserting a value
merges a one-node heap into the heap, and removing the minimum removes the root and
merges its two subtrees.

Termination of the operations is part of the exercise, and the merge measure
`heapSize h1 + heapSize h2` must decrease at each recursive call.

The theorems at the end are to be proven: the output of heap sort is sorted, it is
a permutation of the input, and inserting a value into a heap or removing its
minimum keeps the order condition, under which every node's value is at most all
the values stored in its two subtrees.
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
decreasing_by all_goals sorry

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
decreasing_by all_goals sorry

/-- Heap sort: builds a heap from the list and drains it, which lists its values in
increasing order. -/
def heapSort (xs : List Nat) : List Nat :=
  heapDrain (heapOfList xs)

/-- The output of heap sort is sorted in non-decreasing order. -/
theorem heapSort_sorted (xs : List Nat) : List.Pairwise (· ≤ ·) (heapSort xs) := by
  sorry

/-- The output of heap sort is a permutation of its input. -/
theorem heapSort_perm (xs : List Nat) : List.Perm (heapSort xs) xs := by
  sorry

/-- Inserting a value into a heap whose every node has a value at most all the values
in its two subtrees gives a heap with the same property. -/
theorem heapInsert_preserves_order (x : Nat) (h : Heap)
    (hh : ∀ (y : Nat) (l r : Heap), Heap.node y l r ∈ heapSubtrees h →
      ∀ z ∈ heapElems l ++ heapElems r, y ≤ z) :
    ∀ (y : Nat) (l r : Heap), Heap.node y l r ∈ heapSubtrees (heapInsert x h) →
      ∀ z ∈ heapElems l ++ heapElems r, y ≤ z := by
  sorry

/-- Removing the minimum from a heap whose every node has a value at most all the
values in its two subtrees leaves a heap with the same property. -/
theorem heapExtractMin_preserves_order (h h' : Heap) (x : Nat)
    (hh : ∀ (y : Nat) (l r : Heap), Heap.node y l r ∈ heapSubtrees h →
      ∀ z ∈ heapElems l ++ heapElems r, y ≤ z)
    (hex : heapExtractMin h = some (x, h')) :
    ∀ (y : Nat) (l r : Heap), Heap.node y l r ∈ heapSubtrees h' →
      ∀ z ∈ heapElems l ++ heapElems r, y ≤ z := by
  sorry
