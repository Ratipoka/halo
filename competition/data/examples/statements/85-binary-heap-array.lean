/-
  Example 85: Binary Min-Heap in an Array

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
decreasing_by sorry

/-- Position c replaces the running position m when c is an existing position holding a strictly smaller entry than m. -/
def lessAt (a : Array Nat) (c m : Nat) : Nat :=
  if c < a.size ∧ a.getD c 0 < a.getD m 0 then c else m

/-- The position among i and its existing children that holds the smallest entry; ties keep the earlier position. -/
def smallestAt (a : Array Nat) (i : Nat) : Nat :=
  lessAt a (2 * i + 2) (lessAt a (2 * i + 1) i)

/-- Move the entry at position i down, swapping with its smallest child, while a child is smaller. -/
def siftDown (a : Array Nat) (i : Nat) : Array Nat :=
  if smallestAt a i ≠ i then siftDown (swapAt a i (smallestAt a i)) (smallestAt a i) else a
termination_by a.size - i
decreasing_by sorry

/-- Insert a value: place it at the end of the heap and move it up into position. -/
def heapInsert (x : Nat) (a : Array Nat) : Array Nat :=
  siftUp (a.push x) a.size

/-- Remove the minimum: return it together with the heap that remains, or none for an empty heap. -/
def extractMin (a : Array Nat) : Option (Nat × Array Nat) :=
  if 0 < a.size then
    some (a.getD 0 0, siftDown ((a.pop).setIfInBounds 0 (a.getD (a.size - 1) 0)) 0)
  else none

/-- Inserting into a heap gives a heap. -/
theorem heapInsert_isHeap (x : Nat) (a : Array Nat) (h : IsHeap a) :
    IsHeap (heapInsert x a) := by
  sorry

/-- Inserting a value adds exactly that value to the multiset of stored elements. -/
theorem heapInsert_perm (x : Nat) (a : Array Nat) :
    (heapInsert x a).toList.Perm (x :: a.toList) := by
  sorry

/-- Extracting the minimum from a heap leaves a heap. -/
theorem extractMin_isHeap (a : Array Nat) (h : IsHeap a) (m : Nat) (a' : Array Nat)
    (hx : extractMin a = some (m, a')) :
    IsHeap a' := by
  sorry

/-- The extracted value is the minimum of the stored elements. -/
theorem extractMin_is_min (a : Array Nat) (h : IsHeap a) (m : Nat) (a' : Array Nat)
    (hx : extractMin a = some (m, a')) :
    m ∈ a.toList ∧ ∀ y ∈ a.toList, m ≤ y := by
  sorry

/-- Extracting the minimum removes exactly that value from the multiset of stored elements. -/
theorem extractMin_perm (a : Array Nat) (m : Nat) (a' : Array Nat)
    (hx : extractMin a = some (m, a')) :
    a.toList.Perm (m :: a'.toList) := by
  sorry
