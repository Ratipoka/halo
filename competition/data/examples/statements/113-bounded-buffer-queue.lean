/-!
# Example 113: Bounded Buffer Queue

A FIFO queue of natural numbers stored in a ring buffer: a fixed array of
`capacity` slots, a `head` index (the slot of the oldest element) and a `count`
of elements. Operations: `push x` (appends at the back, rejected when the buffer
is full) and `pop` (removes and returns the front, rejected when it is empty).
The history of pushed and popped values is recorded in `pushed` and `popped`
only so that the FIFO guarantee can be stated. The ring is read by `readRing`,
which wraps around at the end of the array; `contents` gives the elements
currently stored, oldest first.

To be proven: the head and the slot array always stay within bounds; the
number of elements never exceeds the capacity; the values popped so far form a
prefix of the values pushed so far (FIFO, nothing lost or duplicated); the
contents of the ring are the pushed values not yet popped, in order; and a push
to a full buffer or a pop from an empty one is rejected.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- The number of slots of the ring buffer. -/
def capacity : Nat := 4

/-- Read `n` values from the ring, starting at slot `start` and wrapping around at the
end of the array. -/
def readRing (slots : Array Nat) (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => slots.getD (start % capacity) 0 :: readRing slots ((start + 1) % capacity) n

/-- A bounded FIFO queue stored in a ring of `capacity` slots: `head` is the slot of the
oldest element and `count` the number of elements. The lists `pushed` and `popped` record
the whole history of values pushed and popped, in order; they are kept for stating the
FIFO guarantee. -/
structure Buffer where
  slots : Array Nat
  head : Nat
  count : Nat
  pushed : List Nat
  popped : List Nat

/-- The buffer with all slots zero, no element, and no history. -/
def emptyBuffer : Buffer :=
  { slots := Array.replicate capacity 0, head := 0, count := 0, pushed := [], popped := [] }

/-- The elements currently in the buffer, oldest first. -/
def contents (b : Buffer) : List Nat :=
  readRing b.slots b.head b.count

/-- Operations: push a value at the back, or pop the value at the front. -/
inductive Op where
  | push (x : Nat)
  | pop

/-- Apply one operation. Pushing to a full buffer and popping from an empty one are
rejected, returning `none`. -/
def step (b : Buffer) : Op → Option Buffer
  | .push x =>
    if b.count < capacity then
      some { b with
        slots := b.slots.setIfInBounds ((b.head + b.count) % capacity) x,
        count := b.count + 1,
        pushed := b.pushed ++ [x] }
    else none
  | .pop =>
    if 0 < b.count then
      some { b with
        head := (b.head + 1) % capacity,
        count := b.count - 1,
        popped := b.popped ++ [b.slots.getD (b.head % capacity) 0] }
    else none

/-- Apply one operation, leaving the buffer unchanged when it is rejected. -/
def applyOp (b : Buffer) (op : Op) : Buffer :=
  (step b op).getD b

/-- The buffer reached from the empty one by applying the operations in order. -/
def runOps (ops : List Op) : Buffer :=
  ops.foldl applyOp emptyBuffer

/-- The head of the ring and the slot array stay within bounds in every reachable buffer. -/
theorem slots_in_bounds (ops : List Op) :
    (runOps ops).head < capacity ∧ (runOps ops).slots.size = capacity := by
  sorry

/-- The number of elements never exceeds the capacity in any reachable buffer. -/
theorem count_within_capacity (ops : List Op) :
    (runOps ops).count ≤ capacity := by
  sorry

/-- The values popped so far are a prefix of the values pushed so far: the queue is FIFO
and loses and duplicates nothing. -/
theorem popped_prefix_of_pushed (ops : List Op) :
    (runOps ops).popped <+: (runOps ops).pushed := by
  sorry

/-- The contents of the ring are the values pushed and not yet popped, in order. -/
theorem contents_is_pushed_minus_popped (ops : List Op) :
    contents (runOps ops) = (runOps ops).pushed.drop (runOps ops).popped.length := by
  sorry

/-- A push to a full buffer is rejected. -/
theorem push_when_full_rejected (b : Buffer) (x : Nat) (h : b.count = capacity) :
    step b (.push x) = none := by
  sorry

/-- A pop from an empty buffer is rejected. -/
theorem pop_when_empty_rejected (b : Buffer) (h : b.count = 0) :
    step b .pop = none := by
  sorry
