/-
  Example 83: Two-List Functional Queue

  A first-in first-out queue of natural numbers, represented by two lists. The
  `front` list holds the elements ready to leave, in order. The `back` list holds
  recently added elements with the newest first, so reversing it gives the
  elements in arrival order. When the front runs out, the back is reversed and
  becomes the new front. This makes enqueue and dequeue cheap on average even
  though a single dequeue may reverse a long list.

  To be proven: the queue behaves as a list (enqueue appends, dequeue removes the
  first element), dequeue reports emptiness exactly when the queue is empty, the
  after every operation, an empty front comes with an empty back, and the
  amortized cost of each operation is constant under the potential function given
  by the length of the back list.
-/

/-- A FIFO queue of natural numbers: `front` lists the elements that leave first, in order; `back` lists the newer elements with the newest first. -/
structure Queue where
  front : List Nat
  back : List Nat

/-- The empty queue. -/
def Queue.empty : Queue := ⟨[], []⟩

/-- The elements of the queue in the order they will be dequeued. -/
def Queue.toList (q : Queue) : List Nat :=
  q.front ++ q.back.reverse

/-- Build a queue from a front and a back list; if the front is empty, the back is reversed into the front, so that an empty front always comes with an empty back. -/
def normalize (f b : List Nat) : Queue :=
  match f with
  | [] => ⟨b.reverse, []⟩
  | _ => ⟨f, b⟩

/-- Add an element at the back of the queue. -/
def Queue.enqueue (x : Nat) (q : Queue) : Queue :=
  normalize q.front (x :: q.back)

/-- Remove the element at the front of the queue, returning it with the remaining queue, or none if the queue is empty. -/
def Queue.dequeue (q : Queue) : Option (Nat × Queue) :=
  match normalize q.front q.back with
  | ⟨[], _⟩ => none
  | ⟨x :: f, b⟩ => some (x, normalize f b)

/-- Cost model for enqueue: one unit for the new cell, plus one unit per element moved when the back list is reversed into an empty front. -/
def enqueueCost (q : Queue) : Nat :=
  1 + (if q.front = [] then q.back.length else 0)

/-- Cost model for dequeue: one unit for the removal, plus one unit per element moved when the back list is reversed (which happens when the front has at most one element left). -/
def dequeueCost (q : Queue) : Nat :=
  1 + (if q.front.length ≤ 1 then q.back.length else 0)

/-- Enqueueing appends the new element at the end of the queue's elements. -/
theorem toList_enqueue (x : Nat) (q : Queue) :
    (q.enqueue x).toList = q.toList ++ [x] := by
  sorry

/-- Dequeueing returns the first element of the queue, and the remaining queue holds the other elements in order. -/
theorem dequeue_toList (q : Queue) (x : Nat) (q' : Queue)
    (h : q.dequeue = some (x, q')) :
    q.toList = x :: q'.toList := by
  sorry

/-- Dequeueing reports that nothing is available exactly when the queue has no elements. -/
theorem dequeue_eq_none_iff (q : Queue) :
    q.dequeue = none ↔ q.toList = [] := by
  sorry

/-- Enqueueing always leaves a queue whose front is empty only if its back is empty. -/
theorem enqueue_empty_front_gives_empty_back (x : Nat) (q : Queue) :
    (q.enqueue x).front = [] → (q.enqueue x).back = [] := by
  sorry

/-- Dequeueing always leaves a queue whose front is empty only if its back is empty. -/
theorem dequeue_empty_front_gives_empty_back (q : Queue) (x : Nat) (q' : Queue)
    (h : q.dequeue = some (x, q')) :
    q'.front = [] → q'.back = [] := by
  sorry

/-- Amortized cost of enqueue: its actual cost plus the change in the potential (length of the back list) is at most 2. -/
theorem enqueue_amortized (x : Nat) (q : Queue) :
    enqueueCost q + (q.enqueue x).back.length ≤ 2 + q.back.length := by
  sorry

/-- Amortized cost of dequeue: its actual cost plus the change in the potential (length of the back list) is at most 2. -/
theorem dequeue_amortized (q : Queue) (x : Nat) (q' : Queue)
    (h : q.dequeue = some (x, q')) :
    dequeueCost q + q'.back.length ≤ 2 + q.back.length := by
  sorry
