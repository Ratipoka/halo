/-
  Example 83: Two-List Functional Queue (proofs)

  Same definitions and statements as the statements file, with complete proofs.
  The helper `normalize` is the only place where the back list is reversed, and
  its two facts drive everything: it preserves the list of elements, and it
  always returns a queue whose empty front comes with an empty back. The
  amortized bounds use the length of the back list as the potential: reversing
  the back list costs its length and resets the potential to zero.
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

/-- Normalizing keeps the element order: the result lists the front followed by the reversed back. -/
theorem toList_normalize (f b : List Nat) :
    (normalize f b).toList = f ++ b.reverse := by
  cases f with
  | nil => simp [normalize, Queue.toList]
  | cons a fs => rfl

/-- A normalized queue with an empty front also has an empty back. -/
theorem normalize_empty_front_gives_empty_back (f b : List Nat) :
    (normalize f b).front = [] → (normalize f b).back = [] := by
  cases f with
  | nil => simp [normalize]
  | cons a fs => simp [normalize]

/-- Enqueueing appends the new element at the end of the queue's elements. -/
theorem toList_enqueue (x : Nat) (q : Queue) :
    (q.enqueue x).toList = q.toList ++ [x] := by
  unfold Queue.enqueue
  rw [toList_normalize]
  simp [Queue.toList]

/-- Describes a successful dequeue: the normalized queue has a first element x and the rest of the front, and the new queue normalizes that rest with the normalized back. -/
theorem dequeue_spec (q : Queue) (x : Nat) (q' : Queue)
    (h : q.dequeue = some (x, q')) :
    ∃ f, (normalize q.front q.back).front = x :: f ∧
      q' = normalize f (normalize q.front q.back).back := by
  unfold Queue.dequeue at h
  generalize hn : normalize q.front q.back = n at h ⊢
  cases n with
  | mk fr bk =>
    cases fr with
    | nil => simp at h
    | cons y f =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨f, rfl, rfl⟩

/-- Dequeueing returns the first element of the queue, and the remaining queue holds the other elements in order. -/
theorem dequeue_toList (q : Queue) (x : Nat) (q' : Queue)
    (h : q.dequeue = some (x, q')) :
    q.toList = x :: q'.toList := by
  obtain ⟨f, hf, hq'⟩ := dequeue_spec q x q' h
  have h1 : q.toList = (normalize q.front q.back).toList := (toList_normalize _ _).symm
  rw [h1]
  have h2 : (normalize q.front q.back).toList =
      (normalize q.front q.back).front ++ (normalize q.front q.back).back.reverse := rfl
  rw [h2, hf, hq', toList_normalize]
  rfl

/-- Dequeueing reports that nothing is available exactly when the queue has no elements. -/
theorem dequeue_eq_none_iff (q : Queue) :
    q.dequeue = none ↔ q.toList = [] := by
  have h1 : q.toList = (normalize q.front q.back).toList := (toList_normalize _ _).symm
  have h2 : ∀ n : Queue, n.toList = n.front ++ n.back.reverse := fun n => rfl
  have hemp := normalize_empty_front_gives_empty_back q.front q.back
  unfold Queue.dequeue
  rw [h1, h2]
  generalize hn : normalize q.front q.back = n at hemp ⊢
  cases n with
  | mk fr bk =>
    cases fr with
    | nil =>
      have hb : bk = [] := hemp rfl
      subst hb
      simp
    | cons y f => simp

/-- Enqueueing always leaves a queue whose front is empty only if its back is empty. -/
theorem enqueue_empty_front_gives_empty_back (x : Nat) (q : Queue) :
    (q.enqueue x).front = [] → (q.enqueue x).back = [] :=
  normalize_empty_front_gives_empty_back q.front (x :: q.back)

/-- Dequeueing always leaves a queue whose front is empty only if its back is empty. -/
theorem dequeue_empty_front_gives_empty_back (q : Queue) (x : Nat) (q' : Queue)
    (h : q.dequeue = some (x, q')) :
    q'.front = [] → q'.back = [] := by
  obtain ⟨f, _, hq'⟩ := dequeue_spec q x q' h
  rw [hq']
  exact normalize_empty_front_gives_empty_back f _

/-- Amortized cost of enqueue: its actual cost plus the change in the potential (length of the back list) is at most 2. -/
theorem enqueue_amortized (x : Nat) (q : Queue) :
    enqueueCost q + (q.enqueue x).back.length ≤ 2 + q.back.length := by
  cases q with
  | mk f b =>
    cases f with
    | nil => simp [Queue.enqueue, normalize, enqueueCost]
    | cons a fs =>
      simp [Queue.enqueue, normalize, enqueueCost]
      omega

/-- Amortized cost of dequeue: its actual cost plus the change in the potential (length of the back list) is at most 2. -/
theorem dequeue_amortized (q : Queue) (x : Nat) (q' : Queue)
    (h : q.dequeue = some (x, q')) :
    dequeueCost q + q'.back.length ≤ 2 + q.back.length := by
  obtain ⟨f, hf, hq'⟩ := dequeue_spec q x q' h
  cases q with
  | mk fr b =>
    cases fr with
    | nil =>
      simp only [normalize] at hq'
      subst hq'
      cases f <;> simp [dequeueCost] <;> omega
    | cons a fs =>
      cases fs with
      | nil =>
        simp only [normalize, List.cons.injEq] at hf hq'
        obtain ⟨-, rfl⟩ := hf
        subst hq'
        simp [dequeueCost]
      | cons c cs =>
        simp only [normalize] at hq'
        subst hq'
        cases f <;> simp [dequeueCost] <;> omega
