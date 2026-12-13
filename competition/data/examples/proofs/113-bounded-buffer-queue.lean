/-
  Example 113: Bounded Buffer Queue (proofs)

  Same definitions and theorem statements as the statements file, now with
  complete proofs. The invariant `BInv` says that the slot array keeps its size,
  that the head and the count stay within the capacity, and that the values
  pushed so far are exactly the values popped so far followed by the contents of
  the ring. Each operation preserves it, hence so does every sequence of operations.
  The helper lemmas about `readRing` express how reading the ring behaves when a
  single slot changes and when the ring advances.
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

/-- Invariant: the slot array has `capacity` slots, the head and the count are within
bounds, and the pushed values are the popped values followed by the contents. -/
def BInv (b : Buffer) : Prop :=
  b.slots.size = capacity ∧ b.head < capacity ∧ b.count ≤ capacity ∧
  b.pushed = b.popped ++ contents b

/-- The number of values read from the ring is the requested number. -/
theorem readRing_length (S : Array Nat) (s n : Nat) : (readRing S s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [readRing, ih]

/-- Reading one more value extends the reading of `n` values by the value in the next slot. -/
theorem readRing_snoc (S : Array Nat) (s n : Nat) :
    readRing S s n ++ [S.getD ((s + n) % capacity) 0] = readRing S s (n + 1) := by
  induction n generalizing s with
  | zero =>
    simp [readRing]
  | succ n ih =>
    have hidx : ((s + 1) % capacity + n) % capacity = (s + (n + 1)) % capacity := by
      unfold capacity
      omega
    have := ih ((s + 1) % capacity)
    rw [hidx] at this
    show (S.getD (s % capacity) 0 :: readRing S ((s + 1) % capacity) n) ++
        [S.getD ((s + (n + 1)) % capacity) 0] =
      S.getD (s % capacity) 0 :: readRing S ((s + 1) % capacity) (n + 1)
    rw [List.cons_append, this]

/-- Writing to a slot leaves the values read from the ring unchanged when the slot is not
among the slots being read. -/
theorem readRing_set_irrelevant (S : Array Nat) (j v : Nat) (s n : Nat)
    (h : ∀ i, i < n → (s + i) % capacity ≠ j) :
    readRing (S.setIfInBounds j v) s n = readRing S s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h0 : s % capacity ≠ j := by
      have := h 0 (Nat.zero_lt_succ n)
      simpa using this
    have hget : (S.setIfInBounds j v).getD (s % capacity) 0 = S.getD (s % capacity) 0 := by
      simp [Array.getD_eq_getD_getElem?, Ne.symm h0]
    have htail : ∀ i, i < n → ((s + 1) % capacity + i) % capacity ≠ j := by
      intro i hi
      have := h (i + 1) (Nat.succ_lt_succ hi)
      unfold capacity at this ⊢
      omega
    simp only [readRing]
    rw [hget, ih ((s + 1) % capacity) htail]

/-- Writing to a slot changes the value read at that slot. -/
theorem getD_setIfInBounds_self (S : Array Nat) (j v d : Nat) (h : j < S.size) :
    (S.setIfInBounds j v).getD j d = v := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- The initial buffer satisfies the invariant. -/
theorem bInv_empty : BInv emptyBuffer := by
  simp [BInv, emptyBuffer, contents, readRing, capacity]

/-- An accepted push preserves the invariant. -/
theorem bInv_push (b b' : Buffer) (x : Nat) (hI : BInv b) (hs : step b (.push x) = some b') :
    BInv b' := by
  obtain ⟨hsz, hhead, hcount, hhist⟩ := hI
  simp only [step] at hs
  split at hs
  · rename_i hlt
    cases hs
    have hidx : (b.head + b.count) % capacity < capacity :=
      Nat.mod_lt _ (by unfold capacity; omega)
    have hsz' : (b.slots.setIfInBounds ((b.head + b.count) % capacity) x).size = capacity := by
      rw [Array.size_setIfInBounds, hsz]
    have hread : readRing (b.slots.setIfInBounds ((b.head + b.count) % capacity) x) b.head b.count
        = readRing b.slots b.head b.count := by
      apply readRing_set_irrelevant
      intro i hi hc
      have h1 : (b.head + i) % capacity = (b.head + b.count) % capacity := hc
      unfold capacity at h1 hlt
      omega
    have hlast : (b.slots.setIfInBounds ((b.head + b.count) % capacity) x).getD
        ((b.head + b.count) % capacity) 0 = x :=
      getD_setIfInBounds_self _ _ _ _ (by rw [hsz]; exact hidx)
    refine ⟨hsz', hhead, hlt, ?_⟩
    show b.pushed ++ [x] = b.popped ++
      readRing (b.slots.setIfInBounds ((b.head + b.count) % capacity) x) b.head (b.count + 1)
    rw [← readRing_snoc, hlast, hread]
    simp only [contents] at hhist
    rw [hhist]
    simp [List.append_assoc]
  · cases hs

/-- An accepted pop preserves the invariant. -/
theorem bInv_pop (b b' : Buffer) (hI : BInv b) (hs : step b .pop = some b') :
    BInv b' := by
  obtain ⟨hsz, hhead, hcount, hhist⟩ := hI
  simp only [step] at hs
  split at hs
  · rename_i hpos
    cases hs
    obtain ⟨m, hm⟩ : ∃ m, b.count = m + 1 := ⟨b.count - 1, by omega⟩
    have hc : contents b = b.slots.getD (b.head % capacity) 0 ::
        readRing b.slots ((b.head + 1) % capacity) m := by
      unfold contents
      rw [hm]
      rfl
    refine ⟨hsz, Nat.mod_lt _ (by unfold capacity; omega), ?_, ?_⟩
    · show b.count - 1 ≤ capacity
      omega
    · show b.pushed = (b.popped ++ [b.slots.getD (b.head % capacity) 0]) ++
        readRing b.slots ((b.head + 1) % capacity) (b.count - 1)
      rw [hm, Nat.add_sub_cancel]
      rw [hc] at hhist
      rw [hhist]
      simp [List.append_assoc]
  · cases hs

/-- Applying one operation preserves the invariant, whether or not it is accepted. -/
theorem bInv_applyOp (b : Buffer) (op : Op) (hI : BInv b) : BInv (applyOp b op) := by
  unfold applyOp
  cases hs : step b op with
  | none => simpa using hI
  | some b' =>
    simp only [Option.getD_some]
    cases op with
    | push x => exact bInv_push b b' x hI hs
    | pop => exact bInv_pop b b' hI hs

/-- Any sequence of operations, started from a buffer satisfying the invariant, ends in a
buffer satisfying the invariant. -/
theorem bInv_foldl (ops : List Op) (b : Buffer) (hI : BInv b) :
    BInv (ops.foldl applyOp b) := by
  induction ops generalizing b with
  | nil => exact hI
  | cons op ops ih => exact ih _ (bInv_applyOp b op hI)

/-- The head of the ring and the slot array stay within bounds in every reachable buffer. -/
theorem slots_in_bounds (ops : List Op) :
    (runOps ops).head < capacity ∧ (runOps ops).slots.size = capacity := by
  have hI : BInv (runOps ops) := bInv_foldl ops emptyBuffer bInv_empty
  exact ⟨hI.2.1, hI.1⟩

/-- The number of elements never exceeds the capacity in any reachable buffer. -/
theorem count_within_capacity (ops : List Op) :
    (runOps ops).count ≤ capacity := by
  have hI : BInv (runOps ops) := bInv_foldl ops emptyBuffer bInv_empty
  exact hI.2.2.1

/-- The values popped so far are a prefix of the values pushed so far: the queue is FIFO
and loses and duplicates nothing. -/
theorem popped_prefix_of_pushed (ops : List Op) :
    (runOps ops).popped <+: (runOps ops).pushed := by
  have hI : BInv (runOps ops) := bInv_foldl ops emptyBuffer bInv_empty
  rw [hI.2.2.2]
  exact List.prefix_append _ _

/-- The contents of the ring are the values pushed and not yet popped, in order. -/
theorem contents_is_pushed_minus_popped (ops : List Op) :
    contents (runOps ops) = (runOps ops).pushed.drop (runOps ops).popped.length := by
  have hI : BInv (runOps ops) := bInv_foldl ops emptyBuffer bInv_empty
  rw [hI.2.2.2, List.drop_left']
  rfl

/-- A push to a full buffer is rejected. -/
theorem push_when_full_rejected (b : Buffer) (x : Nat) (h : b.count = capacity) :
    step b (.push x) = none := by
  simp [step, h]

/-- A pop from an empty buffer is rejected. -/
theorem pop_when_empty_rejected (b : Buffer) (h : b.count = 0) :
    step b .pop = none := by
  simp [step, h]
