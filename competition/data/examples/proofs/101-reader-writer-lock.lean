/-!
# Reader-writer lock

A lock shared by four processes (identified by the numbers `0`, `1`, `2` and `3`). It
lets many readers use the resource at the same time, or one writer, but never both.

Each process is idle, reading or writing. The lock keeps a flag telling whether a
writer is active, and a counter of the active readers.

Operations:
* `startRead i`: an idle process `i` starts reading. It is allowed only when no writer
  is active.
* `endRead i`: a reading process `i` stops reading.
* `startWrite i`: an idle process `i` starts writing. It is allowed only when no reader
  and no writer is active.
* `endWrite i`: a writing process `i` stops writing.

Any operation that is not allowed in the current state, or that names a process outside
`0` to `3`, leaves the state unchanged.

To prove, for every sequence of operations applied to the initial lock:
* a writer and a reader are never active at the same time;
* two writers are never active at the same time;
* the reader counter always equals the number of processes that are reading.
-/

/-- The activity of one process with respect to the lock. -/
inductive Activity where
  | idle
  | reading
  | writing
  deriving DecidableEq

/-- Number of processes sharing the lock. Their identifiers are `0`, `1`, `2` and `3`. -/
def numProcs : Nat := 4

/-- Operations on the lock, each naming the process that performs it. -/
inductive Op where
  | startRead (i : Nat)
  | endRead (i : Nat)
  | startWrite (i : Nat)
  | endWrite (i : Nat)

/-- The state of the lock: the activity of each process, whether a writer is active,
and the number of active readers. -/
structure State where
  procs : Nat → Activity
  writer : Bool
  readers : Nat

/-- The lock before any operation: every process is idle, no writer, no reader. -/
def initial : State where
  procs := fun _ => .idle
  writer := false
  readers := 0

/-- The number of processes among `0`, ..., `n - 1` that are reading. -/
def countReading (p : Nat → Activity) : Nat → Nat
  | 0 => 0
  | n + 1 => (if p n = .reading then 1 else 0) + countReading p n

/-- Effect of one operation on the lock. -/
def step (s : State) : Op → State
  | .startRead i =>
    if i < numProcs ∧ s.procs i = .idle ∧ s.writer = false then
      { procs := fun j => if j = i then .reading else s.procs j
        writer := s.writer
        readers := s.readers + 1 }
    else
      s
  | .endRead i =>
    if s.procs i = .reading then
      { procs := fun j => if j = i then .idle else s.procs j
        writer := s.writer
        readers := s.readers - 1 }
    else
      s
  | .startWrite i =>
    if i < numProcs ∧ s.procs i = .idle ∧ s.readers = 0 ∧ s.writer = false then
      { procs := fun j => if j = i then .writing else s.procs j
        writer := true
        readers := s.readers }
    else
      s
  | .endWrite i =>
    if s.procs i = .writing then
      { procs := fun j => if j = i then .idle else s.procs j
        writer := false
        readers := s.readers }
    else
      s

/-- The state reached from `s` after applying the operations in order. -/
def run (s : State) : List Op → State
  | [] => s
  | o :: os => run (step s o) os

/-- Invariant of the lock: a writer is active exactly when a process is writing, a
writer excludes all readers, at most one process writes, the reader counter matches the
processes that read, and processes outside the range are idle. -/
def Good (s : State) : Prop :=
  (∀ i, s.procs i = .writing → s.writer = true) ∧
  (s.writer = true → ∀ j, s.procs j ≠ .reading) ∧
  (∀ i j, s.procs i = .writing → s.procs j = .writing → i = j) ∧
  s.readers = countReading s.procs numProcs ∧
  (∀ j, numProcs ≤ j → s.procs j = .idle)

/-- Updating one process outside the first `n` processes does not change the count of
readers among the first `n`. -/
theorem count_set_outside (p : Nat → Activity) (i : Nat) (v : Activity) (n : Nat)
    (h : n ≤ i) :
    countReading (fun j => if j = i then v else p j) n = countReading p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hne : n ≠ i := by omega
    simp only [countReading, hne, ↓reduceIte]
    rw [ih (by omega)]

/-- Updating one process among the first `n` changes the count of readers exactly as
the activity of that process changes. -/
theorem count_set_inside (p : Nat → Activity) (i : Nat) (v : Activity) (n : Nat)
    (h : i < n) :
    countReading (fun j => if j = i then v else p j) n + (if p i = .reading then 1 else 0)
      = countReading p n + (if v = .reading then 1 else 0) := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
    by_cases hin : i = n
    · subst hin
      have hout := count_set_outside p i v i (Nat.le_refl i)
      simp only [countReading, ↓reduceIte]
      omega
    · have hlt : i < n := by omega
      have hne : n ≠ i := fun h' => hin h'.symm
      have hih := ih hlt
      simp only [countReading, hne, ↓reduceIte]
      omega

/-- If no process is counted among the first `n`, none of them is reading. -/
theorem count_zero_no_reading (p : Nat → Activity) (n : Nat) (h : countReading p n = 0) :
    ∀ j, j < n → p j ≠ .reading := by
  induction n with
  | zero =>
    intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro j hj
    simp only [countReading] at h
    have h2 : countReading p n = 0 := by
      split at h <;> omega
    by_cases hjn : j = n
    · subst hjn
      intro hr
      simp [hr] at h
    · exact ih h2 j (by omega)

/-- The initial lock satisfies the invariant. -/
theorem good_initial : Good initial := by
  have hN : numProcs = 4 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    simp [initial] at h
  · intro h
    simp [initial] at h
  · intro i j h
    simp [initial] at h
  · rfl
  · intro j _
    simp [initial]

/-- Every single operation preserves the invariant. -/
theorem good_step (s : State) (o : Op) (h : Good s) : Good (step s o) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  cases o with
  | startRead i =>
    by_cases hc : i < numProcs ∧ s.procs i = .idle ∧ s.writer = false
    · obtain ⟨hi, hidle, hw⟩ := hc
      have hs : step s (.startRead i) = { s with procs := (fun j => if j = i then .reading else s.procs j), readers := s.readers + 1 } := by
        simp [step, hi, hidle, hw]
      rw [hs]
      have hnw : ∀ k, s.procs k ≠ .writing := fun k hk => by
        have := c1 k hk
        rw [hw] at this
        cases this
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        exfalso
        by_cases hki : k = i
        · simp [hki] at hk
        · simp [hki] at hk
          exact hnw k hk
      · intro hw'
        rw [hw] at hw'
        cases hw'
      · intro a b ha
        exfalso
        by_cases hai : a = i
        · simp [hai] at ha
        · simp [hai] at ha
          exact hnw a ha
      · show s.readers + 1 = countReading (fun j => if j = i then .reading else s.procs j) numProcs
        have key := count_set_inside s.procs i .reading numProcs hi
        rw [hidle] at key
        simp at key
        rw [c4]
        omega
      · intro j hj
        have hji : j ≠ i := by omega
        show (if j = i then Activity.reading else s.procs j) = .idle
        simp [hji, c5 j hj]
    · have hs : step s (.startRead i) = s := by
        simp [step, hc]
      rw [hs]
      exact ⟨c1, c2, c3, c4, c5⟩
  | endRead i =>
    by_cases hc : s.procs i = .reading
    · have hi : i < numProcs := by
        cases Nat.lt_or_ge i numProcs with
        | inl h => exact h
        | inr h =>
          have h5 := c5 i h
          rw [h5] at hc
          cases hc
      have hs : step s (.endRead i) = { s with procs := (fun j => if j = i then .idle else s.procs j), readers := s.readers - 1 } := by
        simp [step, hc]
      rw [hs]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        by_cases hki : k = i
        · simp [hki] at hk
        · simp [hki] at hk
          exact c1 k hk
      · intro hw j
        show (if j = i then Activity.idle else s.procs j) ≠ .reading
        by_cases hji : j = i
        · simp [hji]
        · simp [hji]
          exact c2 hw j
      · intro a b ha hb
        have ha' : s.procs a = .writing := by
          by_cases hai : a = i
          · simp [hai] at ha
          · simp [hai] at ha
            exact ha
        have hb' : s.procs b = .writing := by
          by_cases hbi : b = i
          · simp [hbi] at hb
          · simp [hbi] at hb
            exact hb
        exact c3 a b ha' hb'
      · show s.readers - 1 = countReading (fun j => if j = i then .idle else s.procs j) numProcs
        have key := count_set_inside s.procs i .idle numProcs hi
        rw [hc] at key
        simp at key
        rw [c4]
        omega
      · intro j hj
        have hji : j ≠ i := by omega
        show (if j = i then Activity.idle else s.procs j) = .idle
        simp [hji, c5 j hj]
    · have hs : step s (.endRead i) = s := by
        simp [step, hc]
      rw [hs]
      exact ⟨c1, c2, c3, c4, c5⟩
  | startWrite i =>
    by_cases hc : i < numProcs ∧ s.procs i = .idle ∧ s.readers = 0 ∧ s.writer = false
    · obtain ⟨hi, hidle, hr0, hw⟩ := hc
      have hs : step s (.startWrite i) = { s with procs := (fun j => if j = i then .writing else s.procs j), writer := true } := by
        simp [step, hi, hidle, hr0, hw]
      rw [hs]
      have hnr : ∀ j, s.procs j ≠ .reading := by
        intro j
        by_cases hj : j < numProcs
        · exact count_zero_no_reading s.procs numProcs (by rw [← c4]; exact hr0) j hj
        · rw [c5 j (by omega)]
          decide
      have hnw : ∀ k, s.procs k ≠ .writing := fun k hk => by
        have := c1 k hk
        rw [hw] at this
        cases this
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k _
        rfl
      · intro _ j
        show (if j = i then Activity.writing else s.procs j) ≠ .reading
        by_cases hji : j = i
        · simp [hji]
        · simp [hji]
          exact hnr j
      · intro a b ha hb
        by_cases hai : a = i
        · by_cases hbi : b = i
          · rw [hai, hbi]
          · exfalso
            simp [hbi] at hb
            exact hnw b hb
        · exfalso
          simp [hai] at ha
          exact hnw a ha
      · show s.readers = countReading (fun j => if j = i then .writing else s.procs j) numProcs
        have key := count_set_inside s.procs i .writing numProcs hi
        rw [hidle] at key
        simp at key
        rw [c4]
        omega
      · intro j hj
        have hji : j ≠ i := by omega
        show (if j = i then Activity.writing else s.procs j) = .idle
        simp [hji, c5 j hj]
    · have hs : step s (.startWrite i) = s := by
        simp [step, hc]
      rw [hs]
      exact ⟨c1, c2, c3, c4, c5⟩
  | endWrite i =>
    by_cases hc : s.procs i = .writing
    · have hi : i < numProcs := by
        cases Nat.lt_or_ge i numProcs with
        | inl h => exact h
        | inr h =>
          have h5 := c5 i h
          rw [h5] at hc
          cases hc
      have hs : step s (.endWrite i) = { s with procs := (fun j => if j = i then .idle else s.procs j), writer := false } := by
        simp [step, hc]
      rw [hs]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        exfalso
        by_cases hki : k = i
        · simp [hki] at hk
        · simp [hki] at hk
          exact hki (c3 k i hk hc)
      · intro hw
        cases hw
      · intro a b ha
        exfalso
        by_cases hai : a = i
        · simp [hai] at ha
        · simp [hai] at ha
          exact hai (c3 a i ha hc)
      · show s.readers = countReading (fun j => if j = i then .idle else s.procs j) numProcs
        have key := count_set_inside s.procs i .idle numProcs hi
        rw [hc] at key
        simp at key
        rw [c4]
        omega
      · intro j hj
        have hji : j ≠ i := by omega
        show (if j = i then Activity.idle else s.procs j) = .idle
        simp [hji, c5 j hj]
    · have hs : step s (.endWrite i) = s := by
        simp [step, hc]
      rw [hs]
      exact ⟨c1, c2, c3, c4, c5⟩

/-- The invariant holds after any sequence of operations, starting from a state that
satisfies it. -/
theorem good_run (ops : List Op) : ∀ s : State, Good s → Good (run s ops) := by
  induction ops with
  | nil =>
    intro s h
    exact h
  | cons o os ih =>
    intro s h
    exact ih (step s o) (good_step s o h)

/-- A writer and a reader are never active at the same time, after any sequence of
operations from the initial lock. -/
theorem no_writer_with_reader (ops : List Op) (i j : Nat)
    (hw : (run initial ops).procs i = Activity.writing) :
    (run initial ops).procs j ≠ Activity.reading := by
  obtain ⟨c1, c2, _, _, _⟩ := good_run ops initial good_initial
  exact c2 (c1 i hw) j

/-- Two writers are never active at the same time, after any sequence of operations
from the initial lock. -/
theorem no_two_writers (ops : List Op) (i j : Nat)
    (hi : (run initial ops).procs i = Activity.writing)
    (hj : (run initial ops).procs j = Activity.writing) :
    i = j := by
  obtain ⟨_, _, c3, _, _⟩ := good_run ops initial good_initial
  exact c3 i j hi hj

/-- The reader counter always equals the number of processes that are reading, after any
sequence of operations from the initial lock. -/
theorem reader_count_correct (ops : List Op) :
    (run initial ops).readers = countReading (run initial ops).procs numProcs := by
  obtain ⟨_, _, _, c4, _⟩ := good_run ops initial good_initial
  exact c4
