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

/-- A writer and a reader are never active at the same time, after any sequence of
operations from the initial lock. -/
theorem no_writer_with_reader (ops : List Op) (i j : Nat)
    (hw : (run initial ops).procs i = Activity.writing) :
    (run initial ops).procs j ≠ Activity.reading := by
  sorry

/-- Two writers are never active at the same time, after any sequence of operations
from the initial lock. -/
theorem no_two_writers (ops : List Op) (i j : Nat)
    (hi : (run initial ops).procs i = Activity.writing)
    (hj : (run initial ops).procs j = Activity.writing) :
    i = j := by
  sorry

/-- The reader counter always equals the number of processes that are reading, after any
sequence of operations from the initial lock. -/
theorem reader_count_correct (ops : List Op) :
    (run initial ops).readers = countReading (run initial ops).procs numProcs := by
  sorry
