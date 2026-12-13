/-!
# Mutex lock protocol

Several processes compete for one shared lock. There are three processes, identified
by the numbers `0`, `1` and `2`. Each process is in one of three states: `idle` (not
interested in the lock), `waiting` (has requested the lock) or `critical` (inside its
critical section, holding the lock). The lock has an owner, which is either a process
or nobody.

Operations:
* `request i`: an idle process `i` asks for the lock and starts waiting.
* `acquire i`: a waiting process `i` takes the lock if it is free; it becomes critical.
* `release i`: process `i` gives the lock back. This is rejected unless `i` is the
  current owner.

Any operation that is not allowed in the current state, or that names a process outside
`0`, `1`, `2`, leaves the state unchanged.

To prove, for every sequence of operations applied to the initial state:
* mutual exclusion: at most one process is critical at any time;
* the lock is held exactly when some process is critical;
* only the owner of the lock can release it: any release by another process changes
  nothing.
-/

/-- The state of one process with respect to the lock. -/
inductive PState where
  | idle
  | waiting
  | critical
  deriving DecidableEq

/-- Number of processes competing for the lock. Their identifiers are `0`, `1` and
`2`. -/
def numProcs : Nat := 3

/-- Operations of the lock protocol, each naming the process that performs it. -/
inductive Op where
  | request (i : Nat)
  | acquire (i : Nat)
  | release (i : Nat)

/-- The system state: the state of each process, and the current owner of the lock
(`none` when the lock is free). -/
structure State where
  st : Nat → PState
  owner : Option Nat

/-- The system before any operation: every process is idle and the lock is free. -/
def initial : State where
  st := fun _ => .idle
  owner := none

/-- Effect of one operation. -/
def step (s : State) : Op → State
  | .request i =>
    if i < numProcs ∧ s.st i = .idle then
      { s with st := fun j => if j = i then .waiting else s.st j }
    else
      s
  | .acquire i =>
    if i < numProcs ∧ s.st i = .waiting ∧ s.owner = none then
      { st := fun j => if j = i then .critical else s.st j, owner := some i }
    else
      s
  | .release i =>
    if s.owner = some i then
      { st := fun j => if j = i then .idle else s.st j, owner := none }
    else
      s

/-- The state reached from `s` after applying the operations in order. -/
def run (s : State) : List Op → State
  | [] => s
  | o :: os => run (step s o) os

/-- Mutual exclusion: after any sequence of operations, two processes that are both
critical are the same process. -/
theorem mutual_exclusion (ops : List Op) (i j : Nat)
    (hi : (run initial ops).st i = PState.critical)
    (hj : (run initial ops).st j = PState.critical) :
    i = j := by
  sorry

/-- The lock is held exactly when some process is critical, after any sequence of
operations. -/
theorem lock_held_iff_critical (ops : List Op) :
    (run initial ops).owner ≠ none ↔ ∃ i, (run initial ops).st i = PState.critical := by
  sorry

/-- A release by a process that does not own the lock is rejected: the state is
unchanged. -/
theorem release_by_non_owner_rejected (s : State) (i : Nat) (h : s.owner ≠ some i) :
    step s (.release i) = s := by
  sorry
