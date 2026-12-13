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

/-- Invariant of the lock: a process is critical exactly when it is the owner of the
lock. -/
def Good (s : State) : Prop :=
  ∀ j, s.owner = some j ↔ s.st j = PState.critical

/-- The initial system satisfies the invariant. -/
theorem good_initial : Good initial := by
  intro j
  simp [initial]

/-- Every single operation preserves the invariant. -/
theorem good_step (s : State) (o : Op) (h : Good s) : Good (step s o) := by
  intro j
  cases o with
  | request i =>
    by_cases hc : i < numProcs ∧ s.st i = .idle
    · have hs : step s (.request i) = { s with st := fun k => if k = i then .waiting else s.st k } := by
        simp [step, hc]
      rw [hs]
      have hj := h j
      by_cases hji : j = i
      · subst hji
        simp_all
      · simpa [hji] using hj
    · have hs : step s (.request i) = s := by
        simp [step, hc]
      rw [hs]
      exact h j
  | acquire i =>
    by_cases hc : i < numProcs ∧ s.st i = .waiting ∧ s.owner = none
    · have hs : step s (.acquire i) =
          { st := fun k => if k = i then .critical else s.st k, owner := some i } := by
        simp [step, hc]
      rw [hs]
      have hj := h j
      by_cases hji : j = i
      · subst hji
        simp
      · have hnot : s.st j ≠ PState.critical := by
          intro hcrit
          have := hj.mpr hcrit
          rw [hc.2.2] at this
          cases this
        have hij : i ≠ j := fun h' => hji h'.symm
        simp [hji, hnot, hij]
    · have hs : step s (.acquire i) = s := by
        simp [step, hc]
      rw [hs]
      exact h j
  | release i =>
    by_cases hc : s.owner = some i
    · have hs : step s (.release i) =
          { st := fun k => if k = i then .idle else s.st k, owner := none } := by
        simp [step, hc]
      rw [hs]
      have hj := h j
      by_cases hji : j = i
      · subst hji
        simp_all
      · have hnot : s.owner ≠ some j := by
          rw [hc]
          intro heq
          exact hji (Option.some.inj heq).symm
        have hnc : s.st j ≠ PState.critical := fun hcrit => hnot (hj.mpr hcrit)
        simp [hji, hnc]
    · have hs : step s (.release i) = s := by
        simp [step, hc]
      rw [hs]
      exact h j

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

/-- Mutual exclusion: after any sequence of operations, two processes that are both
critical are the same process. -/
theorem mutual_exclusion (ops : List Op) (i j : Nat)
    (hi : (run initial ops).st i = PState.critical)
    (hj : (run initial ops).st j = PState.critical) :
    i = j := by
  have hg := good_run ops initial good_initial
  have hi' := (hg i).mpr hi
  have hj' := (hg j).mpr hj
  exact Option.some.inj (hi'.symm.trans hj')

/-- The lock is held exactly when some process is critical, after any sequence of
operations. -/
theorem lock_held_iff_critical (ops : List Op) :
    (run initial ops).owner ≠ none ↔ ∃ i, (run initial ops).st i = PState.critical := by
  have hg := good_run ops initial good_initial
  constructor
  · intro hne
    cases hown : (run initial ops).owner with
    | none => exact absurd hown hne
    | some i => exact ⟨i, (hg i).mp hown⟩
  · rintro ⟨i, hi⟩
    have := (hg i).mpr hi
    rw [this]
    simp

/-- A release by a process that does not own the lock is rejected: the state is
unchanged. -/
theorem release_by_non_owner_rejected (s : State) (i : Nat) (h : s.owner ≠ some i) :
    step s (.release i) = s := by
  simp [step, h]
