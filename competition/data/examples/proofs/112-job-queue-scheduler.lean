/-
  Example 112: Job Queue Scheduler (proofs)

  Same definitions and theorem statements as the statements file, now with
  complete proofs. The invariant `QInv` says that the running list never exceeds
  the number of workers, that every job id that was handed out sits in exactly
  one of the four state lists, and that no retry count exceeds the maximum.
  Every operation preserves it, hence so does every sequence of operations.
-/

/-- The number of workers that can run jobs at the same time. -/
def workerCount : Nat := 2

/-- The number of times a failed job may be sent back to the queue. -/
def maxRetries : Nat := 3

/-- The scheduler. Jobs are identified by natural numbers, and each job is in one of
four state lists: waiting (`pending`), being processed (`running`), finished (`done`)
or failed (`failed`). `retries` counts how many times each job has been retried. -/
structure Queue where
  nextId : Nat
  pending : List Nat
  running : List Nat
  done : List Nat
  failed : List Nat
  retries : Nat → Nat

/-- Operations: submit a new job, start a waiting job on a free worker, finish or
fail a running job, and retry a failed job. -/
inductive Op where
  | submit
  | start (id : Nat)
  | finish (id : Nat)
  | fail (id : Nat)
  | retry (id : Nat)

/-- The scheduler with no jobs at all. -/
def emptyQueue : Queue :=
  { nextId := 0, pending := [], running := [], done := [], failed := [], retries := fun _ => 0 }

/-- Apply one operation. The result is `none` when the operation is rejected: starting
needs a waiting job and a free worker; finishing and failing need a running job; and a
retry needs a failed job that has not used up its retries. -/
def step (s : Queue) : Op → Option Queue
  | .submit =>
    some { s with nextId := s.nextId + 1, pending := s.pending ++ [s.nextId] }
  | .start id =>
    if id ∈ s.pending ∧ s.running.length < workerCount then
      some { s with pending := s.pending.erase id, running := s.running ++ [id] }
    else none
  | .finish id =>
    if id ∈ s.running then
      some { s with running := s.running.erase id, done := id :: s.done }
    else none
  | .fail id =>
    if id ∈ s.running then
      some { s with running := s.running.erase id, failed := id :: s.failed }
    else none
  | .retry id =>
    if id ∈ s.failed ∧ s.retries id < maxRetries then
      some { s with
        failed := s.failed.erase id,
        pending := s.pending ++ [id],
        retries := fun k => if k = id then s.retries id + 1 else s.retries k }
    else none

/-- Apply one operation, leaving the scheduler unchanged when it is rejected. -/
def applyOp (s : Queue) (op : Op) : Queue :=
  (step s op).getD s

/-- The scheduler reached from the empty one by applying the operations in order. -/
def runOps (ops : List Op) : Queue :=
  ops.foldl applyOp emptyQueue

/-- Invariant: at most `workerCount` jobs run at once, every job handed out is in exactly
one state list, and no retry count exceeds `maxRetries`. -/
def QInv (s : Queue) : Prop :=
  s.running.length ≤ workerCount ∧
  (∀ id, s.pending.count id + s.running.count id + s.done.count id + s.failed.count id =
    if id < s.nextId then 1 else 0) ∧
  (∀ id, s.retries id ≤ maxRetries)

/-- The empty scheduler satisfies the invariant. -/
theorem qInv_empty : QInv emptyQueue := by
  refine ⟨?_, ?_, ?_⟩
  · simp [emptyQueue, workerCount]
  · intro id
    simp [emptyQueue]
  · intro id
    simp [emptyQueue, maxRetries]

/-- Adding one element at the end of a list changes the count of `x` by one exactly when
the element is `x`. -/
theorem count_snoc (l : List Nat) (a x : Nat) :
    (l ++ [a]).count x = l.count x + (if x = a then 1 else 0) := by
  by_cases h : x = a
  · subst h
    simp [List.count_append]
  · simp [List.count_append, h, Ne.symm h]

/-- Moving an element from one list to the end of another keeps the total count of each value. -/
theorem count_erase_move (a b : List Nat) (id x : Nat) (h : id ∈ a) :
    (a.erase id).count x + (b ++ [id]).count x = a.count x + b.count x := by
  have hp : 0 < a.count id := List.count_pos_iff.2 h
  by_cases hx : x = id
  · subst hx
    simp [List.count_append]
    omega
  · simp [List.count_append, hx, Ne.symm hx]

/-- Moving an element from one list to the front of another keeps the total count of each value. -/
theorem count_erase_cons (a b : List Nat) (id x : Nat) (h : id ∈ a) :
    (a.erase id).count x + (id :: b).count x = a.count x + b.count x := by
  have hp : 0 < a.count id := List.count_pos_iff.2 h
  by_cases hx : x = id
  · subst hx
    simp
    omega
  · simp [hx, Ne.symm hx]

/-- An accepted operation preserves the invariant. -/
theorem qInv_step (s s' : Queue) (op : Op) (hI : QInv s) (hs : step s op = some s') :
    QInv s' := by
  obtain ⟨hw, hc, hr⟩ := hI
  cases op with
  | submit =>
    simp only [step] at hs
    cases hs
    refine ⟨hw, ?_, hr⟩
    intro x
    dsimp only
    rw [count_snoc]
    have hx := hc x
    by_cases hxn : x = s.nextId
    · subst hxn
      have h1 : ¬ s.nextId < s.nextId := Nat.lt_irrefl _
      have h2 : s.nextId < s.nextId + 1 := Nat.lt_succ_self _
      simp only [h1, h2, ↓reduceIte] at hx ⊢
      omega
    · have h3 : (x < s.nextId + 1) ↔ (x < s.nextId) := by omega
      simp only [hxn, h3, ↓reduceIte, Nat.add_zero]
      omega
  | start id =>
    simp only [step] at hs
    split at hs
    · rename_i hcond
      cases hs
      obtain ⟨hmem, hlen⟩ := hcond
      refine ⟨?_, ?_, hr⟩
      · dsimp only
        simp only [List.length_append, List.length_singleton]
        omega
      · intro x
        dsimp only
        have e := count_erase_move s.pending s.running id x hmem
        have hx := hc x
        omega
    · cases hs
  | finish id =>
    simp only [step] at hs
    split at hs
    · rename_i hmem
      cases hs
      refine ⟨?_, ?_, hr⟩
      · dsimp only
        have := (List.length_erase_le : (s.running.erase id).length ≤ s.running.length)
        omega
      · intro x
        dsimp only
        have e := count_erase_cons s.running s.done id x hmem
        have hx := hc x
        omega
    · cases hs
  | fail id =>
    simp only [step] at hs
    split at hs
    · rename_i hmem
      cases hs
      refine ⟨?_, ?_, hr⟩
      · dsimp only
        have := (List.length_erase_le : (s.running.erase id).length ≤ s.running.length)
        omega
      · intro x
        dsimp only
        have e := count_erase_cons s.running s.failed id x hmem
        have hx := hc x
        omega
    · cases hs
  | retry id =>
    simp only [step] at hs
    split at hs
    · rename_i hcond
      cases hs
      obtain ⟨hmem, hlim⟩ := hcond
      refine ⟨hw, ?_, ?_⟩
      · intro x
        dsimp only
        have e := count_erase_move s.failed s.pending id x hmem
        have hx := hc x
        omega
      · intro x
        dsimp only
        split
        · omega
        · exact hr x
    · cases hs

/-- Applying one operation preserves the invariant, whether or not it is accepted. -/
theorem qInv_applyOp (s : Queue) (op : Op) (hI : QInv s) : QInv (applyOp s op) := by
  unfold applyOp
  cases hs : step s op with
  | none => simpa using hI
  | some s' =>
    simp only [Option.getD_some]
    exact qInv_step s s' op hI hs

/-- Any sequence of operations, started from a state satisfying the invariant, ends in a
state satisfying the invariant. -/
theorem qInv_foldl (ops : List Op) (s : Queue) (hI : QInv s) :
    QInv (ops.foldl applyOp s) := by
  induction ops generalizing s with
  | nil => exact hI
  | cons op ops ih => exact ih _ (qInv_applyOp s op hI)

/-- At no time are more jobs running than there are workers. -/
theorem running_within_workers (ops : List Op) :
    (runOps ops).running.length ≤ workerCount :=
  (qInv_foldl ops emptyQueue qInv_empty).1

/-- Every job handed out is in exactly one state: it appears exactly once across the
waiting, running, finished and failed lists. -/
theorem each_job_in_one_state (ops : List Op) (id : Nat) (h : id < (runOps ops).nextId) :
    (runOps ops).pending.count id + (runOps ops).running.count id +
      (runOps ops).done.count id + (runOps ops).failed.count id = 1 := by
  have hI : QInv (runOps ops) := qInv_foldl ops emptyQueue qInv_empty
  have hc := hI.2.1 id
  simp only [h, ↓reduceIte] at hc
  exact hc

/-- Finished jobs stay finished: an accepted operation never removes a job from the
finished list. -/
theorem done_jobs_stay_done (s s' : Queue) (op : Op) (id : Nat)
    (hs : step s op = some s') (hd : id ∈ s.done) : id ∈ s'.done := by
  cases op with
  | submit =>
    simp only [step] at hs
    cases hs
    exact hd
  | start j =>
    simp only [step] at hs
    split at hs
    · cases hs
      exact hd
    · cases hs
  | finish j =>
    simp only [step] at hs
    split at hs
    · cases hs
      exact List.mem_cons_of_mem _ hd
    · cases hs
  | fail j =>
    simp only [step] at hs
    split at hs
    · cases hs
      exact hd
    · cases hs
  | retry j =>
    simp only [step] at hs
    split at hs
    · cases hs
      exact hd
    · cases hs

/-- No job is ever retried more often than `maxRetries`, in any reachable scheduler. -/
theorem retries_bounded (ops : List Op) (id : Nat) :
    (runOps ops).retries id ≤ maxRetries :=
  (qInv_foldl ops emptyQueue qInv_empty).2.2 id

/-- A retry of a job that has used up its retries is rejected. -/
theorem retry_rejected_at_limit (s : Queue) (id : Nat) (h : maxRetries ≤ s.retries id) :
    step s (.retry id) = none := by
  simp only [step]
  split
  · rename_i hc
    exact absurd hc.2 (Nat.not_lt.2 h)
  · rfl
