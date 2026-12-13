/-!
# Example 112: Job Queue Scheduler

Jobs are identified by natural numbers and sit in one of four state lists:
`pending` (waiting), `running` (on a worker), `done` or `failed`. The number of
workers (`workerCount`) and the number of retries allowed (`maxRetries`) are
fixed constants. Operations: `submit` (a new job gets the next id and waits),
`start id` (a waiting job goes to a free worker), `finish id` and `fail id`
(a running job ends, successfully or not), and `retry id` (a failed job goes
back to the waiting list, counting one more retry). A rejected operation returns
`none`, and `runOps` keeps the scheduler unchanged when an operation is rejected.

To be proven: at no time are more jobs running than there are workers; every
job handed out is in exactly one state; a finished job never leaves the finished
list; no job is retried more often than `maxRetries`; and a retry of a job that
has used up its retries is rejected.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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

/-- At no time are more jobs running than there are workers. -/
theorem running_within_workers (ops : List Op) :
    (runOps ops).running.length ≤ workerCount := by
  sorry

/-- Every job handed out is in exactly one state: it appears exactly once across the
waiting, running, finished and failed lists. -/
theorem each_job_in_one_state (ops : List Op) (id : Nat) (h : id < (runOps ops).nextId) :
    (runOps ops).pending.count id + (runOps ops).running.count id +
      (runOps ops).done.count id + (runOps ops).failed.count id = 1 := by
  sorry

/-- Finished jobs stay finished: an accepted operation never removes a job from the
finished list. -/
theorem done_jobs_stay_done (s s' : Queue) (op : Op) (id : Nat)
    (hs : step s op = some s') (hd : id ∈ s.done) : id ∈ s'.done := by
  sorry

/-- No job is ever retried more often than `maxRetries`, in any reachable scheduler. -/
theorem retries_bounded (ops : List Op) (id : Nat) :
    (runOps ops).retries id ≤ maxRetries := by
  sorry

/-- A retry of a job that has used up its retries is rejected. -/
theorem retry_rejected_at_limit (s : Queue) (id : Nat) (h : maxRetries ≤ s.retries id) :
    step s (.retry id) = none := by
  sorry
