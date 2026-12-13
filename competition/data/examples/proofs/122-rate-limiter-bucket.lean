/-!
  Example 122: Rate Limiter Bucket

  A token bucket rate limiter. The bucket holds at most `capacity` tokens.
  A `tick` refills it by `rate` tokens, never beyond the capacity. A `request`
  is accepted only when at least one token is available, and then consumes one
  token. The bucket also counts the requests it has accepted.

  To be proven:
  * for every sequence of operations starting from the initial bucket, the
    number of available tokens never exceeds the capacity;
  * for every window of operations that follows any run, the number of requests
    accepted inside the window is at most the capacity plus the refill
    produced by the ticks of that window.
-/

/-- The operations that can be applied to the bucket: a client request or a clock tick. -/
inductive BucketOp where
  /-- A client asks to make one request. -/
  | request
  /-- The clock advances one time unit and the bucket is refilled. -/
  | tick
  deriving Repr, DecidableEq

/-- The state of a token bucket rate limiter. -/
structure Bucket where
  /-- Maximum number of tokens the bucket can hold. -/
  capacity : Nat
  /-- Number of tokens added by each tick. -/
  rate : Nat
  /-- Number of tokens currently available. -/
  tokens : Nat
  /-- Number of requests accepted since the start. -/
  accepted : Nat
  deriving Repr

/-- The bucket at the start: capacity 5, rate 2, full, with no request accepted yet. -/
def initBucket : Bucket := { capacity := 5, rate := 2, tokens := 5, accepted := 0 }

/-- Apply one operation to the bucket. A request without any available token is rejected and leaves the bucket unchanged. A tick adds the rate, but the number of tokens never goes above the capacity. -/
def applyOp (b : Bucket) : BucketOp → Bucket
  | .request =>
    if 1 ≤ b.tokens then { b with tokens := b.tokens - 1, accepted := b.accepted + 1 }
    else b
  | .tick =>
    if b.tokens + b.rate ≤ b.capacity then { b with tokens := b.tokens + b.rate }
    else { b with tokens := b.capacity }

/-- Run a list of operations, in order, starting from the initial bucket. -/
def runBucket (ops : List BucketOp) : Bucket := ops.foldl applyOp initBucket

/-- The number of tick operations in a list of operations. -/
def ticksIn : List BucketOp → Nat
  | [] => 0
  | .tick :: ops => ticksIn ops + 1
  | .request :: ops => ticksIn ops

/-- Helper: applying one operation keeps the capacity. -/
theorem applyOp_capacity (b : Bucket) (op : BucketOp) :
    (applyOp b op).capacity = b.capacity := by
  cases op <;> simp only [applyOp] <;> split <;> rfl

/-- Helper: applying one operation keeps the refill rate. -/
theorem applyOp_rate (b : Bucket) (op : BucketOp) :
    (applyOp b op).rate = b.rate := by
  cases op <;> simp only [applyOp] <;> split <;> rfl

/-- Helper: a run keeps the capacity and the refill rate of its starting bucket. -/
theorem foldl_capacity_rate (ops : List BucketOp) (s : Bucket) :
    (ops.foldl applyOp s).capacity = s.capacity ∧ (ops.foldl applyOp s).rate = s.rate := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
    simp only [List.foldl]
    exact ⟨by rw [(ih _).1, applyOp_capacity], by rw [(ih _).2, applyOp_rate]⟩

/-- Helper invariant: the number of tokens does not exceed the capacity. -/
def BucketInv (b : Bucket) : Prop := b.tokens ≤ b.capacity

/-- Helper: one operation preserves the invariant. -/
theorem applyOp_inv (b : Bucket) (op : BucketOp) (h : BucketInv b) : BucketInv (applyOp b op) := by
  unfold BucketInv at *
  rw [applyOp_capacity]
  cases op
  · simp only [applyOp]
    split <;> (try simp) <;> omega
  · simp only [applyOp]
    split <;> (try simp) <;> omega

/-- Helper: a run preserves the invariant. -/
theorem foldl_inv (ops : List BucketOp) (s : Bucket) (h : BucketInv s) :
    BucketInv (ops.foldl applyOp s) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih => exact ih _ (applyOp_inv s op h)

/-- Helper potential: the accepted count plus the available tokens grows by at most the refill of one operation. -/
theorem applyOp_potential (b : Bucket) (op : BucketOp) :
    (applyOp b op).accepted + (applyOp b op).tokens
      ≤ b.accepted + b.tokens + (match op with | .tick => 1 | .request => 0) * b.rate := by
  cases op <;> simp only [applyOp] <;> split <;> (try simp) <;> omega

/-- Helper potential over a whole run: the accepted count plus the available tokens grows by at most the refill of the ticks. -/
theorem foldl_potential (ops : List BucketOp) (s : Bucket) :
    (ops.foldl applyOp s).accepted + (ops.foldl applyOp s).tokens
      ≤ s.accepted + s.tokens + ticksIn ops * s.rate := by
  induction ops generalizing s with
  | nil => simp [ticksIn]
  | cons op ops ih =>
    simp only [List.foldl]
    have h1 := ih (applyOp s op)
    rw [applyOp_rate] at h1
    have h2 := applyOp_potential s op
    cases op with
    | request => simp only [ticksIn, Nat.zero_mul, Nat.add_zero] at h2 ⊢; omega
    | tick =>
      simp only [ticksIn, Nat.one_mul] at h2 ⊢
      rw [Nat.add_mul]
      omega

/-- Starting from the initial bucket, after any sequence of requests and ticks the number of available tokens does not exceed the capacity. -/
theorem tokens_le_capacity (ops : List BucketOp) :
    (runBucket ops).tokens ≤ (runBucket ops).capacity := by
  exact foldl_inv ops initBucket (by simp [BucketInv, initBucket])

/-- For any run `pre` followed by a window `win` of operations, the number of requests accepted inside the window is at most the capacity plus the refill obtained from the ticks of the window. -/
theorem window_accepted_bound (pre win : List BucketOp) :
    (runBucket (pre ++ win)).accepted - (runBucket pre).accepted
      ≤ initBucket.capacity + ticksIn win * initBucket.rate := by
  have hpre : BucketInv (runBucket pre) := foldl_inv pre initBucket (by simp [BucketInv, initBucket])
  have hcr := foldl_capacity_rate pre initBucket
  have hrate : (runBucket pre).rate = initBucket.rate := hcr.2
  have hcap : (runBucket pre).capacity = initBucket.capacity := hcr.1
  have hpot := foldl_potential win (runBucket pre)
  unfold runBucket at *
  rw [List.foldl_append]
  unfold BucketInv at hpre
  rw [hcap] at hpre
  rw [hrate] at hpot
  omega
