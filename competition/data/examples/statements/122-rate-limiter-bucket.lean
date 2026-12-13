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

/-- Starting from the initial bucket, after any sequence of requests and ticks the number of available tokens does not exceed the capacity. -/
theorem tokens_le_capacity (ops : List BucketOp) :
    (runBucket ops).tokens ≤ (runBucket ops).capacity := by
  sorry

/-- For any run `pre` followed by a window `win` of operations, the number of requests accepted inside the window is at most the capacity plus the refill obtained from the ticks of the window. -/
theorem window_accepted_bound (pre win : List BucketOp) :
    (runBucket (pre ++ win)).accepted - (runBucket pre).accepted
      ≤ initBucket.capacity + ticksIn win * initBucket.rate := by
  sorry
