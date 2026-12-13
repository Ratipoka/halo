/-!
# Example 115: LRU Cache

A cache of fixed capacity (`cacheCapacity` keys) mapping keys to values, kept as
a list of (key, value) pairs ordered by recency, most recently used first.
Operations: `put key value` stores a value and makes the key the most recently
used one, evicting the least recently used key (the last pair) when the cache is
full; `get key` returns the value and makes the key the most recently used one,
and is rejected when the key is not in the cache. A rejected operation returns
`none`, and `runOps` keeps the cache unchanged in that case.

The abstract model `modelRun` is the same list of pairs ordered by recency but
without any capacity limit (a `get` only counts when the key is among the first
`cacheCapacity` pairs, i.e. when the real cache holds it).

To be proven: the cache never holds more than `cacheCapacity` keys; a `get` after a
`put` of the same key returns the value that was put; when the cache is full and
a new key is put, the evicted pair is the least recently used one; and the cache
agrees with the abstract model: it holds exactly the first `cacheCapacity` pairs
of the model.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- The number of keys the cache can hold. -/
def cacheCapacity : Nat := 3

/-- The cache: its (key, value) pairs, most recently used first. -/
structure Cache where
  entries : List (Nat × Nat)

/-- Operations: store a value under a key, or look a key up (which makes it the most
recently used one). -/
inductive Op where
  | put (key value : Nat)
  | get (key : Nat)

/-- Move the pair for key `k` to the front with value `v`, removing any older pair for `k`. -/
def touch (E : List (Nat × Nat)) (k v : Nat) : List (Nat × Nat) :=
  (k, v) :: E.filter (fun p => p.1 != k)

/-- The empty cache. -/
def emptyCache : Cache :=
  { entries := [] }

/-- Apply one operation. A `put` always succeeds, evicting the least recently used key when
the cache is full. A `get` of a key that is not in the cache is rejected. -/
def step (c : Cache) : Op → Option Cache
  | .put k v => some { entries := (touch c.entries k v).take cacheCapacity }
  | .get k =>
    match c.entries.find? (fun p => p.1 == k) with
    | none => none
    | some p => some { entries := (touch c.entries k p.2).take cacheCapacity }

/-- Apply one operation, leaving the cache unchanged when it is rejected. -/
def applyOp (c : Cache) (op : Op) : Cache :=
  (step c op).getD c

/-- The cache reached from the empty one by applying the operations in order. -/
def runOps (ops : List Op) : Cache :=
  ops.foldl applyOp emptyCache

/-- The value stored for a key, if any. -/
def lookup (c : Cache) (k : Nat) : Option Nat :=
  (c.entries.find? (fun p => p.1 == k)).map (fun p => p.2)

/-- One step of the abstract model: an unbounded list of pairs ordered by recency. A `get`
of a key that the cache would hold (one of its first `cacheCapacity` pairs) makes it the most
recently used; any other `get` leaves the model unchanged. -/
def modelStep (E : List (Nat × Nat)) : Op → List (Nat × Nat)
  | .put k v => touch E k v
  | .get k =>
    match (E.take cacheCapacity).find? (fun p => p.1 == k) with
    | none => E
    | some p => touch E k p.2

/-- The abstract model reached from the empty list by applying the operations in order. -/
def modelRun (ops : List Op) : List (Nat × Nat) :=
  ops.foldl modelStep []

/-- The cache never holds more than `cacheCapacity` keys. -/
theorem size_within_capacity (ops : List Op) :
    (runOps ops).entries.length ≤ cacheCapacity := by
  sorry

/-- After a put, the key is found with the value that was put. -/
theorem put_then_get (c c' : Cache) (k v : Nat) (hs : step c (.put k v) = some c') :
    lookup c' k = some v := by
  sorry

/-- When the cache is full and the key is new, the new pair goes to the front and the least
recently used pair, the last one, is the one evicted. -/
theorem eviction_drops_least_recent (c c' : Cache) (k v : Nat)
    (hfull : c.entries.length = cacheCapacity)
    (hnew : ∀ p ∈ c.entries, p.1 ≠ k)
    (hs : step c (.put k v) = some c') :
    c'.entries = (k, v) :: c.entries.dropLast := by
  sorry

/-- The cache agrees with the abstract model: it holds exactly the first `cacheCapacity`
pairs of the list of pairs ordered by recency. -/
theorem runOps_matches_model (ops : List Op) :
    (runOps ops).entries = (modelRun ops).take cacheCapacity := by
  sorry
