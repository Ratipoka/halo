/-!
# Hash map with buckets and resizing

A hash map from natural numbers to natural numbers, stored as an array of buckets.
Each bucket is an association list of (key, value) pairs. A key is placed in the
bucket whose index is its hash modulo the number of buckets. The map supports
lookup (`find`), insertion (`insert`) and resizing (`resize`), which doubles the
number of buckets and moves every entry to the bucket given by its new hash.

Inserting a key that is already present replaces its value. The association list
behaviour is the reference: the map should answer lookups exactly like an abstract
function that remembers the last value written for each key.

The theorems state:

* the map built by a sequence of insertions answers every lookup like the
  abstract function obtained from the same sequence of writes,
* every key is stored in the bucket given by its hash,
* resizing does not change the answer to any lookup, and the entries that it
  moves are again stored in the bucket given by their hash.

Every theorem is left as `sorry`; the complete development is in the matching
proofs file.
-/

/-- The hash of a key: a simple arithmetic mixing of its value. -/
def hashKey (k : Nat) : Nat := 31 * k + 7

/-- Look up a key in an association list. When a key occurs several times, the last
pair with that key gives the value. -/
def bucketFind : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k', v) :: rest, k =>
    match bucketFind rest k with
    | some w => some w
    | none => if k' = k then some v else none

/-- Insert a key into an association list: the old pairs with that key are removed and
the new pair is added at the end. -/
def bucketInsert (b : List (Nat × Nat)) (k v : Nat) : List (Nat × Nat) :=
  b.filter (fun p => p.1 != k) ++ [(k, v)]

/-- A hash map with a fixed array of buckets. -/
structure HMap where
  /-- The buckets: element `i` is the association list of the keys in bucket `i`. -/
  buckets : Array (List (Nat × Nat))

/-- An empty map with `n` buckets. -/
def HMap.empty (n : Nat) : HMap := ⟨Array.replicate n []⟩

/-- An empty map with `n + 1` buckets: the number of buckets is never zero. -/
def HMap.new (n : Nat) : HMap := HMap.empty (n + 1)

/-- The index of the bucket that stores the key `k`. -/
def HMap.index (m : HMap) (k : Nat) : Nat := hashKey k % m.buckets.size

/-- The value stored for the key `k`, if any. -/
def HMap.find (m : HMap) (k : Nat) : Option Nat :=
  bucketFind (m.buckets.getD (m.index k) []) k

/-- Insert the pair `k ↦ v`, replacing the previous value of `k` if there was one. -/
def HMap.insert (m : HMap) (k v : Nat) : HMap :=
  ⟨m.buckets.set! (m.index k) (bucketInsert (m.buckets.getD (m.index k) []) k v)⟩

/-- All the pairs stored in a list of buckets, bucket after bucket. -/
def allEntries : List (List (Nat × Nat)) → List (Nat × Nat)
  | [] => []
  | b :: bs => b ++ allEntries bs

/-- Double the number of buckets and reinsert every entry of the map. -/
def HMap.resize (m : HMap) : HMap :=
  (allEntries m.buckets.toList).foldl (fun acc p => acc.insert p.1 p.2)
    (HMap.empty (2 * m.buckets.size))

/-- The map obtained from an empty map with `n + 1` buckets by a sequence of
insertions of the pairs `(key, value)`. -/
def buildMap (n : Nat) (ops : List (Nat × Nat)) : HMap :=
  ops.foldl (fun m p => m.insert p.1 p.2) (HMap.new n)

/-- The abstract reference: the function that answers lookups after a sequence of
writes of the pairs `(key, value)`, where the last write of a key wins. -/
def abstractMap (ops : List (Nat × Nat)) : Nat → Option Nat :=
  ops.foldl (fun f p => fun x => if x = p.1 then some p.2 else f x) (fun _ => none)

/-- After any sequence of insertions, every lookup gives the same answer as the
abstract map of the same writes. -/
theorem find_matches_abstract (n : Nat) (ops : List (Nat × Nat)) (j : Nat) :
    (buildMap n ops).find j = abstractMap ops j :=
  by sorry

/-- Every key is stored in the bucket whose index is its hash modulo the number of
buckets. -/
theorem keys_in_hash_bucket (n : Nat) (ops : List (Nat × Nat)) (i : Nat) (p : Nat × Nat)
    (hp : p ∈ (buildMap n ops).buckets.getD i []) :
    hashKey p.1 % (buildMap n ops).buckets.size = i :=
  by sorry

/-- Resizing does not change the answer to any lookup. -/
theorem resize_preserves_find (n : Nat) (ops : List (Nat × Nat)) (j : Nat) :
    ((buildMap n ops).resize).find j = (buildMap n ops).find j :=
  by sorry

/-- After resizing, every entry is stored in the bucket given by its hash. -/
theorem resize_keys_in_hash_bucket (n : Nat) (ops : List (Nat × Nat)) (i : Nat)
    (p : Nat × Nat) (hp : p ∈ ((buildMap n ops).resize).buckets.getD i []) :
    hashKey p.1 % ((buildMap n ops).resize).buckets.size = i :=
  by sorry
