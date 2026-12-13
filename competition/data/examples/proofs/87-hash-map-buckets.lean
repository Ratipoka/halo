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

This file contains the same definitions and theorem statements as the statements
file, now fully proved.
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

/-- Last-match lookup after appending one pair at the end of an association list. -/
theorem bucketFind_append_single (l : List (Nat × Nat)) (k' v k : Nat) :
    bucketFind (l ++ [(k', v)]) k = if k' = k then some v else bucketFind l k := by
  induction l with
  | nil =>
    by_cases h : k' = k
    · simp [bucketFind, h]
    · simp [bucketFind, h]
  | cons p rest ih =>
    obtain ⟨a, w⟩ := p
    simp only [List.cons_append, bucketFind, ih]
    by_cases h : k' = k
    · simp [h]
    · simp [h]

/-- Removing the pairs with a key `k` does not change the lookup of another key. -/
theorem bucketFind_filter (b : List (Nat × Nat)) (k j : Nat) (h : j ≠ k) :
    bucketFind (b.filter (fun p => p.1 != k)) j = bucketFind b j := by
  induction b with
  | nil => simp [bucketFind]
  | cons p rest ih =>
    obtain ⟨a, w⟩ := p
    by_cases ha : a = k
    · have hf : ((a, w) :: rest).filter (fun p => p.1 != k) = rest.filter (fun p => p.1 != k) := by
        simp [ha]
      rw [hf, ih]
      simp only [bucketFind]
      cases hb : bucketFind rest j with
      | some u => simp
      | none => simp [ha, Ne.symm h]
    · have hf : ((a, w) :: rest).filter (fun p => p.1 != k) =
          (a, w) :: rest.filter (fun p => p.1 != k) := by
        simp [ha]
      rw [hf]
      simp only [bucketFind]
      rw [ih]

/-- Looking up the key that was just inserted gives the new value. -/
theorem bucketFind_insert_self (b : List (Nat × Nat)) (k v : Nat) :
    bucketFind (bucketInsert b k v) k = some v := by
  unfold bucketInsert
  rw [bucketFind_append_single]
  simp

/-- Inserting a key does not change the lookup of any other key. -/
theorem bucketFind_insert_ne (b : List (Nat × Nat)) (k v j : Nat) (h : j ≠ k) :
    bucketFind (bucketInsert b k v) j = bucketFind b j := by
  unfold bucketInsert
  rw [bucketFind_append_single]
  simp [Ne.symm h, bucketFind_filter b k j h]

/-- Every pair of an insertion is an old pair or the new pair. -/
theorem mem_bucketInsert (b : List (Nat × Nat)) (k v : Nat) (p : Nat × Nat)
    (hp : p ∈ bucketInsert b k v) : p ∈ b ∨ p = (k, v) := by
  unfold bucketInsert at hp
  rw [List.mem_append] at hp
  rcases hp with hp | hp
  · left
    exact (List.mem_filter.mp hp).1
  · right
    simpa using hp

/-- Reading a position of an array after a write. -/
theorem getD_set_gen (a : Array (List (Nat × Nat))) (i : Nat) (x : List (Nat × Nat)) (j : Nat) :
    (a.set! i x).getD j [] = if i = j ∧ j < a.size then x else a.getD j [] := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds]
  by_cases h1 : i = j <;> by_cases h2 : j < a.size <;> simp [h1, h2]

/-- Reading a position of an array of empty buckets gives an empty bucket. -/
theorem getD_replicate_nil (N i : Nat) :
    (Array.replicate N ([] : List (Nat × Nat))).getD i [] = [] := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp

/-- Reading a position of the list of buckets. -/
theorem getD_toList (a : Array (List (Nat × Nat))) (i : Nat) :
    a.toList.getD i [] = a.getD i [] := by
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

/-- The placement invariant: the array has at least one bucket, and every entry is
stored in the bucket given by its hash. -/
def WF (m : HMap) : Prop :=
  0 < m.buckets.size ∧ ∀ i p, p ∈ m.buckets.getD i [] → hashKey p.1 % m.buckets.size = i

/-- Equation of the bucket array of an insertion. -/
theorem insert_buckets (m : HMap) (k v : Nat) : (m.insert k v).buckets =
    m.buckets.set! (m.index k) (bucketInsert (m.buckets.getD (m.index k) []) k v) := rfl

/-- The size of the bucket array does not change under insertion. -/
theorem size_insert (m : HMap) (k v : Nat) : (m.insert k v).buckets.size = m.buckets.size := by
  rw [insert_buckets, Array.size_set!]

/-- The index of a key does not change under insertion. -/
theorem index_insert (m : HMap) (k v j : Nat) : (m.insert k v).index j = m.index j := by
  unfold HMap.index
  rw [size_insert]

/-- Empty maps are well-formed when they have at least one bucket. -/
theorem wf_empty (N : Nat) (hN : 0 < N) : WF (HMap.empty N) := by
  refine ⟨by simpa [HMap.empty] using hN, fun i p hp => ?_⟩
  simp only [HMap.empty] at hp
  rw [getD_replicate_nil] at hp
  simp at hp

/-- Insertion keeps the placement invariant. -/
theorem wf_insert (m : HMap) (k v : Nat) (hm : WF m) : WF (m.insert k v) := by
  obtain ⟨hpos, hinv⟩ := hm
  refine ⟨by rw [size_insert]; exact hpos, fun i p hp => ?_⟩
  rw [size_insert]
  rw [insert_buckets, getD_set_gen] at hp
  by_cases hc : m.index k = i ∧ i < m.buckets.size
  · rw [ite_eq_left hc] at hp
    rcases mem_bucketInsert _ k v p hp with h | h
    · rw [hc.1] at h
      exact hinv i p h
    · subst h
      show hashKey k % m.buckets.size = i
      rw [← hc.1]
      rfl
  · rw [ite_eq_right hc] at hp
    exact hinv i p hp

/-- Looking up a key after an insertion: the new value for that key, otherwise the old
answer. -/
theorem find_insert (m : HMap) (hm : WF m) (k v j : Nat) :
    (m.insert k v).find j = if j = k then some v else m.find j := by
  obtain ⟨hpos, _⟩ := hm
  have hj : m.index j < m.buckets.size := Nat.mod_lt _ hpos
  unfold HMap.find
  rw [index_insert, insert_buckets, getD_set_gen]
  by_cases hjk : j = k
  · have hc : m.index k = m.index j := by rw [hjk]
    rw [ite_eq_left ⟨hc, hj⟩, ite_eq_left hjk, hjk, bucketFind_insert_self]
  · rw [ite_eq_right hjk]
    by_cases hc : m.index k = m.index j
    · rw [ite_eq_left ⟨hc, hj⟩, hc, bucketFind_insert_ne _ k v j hjk]
    · rw [ite_eq_right (fun h => hc h.1)]

/-- The empty map answers every lookup with `none`. -/
theorem find_empty (N j : Nat) : (HMap.empty N).find j = none := by
  unfold HMap.find
  rw [show (HMap.empty N).buckets = Array.replicate N [] from rfl, getD_replicate_nil]
  rfl

/-- Inserting a list of pairs into a well-formed map: the result is well-formed and
answers like the abstract map. -/
theorem foldl_insert_spec (ops : List (Nat × Nat)) : ∀ (m : HMap) (f : Nat → Option Nat),
    WF m → (∀ j, m.find j = f j) →
    WF (ops.foldl (fun m p => m.insert p.1 p.2) m) ∧
      ∀ j, (ops.foldl (fun m p => m.insert p.1 p.2) m).find j = (ops.foldl (fun f p => fun x => if x = p.1 then some p.2 else f x) f) j := by
  induction ops with
  | nil =>
    intro m f hw hf
    exact ⟨hw, hf⟩
  | cons p ops ih =>
    intro m f hw hf
    simp only [List.foldl_cons]
    refine ih (m.insert p.1 p.2) (((fun f p => fun x => if x = p.1 then some p.2 else f x) f p)) (wf_insert m p.1 p.2 hw) ?_
    intro j
    rw [find_insert m hw p.1 p.2 j, hf j]

/-- After any sequence of insertions, every lookup gives the same answer as the
abstract map of the same writes. -/
theorem find_matches_abstract (n : Nat) (ops : List (Nat × Nat)) (j : Nat) :
    (buildMap n ops).find j = abstractMap ops j :=
  (foldl_insert_spec ops (HMap.new n) (fun _ => none) (wf_empty (n + 1) (by omega))
    (fun j => find_empty (n + 1) j)).2 j

/-- The map built by insertions has its entries in the buckets given by their hashes. -/
theorem wf_build (n : Nat) (ops : List (Nat × Nat)) : WF (buildMap n ops) :=
  (foldl_insert_spec ops (HMap.new n) (fun _ => none) (wf_empty (n + 1) (by omega))
    (fun j => find_empty (n + 1) j)).1

/-- Every key is stored in the bucket whose index is its hash modulo the number of
buckets. -/
theorem keys_in_hash_bucket (n : Nat) (ops : List (Nat × Nat)) (i : Nat) (p : Nat × Nat)
    (hp : p ∈ (buildMap n ops).buckets.getD i []) :
    hashKey p.1 % (buildMap n ops).buckets.size = i :=
  (wf_build n ops).2 i p hp

/-- Membership in the list of all entries of a list of buckets. -/
theorem mem_allEntries (L : List (List (Nat × Nat))) (p : Nat × Nat) (h : p ∈ allEntries L) :
    ∃ B ∈ L, p ∈ B := by
  induction L with
  | nil => simp [allEntries] at h
  | cons b bs ih =>
    simp only [allEntries, List.mem_append] at h
    rcases h with h | h
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨B, hB, hpB⟩ := ih h
      exact ⟨B, List.mem_cons_of_mem _ hB, hpB⟩

/-- A list element is found at some position of `getD`. -/
theorem mem_getD (L : List (List (Nat × Nat))) (B : List (Nat × Nat)) (h : B ∈ L) :
    ∃ i, L.getD i [] = B := by
  induction L with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨0, by simp⟩
    · obtain ⟨i, hi⟩ := ih h'
      exact ⟨i + 1, by simpa using hi⟩

/-- Buckets in front of position `t`. -/
theorem mem_take_getD (L : List (List (Nat × Nat))) (t : Nat) (B : List (Nat × Nat))
    (h : B ∈ L.take t) : ∃ i, i < t ∧ L.getD i [] = B := by
  induction L generalizing t with
  | nil => simp at h
  | cons b bs ih =>
    cases t with
    | zero => simp at h
    | succ t =>
      rw [List.take_succ_cons] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨0, by omega, by simp⟩
      · obtain ⟨i, hi, hB⟩ := ih t h'
        exact ⟨i + 1, by omega, by simpa using hB⟩

/-- Buckets after position `t`. -/
theorem mem_drop_getD (L : List (List (Nat × Nat))) (t : Nat) (B : List (Nat × Nat))
    (h : B ∈ L.drop (t + 1)) : ∃ i, t < i ∧ L.getD i [] = B := by
  induction L generalizing t with
  | nil => simp at h
  | cons b bs ih =>
    cases t with
    | zero =>
      rw [List.drop_succ_cons, List.drop_zero] at h
      obtain ⟨i, hi⟩ := mem_getD bs B h
      exact ⟨i + 1, by omega, by simpa using hi⟩
    | succ t =>
      rw [List.drop_succ_cons] at h
      obtain ⟨i, hi, hB⟩ := ih t h
      exact ⟨i + 1, by omega, by simpa using hB⟩

/-- Splitting the list of entries at a bucket. -/
theorem allEntries_split (L : List (List (Nat × Nat))) (t : Nat) (ht : t < L.length) :
    allEntries L = allEntries (L.take t) ++ L.getD t [] ++ allEntries (L.drop (t + 1)) := by
  induction L generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    cases t with
    | zero => simp [allEntries]
    | succ t =>
      have ht' : t < bs.length := by simp at ht; omega
      rw [List.take_succ_cons, List.getD_cons_succ, List.drop_succ_cons]
      simp only [allEntries]
      rw [ih t ht']
      simp [List.append_assoc]

/-- A bucket folded into the abstract map answers lookups as the bucket does, with the
previous answer as fallback. -/
theorem fold_bucket (B : List (Nat × Nat)) (g : Nat → Option Nat) (j : Nat) :
    (B.foldl (fun f p => fun x => if x = p.1 then some p.2 else f x) g) j = match bucketFind B j with
      | some v => some v
      | none => g j := by
  induction B generalizing g with
  | nil => simp [bucketFind]
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    simp only [List.foldl_cons]
    rw [ih]
    simp only [bucketFind]
    cases hb : bucketFind rest j with
    | some w => simp
    | none =>
      by_cases hk : j = k'
      · simp [hk]
      · simp [hk, Ne.symm hk]

/-- Folding pairs with keys different from `j` does not change the answer at `j`. -/
theorem fold_nokey (K : List (Nat × Nat)) (g : Nat → Option Nat) (j : Nat)
    (hK : ∀ p ∈ K, p.1 ≠ j) : (K.foldl (fun f p => fun x => if x = p.1 then some p.2 else f x) g) j = g j := by
  induction K generalizing g with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rw [ih (((fun f p => fun x => if x = p.1 then some p.2 else f x) g p)) (fun q hq => hK q (List.mem_cons_of_mem _ hq))]
    have hne : p.1 ≠ j := hK p List.mem_cons_self
    simp [Ne.symm hne]

/-- The abstract map of all entries of a well-formed map answers like the map. -/
theorem abstract_allEntries (m : HMap) (hm : WF m) (j : Nat) :
    abstractMap (allEntries m.buckets.toList) j = m.find j := by
  obtain ⟨hpos, hinv⟩ := hm
  have hlen : m.buckets.toList.length = m.buckets.size := by simp
  have hidx : m.index j = hashKey j % m.buckets.size := rfl
  have ht : m.index j < m.buckets.toList.length := by
    rw [hlen, hidx]
    exact Nat.mod_lt _ hpos
  have hfind : m.find j = bucketFind (m.buckets.toList.getD (m.index j) []) j := by
    unfold HMap.find
    rw [getD_toList]
  -- entries of the buckets other than the one of `j` never mention the key `j`
  have hpre : ∀ p ∈ allEntries (m.buckets.toList.take (m.index j)), p.1 ≠ j := by
    intro p hp hpj
    obtain ⟨B, hB, hpB⟩ := mem_allEntries _ p hp
    obtain ⟨i, hi, hBi⟩ := mem_take_getD _ _ B hB
    subst hBi
    rw [getD_toList] at hpB
    have h1 := hinv i p hpB
    rw [hpj, ← hidx] at h1
    omega
  have hpost : ∀ p ∈ allEntries (m.buckets.toList.drop (m.index j + 1)), p.1 ≠ j := by
    intro p hp hpj
    obtain ⟨B, hB, hpB⟩ := mem_allEntries _ p hp
    obtain ⟨i, hi, hBi⟩ := mem_drop_getD _ _ B hB
    subst hBi
    rw [getD_toList] at hpB
    have h1 := hinv i p hpB
    rw [hpj, ← hidx] at h1
    omega
  unfold abstractMap
  rw [allEntries_split _ (m.index j) ht, List.foldl_append, List.foldl_append,
    fold_nokey _ _ j hpost, fold_bucket, fold_nokey _ _ j hpre, hfind]
  cases bucketFind (m.buckets.toList.getD (m.index j) []) j <;> rfl

/-- Resizing keeps the placement invariant: the new buckets are well-formed. -/
theorem wf_resize (m : HMap) (hm : WF m) : WF m.resize := by
  have hpos := hm.1
  unfold HMap.resize
  exact (foldl_insert_spec (allEntries m.buckets.toList) (HMap.empty (2 * m.buckets.size))
    (fun _ => none) (wf_empty _ (by omega)) (fun j => find_empty _ j)).1

/-- Resizing does not change the answer to any lookup. -/
theorem resize_find (m : HMap) (hm : WF m) (j : Nat) : m.resize.find j = m.find j := by
  have hpos := hm.1
  unfold HMap.resize
  rw [(foldl_insert_spec (allEntries m.buckets.toList) (HMap.empty (2 * m.buckets.size))
    (fun _ => none) (wf_empty _ (by omega)) (fun j => find_empty _ j)).2 j]
  exact abstract_allEntries m hm j

/-- Resizing does not change the answer to any lookup. -/
theorem resize_preserves_find (n : Nat) (ops : List (Nat × Nat)) (j : Nat) :
    ((buildMap n ops).resize).find j = (buildMap n ops).find j :=
  resize_find _ (wf_build n ops) j

/-- After resizing, every entry is stored in the bucket given by its hash. -/
theorem resize_keys_in_hash_bucket (n : Nat) (ops : List (Nat × Nat)) (i : Nat)
    (p : Nat × Nat) (hp : p ∈ ((buildMap n ops).resize).buckets.getD i []) :
    hashKey p.1 % ((buildMap n ops).resize).buckets.size = i :=
  (wf_resize _ (wf_build n ops)).2 i p hp
