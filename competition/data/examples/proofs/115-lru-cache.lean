/-
  Example 115: LRU Cache (proofs)

  Same definitions and theorem statements as the statements file, now with
  complete proofs. The abstract model is the unbounded list of key-value pairs
  ordered by recency, without duplicate keys. The invariant `LInv` says that the
  cache holds exactly the first `cacheCapacity` pairs of the model and that the
  model has no duplicate keys. Both are preserved by every operation, which
  gives the agreement with the model for every sequence of operations.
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

/-- The capacity is three. -/
theorem cacheCapacity_eq : cacheCapacity = 3 := rfl

/-- Touching a pair keeps the keys of the model pairwise distinct. -/
theorem touch_pairwise (m : List (Nat × Nat)) (k v : Nat)
    (h : m.Pairwise (fun p q => p.1 ≠ q.1)) :
    (touch m k v).Pairwise (fun p q => p.1 ≠ q.1) := by
  unfold touch
  refine List.Pairwise.cons ?_ (List.Pairwise.filter _ h)
  intro q hq
  have := (List.mem_filter.1 hq).2
  simp only [bne_iff_ne, ne_eq] at this
  exact fun e => this e.symm

/-- Removing the pairs of one key from a prefix and from the whole list agrees on the first
`j` elements of the filtered list, when the keys are pairwise distinct. -/
theorem filter_take_agree (k : Nat) : ∀ (m : List (Nat × Nat)) (j : Nat),
    m.Pairwise (fun p q => p.1 ≠ q.1) →
    (((m.take (j + 1)).filter (fun p => p.1 != k)).take j) =
      ((m.filter (fun p => p.1 != k)).take j) := by
  intro m
  induction m with
  | nil => intro j _; simp
  | cons x xs ih =>
    intro j hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨hx, hxs⟩ := hpw
    cases j with
    | zero => simp
    | succ j =>
      rw [List.take_succ_cons]
      by_cases hk : (x.1 != k) = true
      · simp only [List.filter_cons, hk, ↓reduceIte, List.take_succ_cons, ih j hxs]
      · have hk' : ¬ (x.1 != k) = true := hk
        have hxk : x.1 = k := by simpa using hk'
        have hall : ∀ y ∈ xs, (y.1 != k) = true := by
          intro y hy
          simp only [bne_iff_ne, ne_eq]
          intro hyk
          exact hx y hy (hxk.trans hyk.symm)
        have hf1 : (xs.take (j + 1)).filter (fun p => p.1 != k) = xs.take (j + 1) :=
          List.filter_eq_self.2 (fun y hy => hall y (List.mem_of_mem_take hy))
        have hf2 : xs.filter (fun p => p.1 != k) = xs :=
          List.filter_eq_self.2 hall
        simp only [List.filter_cons, hk', Bool.false_eq_true, ↓reduceIte]
        rw [hf1, hf2, List.take_take]
        simp

/-- The pairs kept by the cache after a touch are the first ones of the touched model. -/
theorem take_touch (m : List (Nat × Nat)) (k v : Nat)
    (h : m.Pairwise (fun p q => p.1 ≠ q.1)) :
    (touch (m.take cacheCapacity) k v).take cacheCapacity = (touch m k v).take cacheCapacity := by
  rw [cacheCapacity_eq]
  unfold touch
  have := filter_take_agree k m 2 h
  simp only [List.take_succ_cons] at *
  rw [show (2 + 1 : Nat) = 3 from rfl] at this
  rw [this]

/-- Invariant linking the cache to the model: the cache holds the first pairs of the model,
and the model has pairwise distinct keys. -/
def LInv (c : Cache) (m : List (Nat × Nat)) : Prop :=
  c.entries = m.take cacheCapacity ∧ m.Pairwise (fun p q => p.1 ≠ q.1)

/-- The initial cache and the empty model agree. -/
theorem linv_empty : LInv emptyCache [] := by
  simp [LInv, emptyCache]

/-- An accepted operation keeps the cache and the model in agreement. -/
theorem linv_step (c c' : Cache) (m : List (Nat × Nat)) (op : Op)
    (hI : LInv c m) (hs : step c op = some c') : LInv c' (modelStep m op) := by
  obtain ⟨he, hp⟩ := hI
  cases op with
  | put k v =>
    simp only [step] at hs
    cases hs
    refine ⟨?_, touch_pairwise m k v hp⟩
    show (touch c.entries k v).take cacheCapacity = (touch m k v).take cacheCapacity
    rw [he]
    exact take_touch m k v hp
  | get k =>
    simp only [step] at hs
    split at hs
    · cases hs
    · rename_i p hfind
      cases hs
      have hfind' : (m.take cacheCapacity).find? (fun p => p.1 == k) = some p := by
        rw [← he]
        exact hfind
      have hmodel : modelStep m (.get k) = touch m k p.2 := by
        simp only [modelStep, hfind']
      rw [hmodel]
      refine ⟨?_, touch_pairwise m k p.2 hp⟩
      show (touch c.entries k p.2).take cacheCapacity = (touch m k p.2).take cacheCapacity
      rw [he]
      exact take_touch m k p.2 hp

/-- Applying one operation keeps the cache and the model in agreement, whether or not the
operation is accepted. -/
theorem linv_applyOp (c : Cache) (m : List (Nat × Nat)) (op : Op) (hI : LInv c m) :
    LInv (applyOp c op) (modelStep m op) := by
  unfold applyOp
  cases hs : step c op with
  | some c' =>
    simp only [Option.getD_some]
    exact linv_step c c' m op hI hs
  | none =>
    simp only [Option.getD_none]
    obtain ⟨he, hp⟩ := hI
    cases op with
    | put k v => simp [step] at hs
    | get k =>
      simp only [step] at hs
      split at hs
      · rename_i hfind
        have hfind' : (m.take cacheCapacity).find? (fun p => p.1 == k) = none := by
          rw [← he]
          exact hfind
        have hmodel : modelStep m (.get k) = m := by
          simp only [modelStep, hfind']
        rw [hmodel]
        exact ⟨he, hp⟩
      · cases hs

/-- Any sequence of operations keeps the cache and the model in agreement. -/
theorem linv_foldl (ops : List Op) (c : Cache) (m : List (Nat × Nat)) (hI : LInv c m) :
    LInv (ops.foldl applyOp c) (ops.foldl modelStep m) := by
  induction ops generalizing c m with
  | nil => exact hI
  | cons op ops ih => exact ih _ _ (linv_applyOp c m op hI)

/-- The cache never holds more than `cacheCapacity` keys. -/
theorem size_within_capacity (ops : List Op) :
    (runOps ops).entries.length ≤ cacheCapacity := by
  have hI : LInv (runOps ops) (modelRun ops) := linv_foldl ops emptyCache [] linv_empty
  rw [hI.1]
  simp only [List.length_take]
  exact Nat.min_le_left _ _

/-- After a put, the key is found with the value that was put. -/
theorem put_then_get (c c' : Cache) (k v : Nat) (hs : step c (.put k v) = some c') :
    lookup c' k = some v := by
  simp only [step] at hs
  cases hs
  simp [lookup, touch, cacheCapacity_eq, List.take_succ_cons]

/-- When the cache is full and the key is new, the new pair goes to the front and the least
recently used pair, the last one, is the one evicted. -/
theorem eviction_drops_least_recent (c c' : Cache) (k v : Nat)
    (hfull : c.entries.length = cacheCapacity)
    (hnew : ∀ p ∈ c.entries, p.1 ≠ k)
    (hs : step c (.put k v) = some c') :
    c'.entries = (k, v) :: c.entries.dropLast := by
  simp only [step] at hs
  cases hs
  have hf : c.entries.filter (fun p => p.1 != k) = c.entries := by
    apply List.filter_eq_self.2
    intro p hp
    have := hnew p hp
    simp only [bne_iff_ne, ne_eq]
    exact this
  simp only [touch, hf]
  rw [cacheCapacity_eq] at hfull ⊢
  rw [List.dropLast_eq_take]
  have hlen : c.entries.length = 3 := hfull
  rw [hlen]
  simp [List.take_succ_cons]

/-- The cache agrees with the abstract model: it holds exactly the first `cacheCapacity`
pairs of the list of pairs ordered by recency. -/
theorem runOps_matches_model (ops : List Op) :
    (runOps ops).entries = (modelRun ops).take cacheCapacity :=
  (linv_foldl ops emptyCache [] linv_empty).1
