/-
  Example 86: Association List Map (proofs)

  Same definitions and statements as the statements file, with complete proofs.
  The key-uniqueness theorem is proved for an arbitrary starting map whose keys
  are unique, by induction on the list of commands; the helper lemmas show that
  `mapErase` removes the key and keeps the other keys unique.
-/

/-- An association list: a list of (key, value) pairs over natural numbers. -/
abbrev AssocMap := List (Nat × Nat)

/-- Look up a key in an association list and return its bound value, if any. -/
def mapFind (k : Nat) : AssocMap → Option Nat
  | [] => none
  | (k', v) :: m => if k' = k then some v else mapFind k m

/-- Remove every pair whose key equals the given key. -/
def mapErase (k : Nat) (m : AssocMap) : AssocMap :=
  m.filter (fun p => p.1 != k)

/-- Bind a key to a value, discarding any previous binding for that key. -/
def mapInsert (k v : Nat) (m : AssocMap) : AssocMap :=
  (k, v) :: mapErase k m

/-- A command that updates a map: bind a key to a value, or remove a key. -/
inductive MapOp where
  | put (k v : Nat)
  | remove (k : Nat)

/-- Apply one command to a map. -/
def applyOp : MapOp → AssocMap → AssocMap
  | .put k v, m => mapInsert k v m
  | .remove k, m => mapErase k m

/-- Apply a sequence of commands to a map, in order. -/
def runOps : List MapOp → AssocMap → AssocMap
  | [], m => m
  | op :: ops, m => runOps ops (applyOp op m)

/-- After inserting a key, looking that key up returns the newly bound value. -/
theorem find_insert_same (k v : Nat) (m : AssocMap) :
    mapFind k (mapInsert k v m) = some v := by
  simp [mapInsert, mapFind]

/-- Removing a key never removes the pairs of any other key, so lookups of other keys are unchanged. -/
theorem find_erase_other (k k' : Nat) (m : AssocMap) (h : k' ≠ k) :
    mapFind k' (mapErase k m) = mapFind k' m := by
  induction m with
  | nil => simp [mapErase, mapFind]
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [mapErase, List.filter_cons] at ih ⊢
    by_cases hak : (a != k) = true
    · simp only [hak, ite_true]
      simp only [mapFind]
      by_cases hka : a = k'
      · simp [hka]
      · simp [hka, ih]
    · simp only [hak, Bool.false_eq_true, ite_false]
      have hak' : a = k := by simpa using hak
      simp only [mapFind]
      have hne : ¬ a = k' := by
        intro e
        apply h
        rw [← e, hak']
      simp [hne, ih]

/-- Inserting a key does not change the lookup result for any other key. -/
theorem find_insert_other (k k' v : Nat) (m : AssocMap) (h : k' ≠ k) :
    mapFind k' (mapInsert k v m) = mapFind k' m := by
  simp only [mapInsert, mapFind]
  have hne : ¬ k = k' := fun e => h e.symm
  simp only [hne, ite_false]
  exact find_erase_other k k' m h

/-- After removing a key, looking that key up finds nothing. -/
theorem find_erase_same (k : Nat) (m : AssocMap) :
    mapFind k (mapErase k m) = none := by
  induction m with
  | nil => simp [mapErase, mapFind]
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [mapErase, List.filter_cons] at ih ⊢
    by_cases hak : (a != k) = true
    · simp only [hak, ite_true]
      simp only [mapFind]
      have hne : ¬ a = k := by simpa using hak
      simp [hne, ih]
    · simp only [hak, Bool.false_eq_true, ite_false]
      exact ih

/-- The keys of an erased map are pairwise distinct whenever the keys of the original map are. -/
theorem erase_keys_nodup (k : Nat) (m : AssocMap) (h : (m.map Prod.fst).Nodup) :
    ((mapErase k m).map Prod.fst).Nodup :=
  List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) h

/-- The erased key does not occur among the keys of the erased map. -/
theorem erase_key_not_mem (k : Nat) (m : AssocMap) :
    k ∉ (mapErase k m).map Prod.fst := by
  intro hmem
  simp only [mapErase, List.mem_map, List.mem_filter] at hmem
  obtain ⟨p, ⟨_, hp⟩, hk⟩ := hmem
  simp [hk] at hp

/-- Inserting a key into a map with distinct keys keeps the keys distinct. -/
theorem insert_keys_nodup (k v : Nat) (m : AssocMap) (h : (m.map Prod.fst).Nodup) :
    ((mapInsert k v m).map Prod.fst).Nodup := by
  simp only [mapInsert, List.map_cons]
  exact List.nodup_cons.mpr ⟨erase_key_not_mem k m, erase_keys_nodup k m h⟩

/-- Applying any single command to a map with distinct keys keeps the keys distinct. -/
theorem applyOp_keys_nodup (op : MapOp) (m : AssocMap) (h : (m.map Prod.fst).Nodup) :
    ((applyOp op m).map Prod.fst).Nodup := by
  cases op with
  | put k v => exact insert_keys_nodup k v m h
  | remove k => exact erase_keys_nodup k m h

/-- Along any sequence of insertions and removals starting from the empty map, no key appears twice. -/
theorem keys_nodup (ops : List MapOp) :
    ((runOps ops []).map Prod.fst).Nodup := by
  have gen : ∀ (ops : List MapOp) (m : AssocMap), (m.map Prod.fst).Nodup →
      ((runOps ops m).map Prod.fst).Nodup := by
    intro ops
    induction ops with
    | nil => intro m h; exact h
    | cons op rest ih =>
      intro m h
      exact ih (applyOp op m) (applyOp_keys_nodup op m h)
  exact gen ops [] List.nodup_nil
