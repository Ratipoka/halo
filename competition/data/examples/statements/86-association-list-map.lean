/-
  Example 86: Association List Map

  A finite map from natural-number keys to natural-number values, represented
  as a plain list of key-value pairs. The three operations are `mapInsert` (bind a
  key, replacing any previous binding), `mapFind` (look a key up) and `mapErase`
  (remove a key). Maps are built from a sequence of `put` and `remove` commands.

  To be proven: the basic lookup laws of mapInsert and mapErase, and that the keys of
  a map built by any sequence of commands are pairwise distinct.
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
  sorry

/-- Inserting a key does not change the lookup result for any other key. -/
theorem find_insert_other (k k' v : Nat) (m : AssocMap) (h : k' ≠ k) :
    mapFind k' (mapInsert k v m) = mapFind k' m := by
  sorry

/-- After removing a key, looking that key up finds nothing. -/
theorem find_erase_same (k : Nat) (m : AssocMap) :
    mapFind k (mapErase k m) = none := by
  sorry

/-- Along any sequence of insertions and removals starting from the empty map, no key appears twice. -/
theorem keys_nodup (ops : List MapOp) :
    ((runOps ops []).map Prod.fst).Nodup := by
  sorry
