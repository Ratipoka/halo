/-
  Example 110: Key-Value Store Transactions (proofs)

  Same definitions and theorem statements as the statements file, now with
  complete proofs. The helper lemmas describe how a single operation changes
  the stack of open transactions; they are then combined to show that a
  transaction block which begins, writes and rolls back leaves the store as it
  was.
-/

/-- A key-value store with nested transactions. Keys are strings and values are
natural numbers; a store is a total map that may have no value for a key. The
committed data is what everybody sees; `stack` holds one working copy per open
transaction, the innermost first. -/
structure Db where
  committed : String → Option Nat
  stack : List (String → Option Nat)

/-- Operations: open a transaction, write a key, commit the innermost transaction,
or roll it back. -/
inductive Op where
  | beginTx
  | put (key : String) (value : Nat)
  | commit
  | rollback

/-- The store with no data and no open transaction. -/
def emptyDb : Db :=
  { committed := fun _ => none, stack := [] }

/-- The data a reader sees right now: the innermost open transaction, or the committed data
when no transaction is open. -/
def current (s : Db) : String → Option Nat :=
  match s.stack with
  | [] => s.committed
  | t :: _ => t

/-- Apply one operation. The result is `none` when the operation is rejected. -/
def step (s : Db) : Op → Option Db
  | .beginTx => some { s with stack := current s :: s.stack }
  | .put k v =>
    match s.stack with
    | [] => none
    | t :: rest =>
      some { s with stack := (fun k' => if k' = k then some v else t k') :: rest }
  | .commit =>
    match s.stack with
    | [] => none
    | [t] => some { committed := t, stack := [] }
    | t :: _ :: rest => some { s with stack := t :: rest }
  | .rollback =>
    match s.stack with
    | [] => none
    | _ :: rest => some { s with stack := rest }

/-- Apply one operation, leaving the store unchanged when it is rejected. -/
def applyOp (s : Db) (op : Op) : Db :=
  (step s op).getD s

/-- The store reached from the empty one by applying the operations in order. -/
def runOps (ops : List Op) : Db :=
  ops.foldl applyOp emptyDb

/-- The value of a key as seen right now. -/
def getVal (s : Db) (k : String) : Option Nat :=
  current s k

/-- Opening a transaction pushes the data the reader currently sees onto the stack. -/
theorem applyOp_begin_stack (s : Db) : (applyOp s .beginTx).stack = current s :: s.stack := by
  simp [applyOp, step]

/-- A write inside an open transaction keeps the stack shape and the committed data. -/
theorem applyOp_put_shape (s : Db) (t : String → Option Nat) (rest : List (String → Option Nat))
    (k : String) (v : Nat) (hs : s.stack = t :: rest) :
    ∃ t', (applyOp s (.put k v)).stack = t' :: rest ∧ (applyOp s (.put k v)).committed = s.committed := by
  refine ⟨fun k' => if k' = k then some v else t k', ?_, ?_⟩
  · simp [applyOp, step, hs]
  · simp [applyOp, step, hs]

/-- A block of writes inside an open transaction keeps the transaction on top of the same
stack below it, and keeps the committed data. -/
theorem writes_block_shape (writes : List (String × Nat)) :
    ∀ (s : Db) (t : String → Option Nat) (rest : List (String → Option Nat)),
      s.stack = t :: rest →
      ∃ t', ((writes.map (fun w => Op.put w.1 w.2)).foldl applyOp s).stack = t' :: rest ∧
        ((writes.map (fun w => Op.put w.1 w.2)).foldl applyOp s).committed = s.committed := by
  induction writes with
  | nil =>
    intro s t rest hs
    exact ⟨t, by simpa using hs, rfl⟩
  | cons w ws ih =>
    intro s t rest hs
    obtain ⟨t1, h1, c1⟩ := applyOp_put_shape s t rest w.1 w.2 hs
    obtain ⟨t2, h2, c2⟩ := ih (applyOp s (.put w.1 w.2)) t1 rest h1
    refine ⟨t2, ?_, ?_⟩
    · simpa using h2
    · simpa [c1] using c2

/-- A rollback that is accepted yields the store that the rules give for it. -/
theorem applyOp_rollback_of (X r : Db) (h : step X .rollback = some r) :
    applyOp X .rollback = r := by
  simp [applyOp, h]

/-- A transaction block (open, writes, roll back) leaves the store unchanged. -/
theorem rollback_block_identity (s : Db) (writes : List (String × Nat)) :
    applyOp ((writes.map (fun w => Op.put w.1 w.2)).foldl applyOp (applyOp s .beginTx)) .rollback = s := by
  obtain ⟨t', h1, c1⟩ := writes_block_shape writes (applyOp s .beginTx) (current s) s.stack
    (applyOp_begin_stack s)
  have hstep : step ((writes.map (fun w => Op.put w.1 w.2)).foldl applyOp (applyOp s .beginTx)) .rollback
      = some { ((writes.map (fun w => Op.put w.1 w.2)).foldl applyOp (applyOp s .beginTx)) with
               stack := s.stack } := by
    simp only [step, h1]
  have hc : ((writes.map (fun w => Op.put w.1 w.2)).foldl applyOp (applyOp s .beginTx)).committed = s.committed := by
    rw [c1]
    simp [applyOp, step]
  rw [applyOp_rollback_of _ _ hstep]
  dsimp only
  rw [hc]

/-- Opening a transaction, writing any keys and rolling it back leaves every
reachable store exactly as it was before the transaction. -/
theorem rollback_restores_state (ops : List Op) (writes : List (String × Nat)) :
    runOps (ops ++ [Op.beginTx] ++ writes.map (fun w => Op.put w.1 w.2) ++ [Op.rollback]) = runOps ops := by
  simp only [runOps, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact rollback_block_identity _ writes

/-- After a write to a store with an open transaction, reading the key gives the value written. -/
theorem getVal_applyOp_put (s : Db) (k : String) (v : Nat) (hopen : s.stack ≠ []) :
    getVal (applyOp s (.put k v)) k = some v := by
  obtain ⟨t, rest, ht⟩ := List.exists_cons_of_ne_nil hopen
  simp [applyOp, step, getVal, current, ht]

/-- A write to an open transaction is read back as the written value. -/
theorem put_then_get (s s' : Db) (k : String) (v : Nat) (hs : step s (.put k v) = some s') :
    getVal s' k = some v := by
  cases hst : s.stack with
  | nil => simp [step, hst] at hs
  | cons t rest =>
    simp only [step, hst] at hs
    cases hs
    simp [getVal, current]

/-- After a write in an open transaction, reading the key returns the value written. -/
theorem get_after_put_in_transaction (ops : List Op) (k : String) (v : Nat)
    (hopen : (runOps ops).stack ≠ []) :
    getVal (runOps (ops ++ [.put k v])) k = some v := by
  have hrun : runOps (ops ++ [.put k v]) = applyOp (runOps ops) (.put k v) := by
    unfold runOps
    rw [List.foldl_append]
    rfl
  rw [hrun]
  exact getVal_applyOp_put (runOps ops) k v hopen

/-- Committing the outermost transaction makes its data the committed data, and no
transaction remains open. -/
theorem commit_outermost_publishes (s s' : Db) (t : String → Option Nat) (h : s.stack = [t])
    (hs : step s .commit = some s') :
    (∀ k, s'.committed k = getVal s k) ∧ s'.stack = [] := by
  simp only [step, h] at hs
  cases hs
  simp [getVal, current, h]

/-- A commit with no open transaction is rejected. -/
theorem commit_without_transaction_rejected (s : Db) (h : s.stack = []) :
    step s .commit = none := by
  simp [step, h]

/-- A rollback with no open transaction is rejected. -/
theorem rollback_without_transaction_rejected (s : Db) (h : s.stack = []) :
    step s .rollback = none := by
  simp [step, h]
