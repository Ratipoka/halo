/-!
# Example 110: Key-Value Store Transactions

A key-value store (string keys, natural-number values) with nested
transactions. The store keeps committed data, plus a stack of working copies,
one per open transaction (innermost first). Operations: `beginTx` (open a
transaction on top of what the reader currently sees), `put key value` (write
in the innermost transaction), `commit` (the innermost transaction is merged
into its parent, or, for the outermost one, becomes the committed data) and
`rollback` (the innermost transaction is discarded). A write, commit or rollback
with no transaction open is rejected and returns `none`. Reads (`getVal`) see
the innermost working copy, or the committed data when no transaction is open.

To be proven: rolling back a transaction opened and written to inside a store
restores exactly the store as it was at the matching `beginTx`; after a write
inside a transaction, reading the key returns the value written; committing the
outermost transaction makes its data the committed data; and a commit or a
rollback with no open transaction is rejected.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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

/-- Opening a transaction, writing any keys and rolling it back leaves every
reachable store exactly as it was before the transaction. -/
theorem rollback_restores_state (ops : List Op) (writes : List (String × Nat)) :
    runOps (ops ++ [Op.beginTx] ++ writes.map (fun w => Op.put w.1 w.2) ++ [Op.rollback]) = runOps ops := by
  sorry

/-- A write to an open transaction is read back as the written value. -/
theorem put_then_get (s s' : Db) (k : String) (v : Nat) (hs : step s (.put k v) = some s') :
    getVal s' k = some v := by
  sorry

/-- After a write in an open transaction, reading the key returns the value written. -/
theorem get_after_put_in_transaction (ops : List Op) (k : String) (v : Nat)
    (hopen : (runOps ops).stack ≠ []) :
    getVal (runOps (ops ++ [.put k v])) k = some v := by
  sorry

/-- Committing the outermost transaction makes its data the committed data, and no
transaction remains open. -/
theorem commit_outermost_publishes (s s' : Db) (t : String → Option Nat) (h : s.stack = [t])
    (hs : step s .commit = some s') :
    (∀ k, s'.committed k = getVal s k) ∧ s'.stack = [] := by
  sorry

/-- A commit with no open transaction is rejected. -/
theorem commit_without_transaction_rejected (s : Db) (h : s.stack = []) :
    step s .commit = none := by
  sorry

/-- A rollback with no open transaction is rejected. -/
theorem rollback_without_transaction_rejected (s : Db) (h : s.stack = []) :
    step s .rollback = none := by
  sorry
