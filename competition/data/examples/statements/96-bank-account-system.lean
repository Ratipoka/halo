/-!
# Bank account system

A bank holds several accounts. Each account has a natural number as identifier
and an integer balance. The bank state is the list of its accounts. Four
operations can be applied to it:

* `create id` opens a new account with balance zero,
* `deposit id amt` adds `amt` to the balance of an account,
* `withdraw id amt` removes `amt` from the balance of an account,
* `transfer src dst amt` moves `amt` from one account to another.

An operation is rejected when it cannot be carried out: the account does not
exist, the identifier is already taken, or the balance is too low. A rejected
operation leaves the state unchanged.

The code below defines the operations. The theorems state what must hold for
every sequence of operations applied to the bank, in any order:

* no balance ever becomes negative (starting from the empty bank),
* a transfer does not change the total amount of money,
* the total money after a sequence of operations equals the total money before
  it, plus the successful deposits, minus the successful withdrawals,
* a rejected operation changes nothing.

Every theorem is left as `sorry`; the complete development is in the matching
proofs file.
-/

/-- An operation that can be requested from the bank. Amounts are natural
numbers, so they are never negative. -/
inductive Op where
  /-- Open a new account, with balance zero, under the given identifier. -/
  | create (id : Nat)
  /-- Add an amount of money to the account with the given identifier. -/
  | deposit (id : Nat) (amt : Nat)
  /-- Remove an amount of money from the account with the given identifier. -/
  | withdraw (id : Nat) (amt : Nat)
  /-- Move an amount of money from one account to another. -/
  | transfer (src dst : Nat) (amt : Nat)

/-- The state of the bank: its accounts, as a list of pairs made of an
identifier and a balance. -/
structure Bank where
  /-- The accounts of the bank, as (identifier, balance) pairs. -/
  accounts : List (Nat × Int)

/-- The bank with no accounts. -/
def Bank.empty : Bank := ⟨[]⟩

/-- The balance of the account with identifier `id`, if this account exists. -/
def findBal : List (Nat × Int) → Nat → Option Int
  | [], _ => none
  | (k, b) :: rest, id => if k = id then some b else findBal rest id

/-- Replace the balance of the account with identifier `id` by a new value. -/
def setBal : List (Nat × Int) → Nat → Int → List (Nat × Int)
  | [], _, _ => []
  | (k, b) :: rest, id, v => if k = id then (k, v) :: rest else (k, b) :: setBal rest id v

/-- The total amount of money held by a list of accounts. -/
def totalOf : List (Nat × Int) → Int
  | [] => 0
  | (_, b) :: rest => b + totalOf rest

/-- Open an account under the identifier `id`. Rejected if the identifier is
already in use. -/
def openAcc (b : Bank) (id : Nat) : Option Bank :=
  match findBal b.accounts id with
  | some _ => none
  | none => some ⟨b.accounts ++ [(id, 0)]⟩

/-- Add `amt` to the account `id`. Rejected if the account does not exist. -/
def depositTo (b : Bank) (id amt : Nat) : Option Bank :=
  match findBal b.accounts id with
  | some bal => some ⟨setBal b.accounts id (bal + amt)⟩
  | none => none

/-- Remove `amt` from the account `id`. Rejected if the account does not exist
or if its balance is lower than `amt`. -/
def withdrawFrom (b : Bank) (id amt : Nat) : Option Bank :=
  match findBal b.accounts id with
  | some bal =>
    if amt ≤ bal then some ⟨setBal b.accounts id (bal - amt)⟩ else none
  | none => none

/-- Move `amt` from account `src` to account `dst`: a withdrawal followed by a
deposit. Rejected if either step is rejected. -/
def transferFunds (b : Bank) (src dst amt : Nat) : Option Bank :=
  match withdrawFrom b src amt with
  | some b' => depositTo b' dst amt
  | none => none

/-- Apply one operation to the bank. `none` means that the operation is rejected. -/
def step (b : Bank) : Op → Option Bank
  | .create id => openAcc b id
  | .deposit id amt => depositTo b id amt
  | .withdraw id amt => withdrawFrom b id amt
  | .transfer src dst amt => transferFunds b src dst amt

/-- Apply one operation to the bank; a rejected operation returns the bank
unchanged. -/
def applyOp (b : Bank) (op : Op) : Bank := (step b op).getD b

/-- Apply a list of operations, one after the other, starting from the bank `b`. -/
def runOps (b : Bank) (ops : List Op) : Bank := ops.foldl applyOp b

/-- The change in the total money caused by an operation that succeeds: a
deposit brings money in, a withdrawal takes money out, and the other
operations only move money around or create accounts. -/
def flow : Op → Int
  | .create _ => 0
  | .deposit _ amt => amt
  | .withdraw _ amt => -amt
  | .transfer _ _ _ => 0

/-- The sum of the flows of the operations that succeed when the list of
operations is applied, in order, starting from the bank `b`. -/
def netFlow (b : Bank) : List Op → Int
  | [] => 0
  | op :: ops =>
    match step b op with
    | some b' => flow op + netFlow b' ops
    | none => netFlow b ops

/-- No account ever has a negative balance, whatever sequence of operations is
applied to the empty bank. -/
theorem balance_nonneg (ops : List Op) (id : Nat) (bal : Int)
    (h : (id, bal) ∈ (runOps Bank.empty ops).accounts) : 0 ≤ bal := by sorry

/-- A successful transfer leaves the total amount of money unchanged. -/
theorem transfer_conserves (b b' : Bank) (src dst amt : Nat)
    (h : transferFunds b src dst amt = some b') :
    totalOf b'.accounts = totalOf b.accounts := by sorry

/-- From any starting bank, the total money after a sequence of operations is
the total money before them, plus the successful deposits, minus the
successful withdrawals. -/
theorem total_after_ops (b : Bank) (ops : List Op) :
    totalOf (runOps b ops).accounts = totalOf b.accounts + netFlow b ops := by sorry

/-- A rejected operation leaves the state of the bank unchanged. -/
theorem rejected_unchanged (b : Bank) (op : Op) (h : step b op = none) :
    applyOp b op = b := by sorry
