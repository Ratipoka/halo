/-!
  Example 118: Token Ledger Transfers

  A cryptocurrency-like ledger. There is a fixed set of accounts, numbered
  0, 1, ..., numAccounts - 1, and a designated owner who may mint new tokens.
  Operations: transfer tokens between two accounts, mint tokens (owner only),
  burn tokens from an account, approve a spender to move tokens on one's behalf
  (an allowance), and transferFrom, which spends an allowance. Operations that
  are not allowed are rejected and leave the ledger unchanged.

  The ledger starts with all 100 tokens held by the owner (account 0).

  To be proven:
  * the total supply always equals the sum of all account balances;
  * a transfer or a transferFrom never creates or destroys tokens;
  * a transferFrom asking for more than the allowance is rejected;
  * a mint by anybody other than the owner is rejected.
-/

/-- The number of accounts. Accounts are identified by 0, 1, ..., numAccounts - 1. -/
def numAccounts : Nat := 4

/-- The sum of the balances of the first `n` accounts. -/
def sumBalances (bal : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBalances bal n + bal n

/-- The operations that can be applied to the ledger. -/
inductive LedgerOp where
  /-- The account `sender` transfers `amount` tokens to the account `receiver`. -/
  | transfer (sender receiver amount : Nat)
  /-- The account `caller` mints `amount` new tokens into the account `receiver`. -/
  | mint (caller receiver amount : Nat)
  /-- The account `holder` destroys `amount` of its own tokens. -/
  | burn (holder amount : Nat)
  /-- The account `holder` allows `spender` to move up to `amount` tokens from its account. -/
  | approve (holder spender amount : Nat)
  /-- The account `spender` moves `amount` tokens from `holder` to `receiver`, using the allowance granted by `holder`. -/
  | transferFrom (spender holder receiver amount : Nat)

/-- The state of the ledger. -/
structure Ledger where
  /-- The account that is allowed to mint new tokens. -/
  owner : Nat
  /-- The token balance of each account. -/
  balance : Nat → Nat
  /-- The amount that a holder allows a spender to move from its account. -/
  allowance : Nat → Nat → Nat
  /-- The total number of tokens in circulation. -/
  supply : Nat

/-- Set the value at position `a` of a balance function to `v`, leaving all other positions unchanged. -/
def setAt (f : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun i => if i = a then v else f i

/-- Move `amt` tokens from account `src` to account `dst`. -/
def moveFunds (bal : Nat → Nat) (src dst amt : Nat) : Nat → Nat :=
  setAt (setAt bal src (bal src - amt)) dst (bal dst + amt)

/-- The ledger at the start: account 0 is the owner and holds all 100 tokens. -/
def initLedger : Ledger :=
  { owner := 0
    balance := fun i => if i = 0 then 100 else 0
    allowance := fun _ _ => 0
    supply := 100 }

/-- Apply one operation to the ledger. An operation that is not allowed is rejected and leaves the ledger unchanged. -/
def applyOp (l : Ledger) : LedgerOp → Ledger
  | .transfer s r amt =>
    if s < numAccounts ∧ r < numAccounts ∧ s ≠ r ∧ amt ≤ l.balance s then
      { l with balance := moveFunds l.balance s r amt }
    else l
  | .mint c r amt =>
    if c = l.owner ∧ r < numAccounts then
      { l with balance := setAt l.balance r (l.balance r + amt), supply := l.supply + amt }
    else l
  | .burn h amt =>
    if h < numAccounts ∧ amt ≤ l.balance h then
      { l with balance := setAt l.balance h (l.balance h - amt), supply := l.supply - amt }
    else l
  | .approve h sp amt =>
    { l with allowance := fun x y => if x = h ∧ y = sp then amt else l.allowance x y }
  | .transferFrom sp h r amt =>
    if h < numAccounts ∧ r < numAccounts ∧ h ≠ r ∧ amt ≤ l.balance h ∧ amt ≤ l.allowance h sp then
      { l with
        balance := moveFunds l.balance h r amt,
        allowance := fun x y =>
          if x = h ∧ y = sp then l.allowance h sp - amt else l.allowance x y }
    else l

/-- Run a list of operations, in order, starting from the initial ledger. -/
def runLedger (ops : List LedgerOp) : Ledger := ops.foldl applyOp initLedger

/-- After any sequence of operations, the total supply equals the sum of all account balances. -/
theorem supply_is_total_balance (ops : List LedgerOp) :
    sumBalances (runLedger ops).balance numAccounts = (runLedger ops).supply := by
  sorry

/-- A transfer, whether accepted or rejected, keeps the sum of all balances unchanged. -/
theorem transfer_conserves_tokens (l : Ledger) (s r amt : Nat) :
    sumBalances (applyOp l (.transfer s r amt)).balance numAccounts
      = sumBalances l.balance numAccounts := by
  sorry

/-- A transferFrom, whether accepted or rejected, keeps the sum of all balances unchanged. -/
theorem transfer_from_conserves_tokens (l : Ledger) (sp h r amt : Nat) :
    sumBalances (applyOp l (.transferFrom sp h r amt)).balance numAccounts
      = sumBalances l.balance numAccounts := by
  sorry

/-- A transferFrom that asks for more than the allowance granted to the spender is rejected and leaves the ledger unchanged. -/
theorem transfer_from_within_allowance (l : Ledger) (sp h r amt : Nat)
    (h_over : l.allowance h sp < amt) :
    applyOp l (.transferFrom sp h r amt) = l := by
  sorry

/-- A mint by an account other than the owner is rejected and leaves the ledger unchanged. -/
theorem only_owner_mints (l : Ledger) (c r amt : Nat) (h_not_owner : c ≠ l.owner) :
    applyOp l (.mint c r amt) = l := by
  sorry
