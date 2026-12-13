/-!
# Bank account system: complete development

This file contains the same definitions and the same theorem statements as the
statements file, now fully proved.

The proofs rely on two facts. First, the balances of all accounts stay
non-negative when the state starts that way (the invariant is `Nonneg`, below).
Second, the total money changes by exactly the flow of each successful
operation, which is shown by a case analysis on the operations.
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

/-- The total money of a concatenation is the sum of the totals. -/
theorem totalOf_append (l1 l2 : List (Nat × Int)) :
    totalOf (l1 ++ l2) = totalOf l1 + totalOf l2 := by
  induction l1 with
  | nil => simp [totalOf]
  | cons p rest ih =>
    obtain ⟨k, b⟩ := p
    simp only [List.cons_append, totalOf, ih]
    omega

/-- A balance found by `findBal` comes from an account of a non-negative list. -/
theorem findBal_nonneg (accs : List (Nat × Int)) (id : Nat) (bal : Int)
    (hinv : ∀ p ∈ accs, 0 ≤ p.2) (h : findBal accs id = some bal) : 0 ≤ bal := by
  induction accs with
  | nil => simp [findBal] at h
  | cons p rest ih =>
    obtain ⟨k, b⟩ := p
    unfold findBal at h
    split at h
    · cases h
      exact hinv (k, bal) (by simp)
    · exact ih (fun q hq => hinv q (by simp [hq])) h

/-- Replacing one balance by a non-negative value keeps all balances non-negative. -/
theorem setBal_nonneg (accs : List (Nat × Int)) (id : Nat) (v : Int)
    (hinv : ∀ p ∈ accs, 0 ≤ p.2) (hv : 0 ≤ v) : ∀ p ∈ setBal accs id v, 0 ≤ p.2 := by
  induction accs with
  | nil => simp [setBal]
  | cons q rest ih =>
    obtain ⟨k, b⟩ := q
    by_cases hk : k = id
    · intro p hp
      simp [setBal, hk] at hp
      rcases hp with rfl | hp
      · exact hv
      · exact hinv p (by simp [hp])
    · intro p hp
      simp [setBal, hk] at hp
      rcases hp with rfl | hp
      · exact hinv (k, b) (by simp)
      · exact ih (fun q hq => hinv q (by simp [hq])) p hp

/-- Replacing the balance of an existing account changes the total by the difference. -/
theorem totalOf_setBal (accs : List (Nat × Int)) (id : Nat) (old v : Int)
    (h : findBal accs id = some old) :
    totalOf (setBal accs id v) + old = totalOf accs + v := by
  induction accs with
  | nil => simp [findBal] at h
  | cons q rest ih =>
    obtain ⟨k, b⟩ := q
    by_cases hk : k = id
    · simp [findBal, setBal, totalOf, hk] at h ⊢
      omega
    · simp [findBal, setBal, totalOf, hk] at h ⊢
      have := ih h
      omega

/-- Opening an account keeps the total money. -/
theorem openAcc_total (b b' : Bank) (id : Nat) (h : openAcc b id = some b') :
    totalOf b'.accounts = totalOf b.accounts := by
  unfold openAcc at h
  split at h
  · simp at h
  · cases h
    simp [totalOf_append, totalOf]

/-- A successful deposit adds the deposited amount to the total money. -/
theorem depositTo_total (b b' : Bank) (id amt : Nat) (h : depositTo b id amt = some b') :
    totalOf b'.accounts = totalOf b.accounts + amt := by
  unfold depositTo at h
  split at h
  · rename_i bal hf
    cases h
    have := totalOf_setBal b.accounts id bal (bal + amt) hf
    simp only
    omega
  · simp at h

/-- A successful withdrawal removes the withdrawn amount from the total money. -/
theorem withdrawFrom_total (b b' : Bank) (id amt : Nat) (h : withdrawFrom b id amt = some b') :
    totalOf b'.accounts = totalOf b.accounts - amt := by
  unfold withdrawFrom at h
  split at h
  · rename_i bal hf
    split at h
    · cases h
      have := totalOf_setBal b.accounts id bal (bal - amt) hf
      simp only
      omega
    · simp at h
  · simp at h

/-- A successful transfer does not change the total money. -/
theorem transfer_total (b b' : Bank) (src dst amt : Nat)
    (h : transferFunds b src dst amt = some b') :
    totalOf b'.accounts = totalOf b.accounts := by
  unfold transferFunds at h
  split at h
  · rename_i b1 hw
    have h1 := withdrawFrom_total b b1 src amt hw
    have h2 := depositTo_total b1 b' dst amt h
    omega
  · simp at h

/-- The effect of one successful operation on the total money is its flow. -/
theorem step_total (b b' : Bank) (op : Op) (h : step b op = some b') :
    totalOf b'.accounts = totalOf b.accounts + flow op := by
  cases op with
  | create id =>
    have h' : openAcc b id = some b' := h
    have := openAcc_total b b' id h'
    simp only [flow]
    omega
  | deposit id amt =>
    have h' : depositTo b id amt = some b' := h
    have := depositTo_total b b' id amt h'
    simp only [flow]
    omega
  | withdraw id amt =>
    have h' : withdrawFrom b id amt = some b' := h
    have := withdrawFrom_total b b' id amt h'
    simp only [flow]
    omega
  | transfer src dst amt =>
    have h' : transferFunds b src dst amt = some b' := h
    have := transfer_total b b' src dst amt h'
    simp only [flow]
    omega

/-- A successful withdrawal keeps all balances non-negative. -/
theorem withdrawFrom_nonneg (b b' : Bank) (id amt : Nat)
    (hb : ∀ p ∈ b.accounts, 0 ≤ p.2) (h : withdrawFrom b id amt = some b') :
    ∀ p ∈ b'.accounts, 0 ≤ p.2 := by
  unfold withdrawFrom at h
  split at h
  · rename_i bal hf
    split at h
    · rename_i hle
      cases h
      have := findBal_nonneg b.accounts id bal hb hf
      exact setBal_nonneg b.accounts id (bal - amt) hb (by omega)
    · simp at h
  · simp at h

/-- A successful deposit keeps all balances non-negative. -/
theorem depositTo_nonneg (b b' : Bank) (id amt : Nat)
    (hb : ∀ p ∈ b.accounts, 0 ≤ p.2) (h : depositTo b id amt = some b') :
    ∀ p ∈ b'.accounts, 0 ≤ p.2 := by
  unfold depositTo at h
  split at h
  · rename_i bal hf
    cases h
    have := findBal_nonneg b.accounts id bal hb hf
    exact setBal_nonneg b.accounts id (bal + amt) hb (by omega)
  · simp at h

/-- A successful operation keeps all balances non-negative. -/
theorem step_nonneg (b b' : Bank) (op : Op)
    (hb : ∀ p ∈ b.accounts, 0 ≤ p.2) (h : step b op = some b') :
    ∀ p ∈ b'.accounts, 0 ≤ p.2 := by
  cases op with
  | create id =>
    have h' : openAcc b id = some b' := h
    unfold openAcc at h'
    split at h'
    · simp at h'
    · cases h'
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hb p hp
      · simp
  | deposit id amt =>
    exact depositTo_nonneg b b' id amt hb h
  | withdraw id amt =>
    exact withdrawFrom_nonneg b b' id amt hb h
  | transfer src dst amt =>
    have h' : transferFunds b src dst amt = some b' := h
    unfold transferFunds at h'
    split at h'
    · rename_i b1 hw
      exact depositTo_nonneg b1 b' dst amt (withdrawFrom_nonneg b b1 src amt hb hw) h'
    · simp at h'

/-- Applying one operation keeps all balances non-negative. -/
theorem applyOp_nonneg (b : Bank) (op : Op) (hb : ∀ p ∈ b.accounts, 0 ≤ p.2) :
    ∀ p ∈ (applyOp b op).accounts, 0 ≤ p.2 := by
  unfold applyOp
  cases hs : step b op with
  | none => simpa using hb
  | some b' =>
    simp only [Option.getD_some]
    exact step_nonneg b b' op hb hs

/-- Applying a list of operations keeps all balances non-negative. -/
theorem runOps_nonneg (ops : List Op) : ∀ b : Bank,
    (∀ p ∈ b.accounts, 0 ≤ p.2) → ∀ p ∈ (runOps b ops).accounts, 0 ≤ p.2 := by
  induction ops with
  | nil =>
    intro b hb
    simpa [runOps] using hb
  | cons op ops ih =>
    intro b hb
    simp only [runOps, List.foldl_cons]
    exact ih (applyOp b op) (applyOp_nonneg b op hb)

/-- The total money after a list of operations equals the starting total plus the
sum of the flows of the successful operations. -/
theorem total_flow (ops : List Op) : ∀ b : Bank,
    totalOf (runOps b ops).accounts = totalOf b.accounts + netFlow b ops := by
  induction ops with
  | nil =>
    intro b
    simp [runOps, netFlow]
  | cons op ops ih =>
    intro b
    cases hs : step b op with
    | none =>
      have hap : applyOp b op = b := by simp [applyOp, hs]
      have hnf : netFlow b (op :: ops) = netFlow b ops := by
        simp [netFlow, hs]
      have e : runOps b (op :: ops) = runOps (applyOp b op) ops := rfl
      rw [hnf, e, hap]
      exact ih b
    | some b' =>
      have hap : applyOp b op = b' := by simp [applyOp, hs]
      have hnf : netFlow b (op :: ops) = flow op + netFlow b' ops := by
        simp [netFlow, hs]
      have hst := step_total b b' op hs
      have := ih b'
      have e : runOps b (op :: ops) = runOps (applyOp b op) ops := rfl
      rw [hnf, e, hap]
      omega

/-- No account ever has a negative balance, whatever sequence of operations is
applied to the empty bank. -/
theorem balance_nonneg (ops : List Op) (id : Nat) (bal : Int)
    (h : (id, bal) ∈ (runOps Bank.empty ops).accounts) : 0 ≤ bal :=
  runOps_nonneg ops Bank.empty (fun p hp => by simp [Bank.empty] at hp) (id, bal) h

/-- A successful transfer leaves the total amount of money unchanged. -/
theorem transfer_conserves (b b' : Bank) (src dst amt : Nat)
    (h : transferFunds b src dst amt = some b') :
    totalOf b'.accounts = totalOf b.accounts :=
  transfer_total b b' src dst amt h

/-- From any starting bank, the total money after a sequence of operations is
the total money before them, plus the successful deposits, minus the
successful withdrawals. -/
theorem total_after_ops (b : Bank) (ops : List Op) :
    totalOf (runOps b ops).accounts = totalOf b.accounts + netFlow b ops :=
  total_flow ops b

/-- A rejected operation leaves the state of the bank unchanged. -/
theorem rejected_unchanged (b : Bank) (op : Op) (h : step b op = none) :
    applyOp b op = b := by
  simp [applyOp, h]
