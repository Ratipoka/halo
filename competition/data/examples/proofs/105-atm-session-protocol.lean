/-!
# ATM session protocol

An automated teller machine serves one card at a time. A session goes through four modes:
`idle` (no card), `cardInserted` (waiting for the PIN), `authenticated` (the PIN was
accepted, cash may be withdrawn) and `dispensing` (cash has just been paid out).

The ATM knows the correct PIN (`1234`) and allows at most three wrong PINs for a card.
After the third wrong PIN the card is blocked: it is ejected, and a blocked card is never
accepted again.

The state also records the cash held by the ATM, the balance of the account on the card,
and the total amount dispensed so far (for the accounting of cash and balance).

Operations:
* `insertCard`: a card is inserted while the ATM is idle; it is refused if the card is
  blocked. The wrong-PIN counter starts at zero.
* `enterPin pin`: the PIN is checked while a card is inserted. The correct PIN authenticates
  the session; a wrong PIN is counted, and the third wrong PIN blocks the card.
* `withdraw amt`: cash is paid out in the authenticated mode, when the ATM holds enough cash
  and the account has enough money. The session then goes to the dispensing mode.
* `eject`: the card is returned and the session ends (the mode becomes idle).

Any operation that is not allowed in the current mode leaves the state unchanged.

To prove, for every sequence of operations applied to the initial ATM:
* money is dispensed only in the authenticated mode;
* a blocked card never reaches the authenticated mode;
* the cash held by the ATM never goes below zero;
* the amount dispensed is subtracted from the account and from the ATM cash.
-/

/-- The modes of an ATM session. -/
inductive Mode where
  | idle
  | cardInserted
  | authenticated
  | dispensing
  deriving DecidableEq

/-- The PIN that authenticates the card. -/
def correctPin : Nat := 1234

/-- The number of wrong PINs after which the card is blocked. -/
def maxAttempts : Nat := 3

/-- Operations of the ATM: card insertion, PIN entry, cash withdrawal and card ejection. -/
inductive Op where
  | insertCard
  | enterPin (pin : Nat)
  | withdraw (amt : Nat)
  | eject

/-- State of the ATM: the session mode, the number of wrong PINs entered for the current
card, whether the card is blocked, the cash in the machine, the balance of the account
on the card, and the total dispensed so far. -/
structure State where
  mode : Mode
  attempts : Nat
  blocked : Bool
  cash : Int
  balance : Int
  dispensed : Nat

/-- The ATM before any session: idle, no card blocked, 1000 cents of cash in the machine
and an account holding 500 cents. -/
def initial : State where
  mode := .idle
  attempts := 0
  blocked := false
  cash := 1000
  balance := 500
  dispensed := 0

/-- Effect of one operation on the ATM. -/
def step (s : State) : Op → State
  | .insertCard =>
    if s.mode = .idle ∧ s.blocked = false then
      { s with mode := .cardInserted, attempts := 0 }
    else
      s
  | .enterPin pin =>
    if s.mode = .cardInserted ∧ s.blocked = false then
      if pin = correctPin then
        { s with mode := .authenticated, attempts := 0 }
      else if s.attempts + 1 ≥ maxAttempts then
        { s with mode := .idle, attempts := s.attempts + 1, blocked := true }
      else
        { s with attempts := s.attempts + 1 }
    else
      s
  | .withdraw amt =>
    if s.mode = .authenticated ∧ (amt : Int) ≤ s.cash ∧ (amt : Int) ≤ s.balance then
      { s with
        mode := .dispensing
        cash := s.cash - amt
        balance := s.balance - amt
        dispensed := s.dispensed + amt }
    else
      s
  | .eject =>
    if s.mode = .idle then
      s
    else
      { s with mode := .idle }

/-- The state reached from `s` after applying the operations in order. -/
def run (s : State) : List Op → State
  | [] => s
  | o :: os => run (step s o) os

/-- Invariant of the cash and the accounts: the cash is never negative, and the cash and
the balance each account for the total dispensed. -/
def Good (s : State) : Prop :=
  0 ≤ s.cash ∧ s.cash + (s.dispensed : Int) = 1000 ∧ s.balance + (s.dispensed : Int) = 500

/-- A blocked card is never in the authenticated mode. -/
def Locked (s : State) : Prop :=
  s.blocked = true → s.mode ≠ .authenticated

/-- The initial ATM satisfies the cash invariant. -/
theorem good_initial : Good initial := by
  simp [Good, initial]

/-- The initial ATM satisfies the blocked-card invariant. -/
theorem locked_initial : Locked initial := by
  intro h
  simp [initial] at h

/-- Every single operation preserves the cash invariant. -/
theorem good_step (s : State) (o : Op) (h : Good s) : Good (step s o) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases o with
  | insertCard =>
    dsimp only [step]
    repeat' split
    all_goals exact ⟨h1, h2, h3⟩
  | enterPin pin =>
    dsimp only [step]
    repeat' split
    all_goals exact ⟨h1, h2, h3⟩
  | withdraw amt =>
    dsimp only [step]
    split
    next hc =>
      obtain ⟨_, hc1, hc2⟩ := hc
      refine ⟨?_, ?_, ?_⟩
      · show 0 ≤ s.cash - (amt : Int)
        omega
      · show s.cash - (amt : Int) + ((s.dispensed + amt : Nat) : Int) = 1000
        omega
      · show s.balance - (amt : Int) + ((s.dispensed + amt : Nat) : Int) = 500
        omega
    · exact ⟨h1, h2, h3⟩
  | eject =>
    dsimp only [step]
    repeat' split
    all_goals exact ⟨h1, h2, h3⟩

/-- Every single operation preserves the blocked-card invariant. -/
theorem locked_step (s : State) (o : Op) (h : Locked s) : Locked (step s o) := by
  intro hb
  cases o with
  | insertCard =>
    by_cases hc : s.mode = .idle ∧ s.blocked = false
    · have hs : step s .insertCard = { s with mode := .cardInserted, attempts := 0 } := by
        simp only [step]
        rw [ite_eq_left hc]
      rw [hs] at hb ⊢
      simp
    · have hs : step s .insertCard = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs] at hb ⊢
      exact h hb
  | enterPin pin =>
    by_cases hc : s.mode = .cardInserted ∧ s.blocked = false
    · by_cases hp : pin = correctPin
      · have hs : step s (.enterPin pin) = { s with mode := .authenticated, attempts := 0 } := by
          simp only [step]
          rw [ite_eq_left hc, ite_eq_left hp]
        rw [hs] at hb
        simp [hc.2] at hb
      · by_cases hl : s.attempts + 1 ≥ maxAttempts
        · have hs : step s (.enterPin pin) = { s with
              mode := .idle, attempts := s.attempts + 1, blocked := true } := by
            simp only [step]
            rw [ite_eq_left hc, ite_eq_right hp, ite_eq_left hl]
          rw [hs] at hb ⊢
          simp
        · have hs : step s (.enterPin pin) = { s with attempts := s.attempts + 1 } := by
            simp only [step]
            rw [ite_eq_left hc, ite_eq_right hp, ite_eq_right hl]
          rw [hs] at hb
          simp [hc.2] at hb
    · have hs : step s (.enterPin pin) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs] at hb ⊢
      exact h hb
  | withdraw amt =>
    by_cases hc : s.mode = .authenticated ∧ (amt : Int) ≤ s.cash ∧ (amt : Int) ≤ s.balance
    · have hs : step s (.withdraw amt) = { s with
          mode := .dispensing
          cash := s.cash - amt
          balance := s.balance - amt
          dispensed := s.dispensed + amt } := by
        simp only [step]
        rw [ite_eq_left hc]
      rw [hs] at hb ⊢
      simp
    · have hs : step s (.withdraw amt) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs] at hb ⊢
      exact h hb
  | eject =>
    by_cases hc : s.mode = .idle
    · have hs : step s .eject = s := by
        simp only [step]
        rw [ite_eq_left hc]
      rw [hs] at hb ⊢
      exact h hb
    · have hs : step s .eject = { s with mode := .idle } := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs] at hb ⊢
      simp

/-- The cash invariant holds after any sequence of operations. -/
theorem good_run (ops : List Op) : ∀ s : State, Good s → Good (run s ops) := by
  induction ops with
  | nil =>
    intro s h
    exact h
  | cons o os ih =>
    intro s h
    exact ih (step s o) (good_step s o h)

/-- The blocked-card invariant holds after any sequence of operations. -/
theorem locked_run (ops : List Op) : ∀ s : State, Locked s → Locked (run s ops) := by
  induction ops with
  | nil =>
    intro s h
    exact h
  | cons o os ih =>
    intro s h
    exact ih (step s o) (locked_step s o h)

/-- Once the card is blocked, it stays blocked: no operation unblocks the ATM. -/
theorem blocked_step (s : State) (o : Op) (h : s.blocked = true) :
    (step s o).blocked = true := by
  cases o with
  | insertCard =>
    dsimp only [step]
    repeat' split
    all_goals simp_all
  | enterPin pin =>
    dsimp only [step]
    repeat' split
    all_goals simp_all
  | withdraw amt =>
    dsimp only [step]
    repeat' split
    all_goals simp_all
  | eject =>
    dsimp only [step]
    repeat' split
    all_goals simp_all

/-- Once the card is blocked, it stays blocked for any sequence of operations. -/
theorem blocked_run (ops : List Op) : ∀ s : State, s.blocked = true →
    (run s ops).blocked = true := by
  induction ops with
  | nil =>
    intro s h
    exact h
  | cons o os ih =>
    intro s h
    exact ih (step s o) (blocked_step s o h)

/-- Running two lists of operations in turn is the same as running their concatenation. -/
theorem run_append (s : State) (a b : List Op) : run s (a ++ b) = run (run s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons o os ih =>
    simp only [List.cons_append, run]
    exact ih (step s o)

/-- Money is dispensed only in the authenticated mode: any operation that changes the
total dispensed starts from an authenticated session. -/
theorem dispense_only_when_authenticated (s : State) (o : Op)
    (h : (step s o).dispensed ≠ s.dispensed) :
    s.mode = .authenticated := by
  cases o with
  | insertCard =>
    simp only [step] at h
    repeat' split at h
    all_goals exact (h rfl).elim
  | enterPin pin =>
    simp only [step] at h
    repeat' split at h
    all_goals exact (h rfl).elim
  | withdraw amt =>
    simp only [step] at h
    split at h
    next hc => exact hc.1
    · exact (h rfl).elim
  | eject =>
    simp only [step] at h
    repeat' split at h
    all_goals exact (h rfl).elim

/-- Once a card is blocked, no sequence of operations that follows can authenticate the
session: starting from the initial ATM, after any operations that block the card, any
further operations leave the session out of the authenticated mode. -/
theorem blocked_card_never_authenticated (ops1 ops2 : List Op)
    (h : (run initial ops1).blocked = true) :
    (run initial (ops1 ++ ops2)).mode ≠ .authenticated := by
  rw [run_append]
  have hL := locked_run ops2 (run initial ops1) (locked_run ops1 initial locked_initial)
  exact hL (blocked_run ops2 (run initial ops1) h)

/-- The cash in the machine never goes below zero, for any sequence of operations applied
to the initial ATM. -/
theorem cash_nonnegative (ops : List Op) : 0 ≤ (run initial ops).cash := by
  exact (good_run ops initial good_initial).1

/-- The cash in the machine plus the total dispensed is the initial cash, and the account
balance plus the total dispensed is the initial balance, for any sequence of operations
applied to the initial ATM. -/
theorem dispensed_accounting (ops : List Op) :
    (run initial ops).cash + ((run initial ops).dispensed : Int) = 1000
      ∧ (run initial ops).balance + ((run initial ops).dispensed : Int) = 500 := by
  exact ⟨(good_run ops initial good_initial).2.1, (good_run ops initial good_initial).2.2⟩
