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

/-- Money is dispensed only in the authenticated mode: any operation that changes the
total dispensed starts from an authenticated session. -/
theorem dispense_only_when_authenticated (s : State) (o : Op)
    (h : (step s o).dispensed ≠ s.dispensed) :
    s.mode = .authenticated := by
  sorry

/-- Once a card is blocked, no sequence of operations that follows can authenticate the
session: starting from the initial ATM, after any operations that block the card, any
further operations leave the session out of the authenticated mode. -/
theorem blocked_card_never_authenticated (ops1 ops2 : List Op)
    (h : (run initial ops1).blocked = true) :
    (run initial (ops1 ++ ops2)).mode ≠ .authenticated := by
  sorry

/-- The cash in the machine never goes below zero, for any sequence of operations applied
to the initial ATM. -/
theorem cash_nonnegative (ops : List Op) : 0 ≤ (run initial ops).cash := by
  sorry

/-- The cash in the machine plus the total dispensed is the initial cash, and the account
balance plus the total dispensed is the initial balance, for any sequence of operations
applied to the initial ATM. -/
theorem dispensed_accounting (ops : List Op) :
    (run initial ops).cash + ((run initial ops).dispensed : Int) = 1000
      ∧ (run initial ops).balance + ((run initial ops).dispensed : Int) = 500 := by
  sorry
