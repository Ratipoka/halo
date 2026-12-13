/-!
  Example 126: Event Ticket Sales

  An event with a fixed number of numbered seats, 0, 1, ..., numSeats - 1.
  Users buy seats and may refund them. Each user may hold at most `limit`
  tickets at the same time. A seat is sold to at most one user at a time. Users
  can refund one of their own tickets only before the day of the event, and the
  day advances with the `nextDay` operation. Operations that are not allowed are
  rejected and leave the state unchanged.

  The sales start on day 0, with an event on day 3, and a limit of 2 tickets per
  user.

  To be proven:
  * a seat that is already sold cannot be bought again;
  * the number of sold seats plus the number of free seats is the total number
    of seats, for every sequence of operations;
  * no user ever holds more tickets than the limit;
  * a refund is only accepted before the day of the event.
-/

/-- The number of seats; the seats are numbered 0, 1, ..., numSeats - 1. -/
def numSeats : Nat := 6

/-- The state of ticket sales for one event. -/
structure Sales where
  /-- The user who holds the ticket for each seat, none if the seat is free. -/
  seats : Nat → Option Nat
  /-- The maximum number of tickets one user may hold at the same time. -/
  limit : Nat
  /-- The current day. -/
  today : Nat
  /-- The day of the event. -/
  eventDate : Nat

/-- The operations on the sales: a user buys a seat, a user refunds a seat, or the day advances. -/
inductive SalesOp where
  /-- The user buys the given seat. -/
  | buy (user seat : Nat)
  /-- The user refunds the given seat, which must be held by that user. -/
  | refund (user seat : Nat)
  /-- The day advances by one. -/
  | nextDay
  deriving Repr

/-- The sales before any ticket is sold: day 0, event on day 3, limit of 2 tickets per user. -/
def initSales : Sales :=
  { seats := fun _ => none, limit := 2, today := 0, eventDate := 3 }

/-- The number of seats among the first `n` seats whose holder is user `u`. -/
def countOwned (seats : Nat → Option Nat) (u : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countOwned seats u n + (if seats n = some u then 1 else 0)

/-- The number of seats among the first `n` seats that are not free. -/
def countBusy (seats : Nat → Option Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countBusy seats n + (if seats n ≠ none then 1 else 0)

/-- The number of seats among the first `n` seats that are free. -/
def countFree (seats : Nat → Option Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countFree seats n + (if seats n = none then 1 else 0)

/-- Replace the holder of seat `c` by `v`, leaving the other seats unchanged. -/
def setSeat (f : Nat → Option Nat) (c : Nat) (v : Option Nat) : Nat → Option Nat :=
  fun i => if i = c then v else f i

/-- Apply one operation to the sales. Operations that are not allowed are rejected and leave the state unchanged. -/
def applyOp (s : Sales) : SalesOp → Sales
  | .buy u seat =>
    if seat < numSeats ∧ s.seats seat = none ∧ countOwned s.seats u numSeats < s.limit then
      { s with seats := setSeat s.seats seat (some u) }
    else s
  | .refund u seat =>
    if seat < numSeats ∧ s.seats seat = some u ∧ s.today < s.eventDate then
      { s with seats := setSeat s.seats seat none }
    else s
  | .nextDay => { s with today := s.today + 1 }

/-- Run a list of operations, in order, starting from the initial sales. -/
def runSales (ops : List SalesOp) : Sales := ops.foldl applyOp initSales

/-- A seat that is already held by someone cannot be bought again: the attempt leaves the sales unchanged. -/
theorem sold_seat_not_resold (s : Sales) (u seat : Nat) (h : s.seats seat ≠ none) :
    applyOp s (.buy u seat) = s := by
  sorry

/-- After any sequence of operations, the number of busy seats plus the number of free seats is the total number of seats. -/
theorem busy_plus_free_is_total (ops : List SalesOp) :
    countBusy (runSales ops).seats numSeats + countFree (runSales ops).seats numSeats = numSeats := by
  sorry

/-- After any sequence of operations, no user holds more seats than the limit. -/
theorem user_within_limit (ops : List SalesOp) (u : Nat) :
    countOwned (runSales ops).seats u numSeats ≤ (runSales ops).limit := by
  sorry

/-- A refund that changes the sales is only possible before the day of the event. -/
theorem refund_only_before_event (s : Sales) (u seat : Nat)
    (h : applyOp s (.refund u seat) ≠ s) : s.today < s.eventDate := by
  sorry
