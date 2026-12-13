/-!
# Example 107: Hotel Room Booking

A hotel with rooms and reservations given as half-open date intervals
[start, stop). The state holds the current day, the next reservation id, the
reservations, and the ids of guests who have checked in. Operations are
`book` (room start stop), `cancel`, `checkIn`, `checkOut` and `nextDay` (move
the calendar one day forward, which the check-in rule depends on). A rejected
operation returns `none` and the hotel keeps its previous state, as `runOps`
does when it folds the operations over the first day.

To be proven: in any state reached by a sequence of operations, two different
reservations of the same room never overlap; a successful check-in only
concerns a reservation whose start date is the current day; a successful
cancellation removes exactly the cancelled reservation; and after a
cancellation, the exact room and interval of the cancelled reservation can be
booked again.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- A reservation of one room for the half-open date interval [start, stop). -/
structure Reservation where
  id : Nat
  room : Nat
  start : Nat
  stop : Nat

/-- The hotel: the current day, the next reservation id to hand out, the
reservations, and the ids of the reservations whose guests have checked in. -/
structure Hotel where
  today : Nat
  nextId : Nat
  reservations : List Reservation
  checkedIn : List Nat

/-- Operations on the hotel: booking a room for an interval, cancelling a
reservation, checking a guest in or out, and moving the calendar one day
forward. -/
inductive Op where
  | book (room start stop : Nat)
  | cancel (id : Nat)
  | checkIn (id : Nat)
  | checkOut (id : Nat)
  | nextDay

/-- The hotel on the first day, with no reservations and nobody checked in. -/
def initHotel : Hotel :=
  { today := 0, nextId := 1, reservations := [], checkedIn := [] }

/-- Apply one operation. The result is `none` when the operation is rejected. -/
def step (h : Hotel) : Op → Option Hotel
  | .book room start stop =>
    if start < stop ∧ ∀ r ∈ h.reservations, r.room ≠ room ∨ r.stop ≤ start ∨ stop ≤ r.start then
      some { h with
        nextId := h.nextId + 1,
        reservations := h.reservations ++ [⟨h.nextId, room, start, stop⟩] }
    else none
  | .cancel id =>
    if (∃ r ∈ h.reservations, r.id = id) ∧ id ∉ h.checkedIn then
      some { h with reservations := h.reservations.filter (fun r => r.id != id) }
    else none
  | .checkIn id =>
    if (∃ r ∈ h.reservations, r.id = id ∧ r.start = h.today) ∧ id ∉ h.checkedIn then
      some { h with checkedIn := id :: h.checkedIn }
    else none
  | .checkOut id =>
    if id ∈ h.checkedIn then
      some { h with
        reservations := h.reservations.filter (fun r => r.id != id),
        checkedIn := h.checkedIn.filter (fun x => x != id) }
    else none
  | .nextDay => some { h with today := h.today + 1 }

/-- Apply one operation, leaving the hotel unchanged when it is rejected. -/
def applyOp (h : Hotel) (op : Op) : Hotel :=
  (step h op).getD h

/-- The state reached from the first day by applying the operations in order. -/
def runOps (ops : List Op) : Hotel :=
  ops.foldl applyOp initHotel

/-- Two reservations with different ids for the same room never overlap in any
reachable state. -/
theorem reservations_never_overlap (ops : List Op) :
    ∀ r ∈ (runOps ops).reservations, ∀ s ∈ (runOps ops).reservations,
      r.id ≠ s.id → r.room = s.room → r.stop ≤ s.start ∨ s.stop ≤ r.start := by
  sorry

/-- A check-in succeeds only for a reservation of this hotel whose start date is
the current day. -/
theorem check_in_requires_start_today (h h' : Hotel) (id : Nat)
    (hs : step h (.checkIn id) = some h') :
    ∃ r ∈ h.reservations, r.id = id ∧ r.start = h.today := by
  sorry

/-- A successful cancellation removes exactly the cancelled reservation and keeps
all the others. -/
theorem cancel_removes_exactly (h h' : Hotel) (id : Nat)
    (hs : step h (.cancel id) = some h') :
    ∀ r, r ∈ h'.reservations ↔ (r ∈ h.reservations ∧ r.id ≠ id) := by
  sorry

/-- After a reservation is cancelled, its exact room and interval can be booked
again. -/
theorem cancelled_interval_is_bookable (ops : List Op) (r : Reservation)
    (hr : r ∈ (runOps ops).reservations) (h' : Hotel)
    (hs : step (runOps ops) (.cancel r.id) = some h') :
    ∃ h'', step h' (.book r.room r.start r.stop) = some h'' := by
  sorry
