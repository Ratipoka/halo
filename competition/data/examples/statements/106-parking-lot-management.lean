/-!
# Parking lot management

A parking lot has a fixed capacity of `capacity` (here `3`) places. Cars are identified by
numbers. When a car enters it receives a ticket, numbered in order of issue. When it
leaves, the car is removed from the lot and its ticket is no longer valid.

The state records the cars currently inside (without repetition), the valid tickets as
pairs `(car, ticket number)`, and the number of the next ticket to issue.

Operations:
* `enter c`: car `c` enters. It is refused if the car is already inside or if the lot is
  full. Otherwise the car is parked and given a new ticket.
* `leave c`: car `c` leaves. It is refused if the car is not inside. Otherwise the car is
  removed and its tickets are invalidated.

A refused operation leaves the state unchanged.

To prove, for every sequence of operations applied to the empty lot:
* the number of parked cars never exceeds the capacity;
* every parked car has exactly one valid ticket;
* a car that is not inside cannot leave;
* a car that is already inside cannot enter again.
-/

/-- The number of parking places in the lot. -/
def capacity : Nat := 3

/-- Operations on the lot: a car entering, or a car leaving. -/
inductive Op where
  | enter (c : Nat)
  | leave (c : Nat)

/-- State of the lot: the cars inside, the valid tickets as `(car, ticket number)`
pairs, and the number of the next ticket to issue. -/
structure State where
  parked : List Nat
  tickets : List (Nat × Nat)
  nextTicket : Nat

/-- The empty parking lot, before any car has entered. -/
def initial : State where
  parked := []
  tickets := []
  nextTicket := 0

/-- The number of valid tickets held by car `c`. -/
def ticketCount : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | x :: rest, c => (if x.1 = c then 1 else 0) + ticketCount rest c

/-- Effect of one operation on the lot. -/
def step (s : State) : Op → State
  | .enter c =>
    if c ∉ s.parked ∧ s.parked.length < capacity then
      { parked := c :: s.parked
        tickets := (c, s.nextTicket) :: s.tickets
        nextTicket := s.nextTicket + 1 }
    else
      s
  | .leave c =>
    if c ∈ s.parked then
      { s with
        parked := s.parked.filter (fun x => x != c)
        tickets := s.tickets.filter (fun x => x.1 != c) }
    else
      s

/-- The state reached from `s` after applying the operations in order. -/
def run (s : State) : List Op → State
  | [] => s
  | o :: os => run (step s o) os

/-- The number of parked cars never exceeds the capacity of the lot, for any sequence of
operations applied to the empty lot. -/
theorem parked_within_capacity (ops : List Op) :
    (run initial ops).parked.length ≤ capacity := by
  sorry

/-- Every parked car holds exactly one valid ticket, for any sequence of operations applied
to the empty lot. -/
theorem parked_car_has_one_ticket (ops : List Op) (c : Nat)
    (h : c ∈ (run initial ops).parked) :
    ticketCount (run initial ops).tickets c = 1 := by
  sorry

/-- A car that is not inside cannot leave: the lot is unchanged. -/
theorem absent_car_cannot_leave (s : State) (c : Nat) (h : c ∉ s.parked) :
    step s (.leave c) = s := by
  sorry

/-- A car that is already inside cannot enter again: the lot is unchanged. -/
theorem present_car_cannot_enter (s : State) (c : Nat) (h : c ∈ s.parked) :
    step s (.enter c) = s := by
  sorry
