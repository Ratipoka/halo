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

/-- Removing the tickets of car `c` leaves, for every other car, the same number of
tickets; the removed car holds none. -/
theorem ticketCount_filter (ts : List (Nat × Nat)) (c d : Nat) :
    ticketCount (ts.filter (fun x => x.1 != c)) d = if d = c then 0 else ticketCount ts d := by
  induction ts with
  | nil =>
    by_cases hdc : d = c <;> simp [ticketCount, hdc]
  | cons x xs ih =>
    by_cases hx : x.1 = c
    · have hfilt : (x :: xs).filter (fun y => y.1 != c) = xs.filter (fun y => y.1 != c) := by
        simp [hx]
      rw [hfilt, ih]
      by_cases hdc : d = c
      · simp [hdc]
      · have hxd : x.1 ≠ d := fun h' => hdc (by rw [← h']; exact hx)
        simp [ticketCount, hdc, hxd]
    · have hfilt : (x :: xs).filter (fun y => y.1 != c) = x :: xs.filter (fun y => y.1 != c) := by
        simp [hx]
      rw [hfilt]
      simp only [ticketCount]
      rw [ih]
      by_cases hdc : d = c
      · simp [hdc, hx]
      · simp [hdc]

/-- Invariant of the lot: the cars inside are distinct, there are at most `capacity` of
them, and each car holds exactly one ticket if it is inside and none otherwise. -/
def Good (s : State) : Prop :=
  s.parked.Nodup ∧ s.parked.length ≤ capacity ∧
    ∀ c, ticketCount s.tickets c = if c ∈ s.parked then 1 else 0

/-- The empty lot satisfies the invariant. -/
theorem good_initial : Good initial := by
  refine ⟨List.nodup_nil, ?_, ?_⟩
  · simp [initial, capacity]
  · intro c
    simp [initial, ticketCount]

/-- Every single operation preserves the invariant. -/
theorem good_step (s : State) (o : Op) (h : Good s) : Good (step s o) := by
  obtain ⟨hN, hL, hT⟩ := h
  cases o with
  | enter c =>
    by_cases hc : c ∉ s.parked ∧ s.parked.length < capacity
    · obtain ⟨hnot, hlt⟩ := hc
      have hs : step s (.enter c) = { parked := c :: s.parked, tickets := (c, s.nextTicket) :: s.tickets, nextTicket := s.nextTicket + 1 } := by
        simp only [step]
        rw [ite_eq_left ⟨hnot, hlt⟩]
      rw [hs]
      refine ⟨?_, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨hnot, hN⟩
      · show (c :: s.parked).length ≤ capacity
        simp only [List.length_cons]
        omega
      · intro d
        have h0 : ticketCount s.tickets c = 0 := by
          rw [hT c, ite_eq_right hnot]
        show ticketCount ((c, s.nextTicket) :: s.tickets) d = if d ∈ c :: s.parked then 1 else 0
        simp only [ticketCount]
        by_cases hdc : d = c
        · subst hdc
          simp [h0]
        · simp [hdc, hT d, Ne.symm hdc]
    · have hs : step s (.enter c) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
      exact ⟨hN, hL, hT⟩
  | leave c =>
    by_cases hc : c ∈ s.parked
    · have hs : step s (.leave c) = { s with parked := s.parked.filter (fun x => x != c), tickets := s.tickets.filter (fun x => x.1 != c) } := by
        simp only [step]
        rw [ite_eq_left hc]
      rw [hs]
      refine ⟨?_, ?_, ?_⟩
      · exact hN.filter _
      · show (s.parked.filter (fun x => x != c)).length ≤ capacity
        exact Nat.le_trans (List.length_filter_le _ _) hL
      · intro d
        show ticketCount (s.tickets.filter (fun x => x.1 != c)) d
          = if d ∈ s.parked.filter (fun x => x != c) then 1 else 0
        rw [ticketCount_filter, hT d]
        by_cases hdc : d = c
        · simp [hdc, List.mem_filter]
        · simp [hdc, List.mem_filter]
    · have hs : step s (.leave c) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
      exact ⟨hN, hL, hT⟩

/-- The invariant holds after any sequence of operations, starting from a lot that
satisfies it. -/
theorem good_run (ops : List Op) : ∀ s : State, Good s → Good (run s ops) := by
  induction ops with
  | nil =>
    intro s h
    exact h
  | cons o os ih =>
    intro s h
    exact ih (step s o) (good_step s o h)

/-- The number of parked cars never exceeds the capacity of the lot, for any sequence of
operations applied to the empty lot. -/
theorem parked_within_capacity (ops : List Op) :
    (run initial ops).parked.length ≤ capacity := by
  exact (good_run ops initial good_initial).2.1

/-- Every parked car holds exactly one valid ticket, for any sequence of operations applied
to the empty lot. -/
theorem parked_car_has_one_ticket (ops : List Op) (c : Nat)
    (h : c ∈ (run initial ops).parked) :
    ticketCount (run initial ops).tickets c = 1 := by
  have hT := (good_run ops initial good_initial).2.2 c
  rw [ite_eq_left h] at hT
  exact hT

/-- A car that is not inside cannot leave: the lot is unchanged. -/
theorem absent_car_cannot_leave (s : State) (c : Nat) (h : c ∉ s.parked) :
    step s (.leave c) = s := by
  simp [step, h]

/-- A car that is already inside cannot enter again: the lot is unchanged. -/
theorem present_car_cannot_enter (s : State) (c : Nat) (h : c ∈ s.parked) :
    step s (.enter c) = s := by
  simp [step, h]
