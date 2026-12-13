/-
  Example 107: Hotel Room Booking (proofs)

  Same definitions and theorem statements as the statements file, now with
  complete proofs. The invariant `HotelInv` collects what every reachable hotel
  state satisfies; it is proved preserved by each operation, and then by any
  sequence of operations.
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

/-- Invariant of reachable hotel states: every reservation is non-empty, its id
was already handed out, and two different reservations for the same room never
overlap in time. -/
def HotelInv (h : Hotel) : Prop :=
  (∀ r ∈ h.reservations, r.start < r.stop) ∧
  (∀ r ∈ h.reservations, r.id < h.nextId) ∧
  (∀ r ∈ h.reservations, ∀ s ∈ h.reservations, r.id ≠ s.id →
      r.room ≠ s.room ∨ r.stop ≤ s.start ∨ s.stop ≤ r.start)

/-- The initial hotel satisfies the invariant. -/
theorem hotelInv_init : HotelInv initHotel := by
  simp [HotelInv, initHotel]

/-- Overlap-freedom is symmetric in the two reservations. -/
theorem free_symm (a b : Reservation)
    (h : a.room ≠ b.room ∨ a.stop ≤ b.start ∨ b.stop ≤ a.start) :
    b.room ≠ a.room ∨ b.stop ≤ a.start ∨ a.stop ≤ b.start := by
  omega

/-- A single step preserves the invariant. -/
theorem hotelInv_step (h h' : Hotel) (op : Op) (hI : HotelInv h) (hs : step h op = some h') :
    HotelInv h' := by
  obtain ⟨hA, hB, hC⟩ := hI
  cases op with
  | book room start stop =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      cases hs
      obtain ⟨hlt, hfree⟩ := hc
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hA r hr
        · exact hlt
      · intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact Nat.lt_trans (hB r hr) (Nat.lt_succ_self _)
        · exact Nat.lt_succ_self _
      · intro r hr s hs' hid
        simp only [List.mem_append, List.mem_singleton] at hr hs'
        rcases hr with hr | rfl <;> rcases hs' with hs' | rfl
        · exact hC r hr s hs' hid
        · exact hfree r hr
        · have hfs := hfree s hs'
          show room ≠ s.room ∨ stop ≤ s.start ∨ s.stop ≤ start
          omega
        · exact absurd rfl hid
    · cases hs
  | cancel id =>
    simp only [step] at hs
    split at hs
    · cases hs
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        exact hA r (List.mem_filter.1 hr).1
      · intro r hr
        exact hB r (List.mem_filter.1 hr).1
      · intro r hr s hs' hid
        exact hC r (List.mem_filter.1 hr).1 s (List.mem_filter.1 hs').1 hid
    · cases hs
  | checkIn id =>
    simp only [step] at hs
    split at hs
    · cases hs
      exact ⟨hA, hB, hC⟩
    · cases hs
  | checkOut id =>
    simp only [step] at hs
    split at hs
    · cases hs
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        exact hA r (List.mem_filter.1 hr).1
      · intro r hr
        exact hB r (List.mem_filter.1 hr).1
      · intro r hr s hs' hid
        exact hC r (List.mem_filter.1 hr).1 s (List.mem_filter.1 hs').1 hid
    · cases hs
  | nextDay =>
    simp only [step] at hs
    cases hs
    exact ⟨hA, hB, hC⟩

/-- Applying one operation preserves the invariant, whether or not it is rejected. -/
theorem hotelInv_applyOp (h : Hotel) (op : Op) (hI : HotelInv h) : HotelInv (applyOp h op) := by
  unfold applyOp
  cases hs : step h op with
  | none => simpa using hI
  | some h' =>
    simp only [Option.getD_some]
    exact hotelInv_step h h' op hI hs

/-- Any sequence of operations, started from a state satisfying the invariant,
ends in a state satisfying the invariant. -/
theorem hotelInv_foldl (ops : List Op) (h : Hotel) (hI : HotelInv h) :
    HotelInv (ops.foldl applyOp h) := by
  induction ops generalizing h with
  | nil => exact hI
  | cons op ops ih => exact ih _ (hotelInv_applyOp h op hI)

/-- Two reservations with different ids for the same room never overlap in any
reachable state. -/
theorem reservations_never_overlap (ops : List Op) :
    ∀ r ∈ (runOps ops).reservations, ∀ s ∈ (runOps ops).reservations,
      r.id ≠ s.id → r.room = s.room → r.stop ≤ s.start ∨ s.stop ≤ r.start := by
  intro r hr s hs hid hroom
  have hI : HotelInv (runOps ops) := hotelInv_foldl ops initHotel hotelInv_init
  have hC := hI.2.2 r hr s hs hid
  omega

/-- A check-in succeeds only for a reservation of this hotel whose start date is
the current day. -/
theorem check_in_requires_start_today (h h' : Hotel) (id : Nat)
    (hs : step h (.checkIn id) = some h') :
    ∃ r ∈ h.reservations, r.id = id ∧ r.start = h.today := by
  simp only [step] at hs
  split at hs
  · rename_i hc
    obtain ⟨⟨r, hr, hid, hday⟩, _⟩ := hc
    exact ⟨r, hr, hid, hday⟩
  · cases hs

/-- A successful cancellation removes exactly the cancelled reservation and keeps
all the others. -/
theorem cancel_removes_exactly (h h' : Hotel) (id : Nat)
    (hs : step h (.cancel id) = some h') :
    ∀ r, r ∈ h'.reservations ↔ (r ∈ h.reservations ∧ r.id ≠ id) := by
  simp only [step] at hs
  split at hs
  · cases hs
    intro r
    simp [List.mem_filter]
  · cases hs

/-- After a reservation is cancelled, its exact room and interval can be booked
again. -/
theorem cancelled_interval_is_bookable (ops : List Op) (r : Reservation)
    (hr : r ∈ (runOps ops).reservations) (h' : Hotel)
    (hs : step (runOps ops) (.cancel r.id) = some h') :
    ∃ h'', step h' (.book r.room r.start r.stop) = some h'' := by
  have hI : HotelInv (runOps ops) := hotelInv_foldl ops initHotel hotelInv_init
  obtain ⟨hA, _, hC⟩ := hI
  have hlt := hA r hr
  have hcancel := cancel_removes_exactly _ _ _ hs
  have hfree : ∀ s ∈ h'.reservations,
      s.room ≠ r.room ∨ s.stop ≤ r.start ∨ r.stop ≤ s.start := by
    intro s hsm
    have hsm' := (hcancel s).1 hsm
    have hne : r.id ≠ s.id := fun e => hsm'.2 e.symm
    have := hC r hr s hsm'.1 hne
    omega
  refine ⟨{ h' with
    nextId := h'.nextId + 1,
    reservations := h'.reservations ++ [⟨h'.nextId, r.room, r.start, r.stop⟩] }, ?_⟩
  simp only [step]
  split
  · rfl
  · rename_i hn
    exact absurd ⟨hlt, hfree⟩ hn
