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

/-- Helper: two holder functions that agree on the first `n` seats give the same count for a user. -/
theorem countOwned_congr (f g : Nat → Option Nat) (u n : Nat) (h : ∀ i, i < n → f i = g i) :
    countOwned f u n = countOwned g u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countOwned]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Helper: replacing the holder of one seat changes the count of a user by the difference of the two contributions. -/
theorem count_setSeat (f : Nat → Option Nat) (c : Nat) (v : Option Nat) (u n : Nat) (hc : c < n) :
    countOwned (setSeat f c v) u n + (if f c = some u then 1 else 0)
      = countOwned f u n + (if v = some u then 1 else 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [countOwned]
    by_cases hcn : c = n
    · rw [← hcn]
      have hcong : countOwned (setSeat f c v) u c = countOwned f u c :=
        countOwned_congr _ _ _ _ (fun i hi => by
          have hne : i ≠ c := by omega
          simp [setSeat, hne])
      have e1 : setSeat f c v c = v := by simp [setSeat]
      rw [hcong, e1]
      by_cases h1 : f c = some u <;> by_cases h2 : v = some u <;> simp [h1, h2] <;> omega
    · have hlt : c < n := by omega
      have ih' := ih hlt
      have e2 : setSeat f c v n = f n := by simp [setSeat, Ne.symm hcn]
      rw [e2]
      by_cases h1 : f c = some u <;> by_cases h2 : v = some u <;> by_cases h3 : f n = some u <;>
        simp [h1, h2, h3] at ih' ⊢ <;> omega

/-- Helper: a user with no seats has count zero. -/
theorem countOwned_empty (u n : Nat) : countOwned (fun _ => none) u n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countOwned, ih]
    simp

/-- Helper: busy seats and free seats together make up all the seats. -/
theorem busy_free_sum (f : Nat → Option Nat) (n : Nat) : countBusy f n + countFree f n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countBusy, countFree]
    by_cases h : f n = none <;> simp [h] <;> omega

/-- Helper invariant: no user holds more seats than the limit. -/
def SalesInv (s : Sales) : Prop :=
  ∀ u, countOwned s.seats u numSeats ≤ s.limit

/-- Helper: the initial sales satisfy the invariant. -/
theorem init_inv : SalesInv initSales := by
  intro u
  unfold initSales
  rw [countOwned_empty]
  exact Nat.zero_le _

/-- Helper: one operation preserves the invariant. -/
theorem applyOp_inv (s : Sales) (op : SalesOp) (h : SalesInv s) : SalesInv (applyOp s op) := by
  unfold SalesInv at *
  intro v
  cases op with
  | buy u seat =>
    by_cases hg : seat < numSeats ∧ s.seats seat = none ∧ countOwned s.seats u numSeats < s.limit
    · obtain ⟨h1, h2, h3⟩ := hg
      have hnew : applyOp s (.buy u seat) = { s with seats := setSeat s.seats seat (some u) } := by
        simp [applyOp, h1, h2, h3]
      rw [hnew]
      show countOwned (setSeat s.seats seat (some u)) v numSeats ≤ s.limit
      have hc := count_setSeat s.seats seat (some u) v numSeats h1
      rw [h2] at hc
      by_cases hv : u = v
      · subst hv
        simp only [reduceCtorEq, ↓reduceIte] at hc
        omega
      · simp [hv] at hc
        have := h v
        omega
    · have hnew : applyOp s (.buy u seat) = s := by
        simp [applyOp, hg]
      rw [hnew]
      exact h v
  | refund u seat =>
    by_cases hg : seat < numSeats ∧ s.seats seat = some u ∧ s.today < s.eventDate
    · have h1 := hg.1
      have hnew : applyOp s (.refund u seat) = { s with seats := setSeat s.seats seat none } := by
        simp [applyOp, hg]
      rw [hnew]
      show countOwned (setSeat s.seats seat none) v numSeats ≤ s.limit
      have hc := count_setSeat s.seats seat none v numSeats h1
      have := h v
      simp only [reduceCtorEq, ↓reduceIte] at hc
      omega
    · have hnew : applyOp s (.refund u seat) = s := by
        simp [applyOp, hg]
      rw [hnew]
      exact h v
  | nextDay =>
    simp only [applyOp]
    exact h v

/-- Helper: every run keeps the invariant. -/
theorem foldl_inv (ops : List SalesOp) (s : Sales) (h : SalesInv s) :
    SalesInv (ops.foldl applyOp s) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih => exact ih _ (applyOp_inv s op h)

/-- A seat that is already held by someone cannot be bought again: the attempt leaves the sales unchanged. -/
theorem sold_seat_not_resold (s : Sales) (u seat : Nat) (h : s.seats seat ≠ none) :
    applyOp s (.buy u seat) = s := by
  have hg : ¬ (seat < numSeats ∧ s.seats seat = none ∧ countOwned s.seats u numSeats < s.limit) :=
    fun hh => h hh.2.1
  simp [applyOp, hg]

/-- After any sequence of operations, the number of busy seats plus the number of free seats is the total number of seats. -/
theorem busy_plus_free_is_total (ops : List SalesOp) :
    countBusy (runSales ops).seats numSeats + countFree (runSales ops).seats numSeats = numSeats := by
  exact busy_free_sum _ numSeats

/-- After any sequence of operations, no user holds more seats than the limit. -/
theorem user_within_limit (ops : List SalesOp) (u : Nat) :
    countOwned (runSales ops).seats u numSeats ≤ (runSales ops).limit := by
  have hI : SalesInv (runSales ops) := foldl_inv ops initSales init_inv
  exact hI u

/-- A refund that changes the sales is only possible before the day of the event. -/
theorem refund_only_before_event (s : Sales) (u seat : Nat)
    (h : applyOp s (.refund u seat) ≠ s) : s.today < s.eventDate := by
  by_cases hc : s.today < s.eventDate
  · exact hc
  · exfalso
    apply h
    have hg : ¬ (seat < numSeats ∧ s.seats seat = some u ∧ s.today < s.eventDate) :=
      fun hh => hc hh.2.2
    simp [applyOp, hg]
