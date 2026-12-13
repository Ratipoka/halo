/-!
# Elevator controller

An elevator serves the floors `0` to `maxFloor` (here `5`). Its state records the
current floor, whether the doors are open or closed, its direction of travel, and the
queue of pending floor requests in order of arrival. A request for a floor that is
already pending is ignored, so each floor appears at most once in the queue.

Operations:
* `request f`: a passenger presses the button of floor `f`. It is accepted when `f` is
  a valid floor and is not already pending; it joins the end of the queue.
* `tick`: one unit of time passes. The elevator performs exactly one of these actions:
  - if the doors are open, they close;
  - otherwise, if no request is pending, the elevator stays idle;
  - otherwise, if it is at the floor of the oldest pending request, the doors open
    and that request is served (removed from the queue);
  - otherwise it moves one floor towards the floor of the oldest pending request.

To prove:
* the elevator never moves during a tick in which the doors are open;
* the doors only open when the elevator is stopped (idle, at a floor, not moving);
* from the initial elevator, for every sequence of operations, the floor stays between
  `0` and `maxFloor`;
* every pending request is eventually served: after finitely many ticks it is no
  longer in the queue.
-/

/-- The highest floor served by the elevator. The lowest floor is `0`. -/
def maxFloor : Nat := 5

/-- The state of the elevator doors. -/
inductive Door where
  | opened
  | closed
  deriving DecidableEq

/-- The direction of travel of the elevator. -/
inductive Dir where
  | up
  | down
  | idle
  deriving DecidableEq

/-- Operations on the elevator: a passenger's floor request, or one tick of time. -/
inductive Op where
  | request (f : Nat)
  | tick

/-- Complete state of the elevator: current floor, doors, direction and the queue of
pending requests (oldest first). -/
structure State where
  floor : Nat
  door : Door
  dir : Dir
  queue : List Nat

/-- The elevator at start: on floor `0`, doors closed, idle, no pending request. -/
def initial : State where
  floor := 0
  door := .closed
  dir := .idle
  queue := []

/-- Effect of one operation on the elevator. -/
def step (s : State) : Op → State
  | .request f =>
    if f ≤ maxFloor ∧ f ∉ s.queue then
      { s with queue := s.queue ++ [f] }
    else
      s
  | .tick =>
    match s.door with
    | .opened => { s with door := .closed }
    | .closed =>
      match s.queue with
      | [] => { s with dir := .idle }
      | h :: rest =>
        if s.floor = h then
          { s with door := .opened, dir := .idle, queue := rest }
        else if s.floor < h then
          { s with floor := s.floor + 1, dir := .up }
        else
          { s with floor := s.floor - 1, dir := .down }

/-- The state reached from `s` after applying the operations in order. -/
def run (s : State) : List Op → State
  | [] => s
  | o :: os => run (step s o) os

/-- Invariant of the elevator: the floor is a valid floor and every pending request is
for a valid floor. -/
def Good (s : State) : Prop :=
  s.floor ≤ maxFloor ∧ ∀ x ∈ s.queue, x ≤ maxFloor

/-- The initial elevator satisfies the invariant. -/
theorem good_initial : Good initial := by
  unfold Good
  simp [initial, maxFloor]

/-- Every single operation preserves the invariant. -/
theorem good_step (s : State) (o : Op) (h : Good s) : Good (step s o) := by
  obtain ⟨hf, hq⟩ := h
  cases o with
  | request f =>
    by_cases hc : f ≤ maxFloor ∧ f ∉ s.queue
    · have hs : step s (.request f) = { s with queue := s.queue ++ [f] } := by
        simp [step, hc]
      rw [hs]
      refine ⟨hf, ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact hq x hx
      · rw [hx]
        exact hc.1
    · have hs : step s (.request f) = s := by
        simp [step, hc]
      rw [hs]
      exact ⟨hf, hq⟩
  | tick =>
    cases hdr : s.door with
    | opened =>
      have hs : step s .tick = { s with door := .closed } := by
        simp [step, hdr]
      rw [hs]
      exact ⟨hf, hq⟩
    | closed =>
      cases hqs : s.queue with
      | nil =>
        have hs : step s .tick = { s with dir := .idle } := by
          simp [step, hdr, hqs]
        rw [hs]
        exact ⟨hf, hq⟩
      | cons h rest =>
        have hh : h ≤ maxFloor := hq h (by rw [hqs]; simp)
        have hr : ∀ x ∈ rest, x ≤ maxFloor :=
          fun x hx => hq x (by rw [hqs]; exact List.mem_cons_of_mem _ hx)
        by_cases hfl : s.floor = h
        · have hs : step s .tick = { s with door := .opened, dir := .idle, queue := rest } := by
            simp [step, hdr, hqs, hfl]
          rw [hs]
          exact ⟨hf, hr⟩
        · by_cases hlt : s.floor < h
          · have hs : step s .tick = { s with floor := s.floor + 1, dir := .up } := by
              simp [step, hdr, hqs, hfl, hlt]
            rw [hs]
            exact ⟨by show s.floor + 1 ≤ maxFloor; omega, hq⟩
          · have hs : step s .tick = { s with floor := s.floor - 1, dir := .down } := by
              simp [step, hdr, hqs, hfl, hlt]
            rw [hs]
            exact ⟨by show s.floor - 1 ≤ maxFloor; omega, hq⟩

/-- The invariant holds after any sequence of operations, starting from a state that
satisfies it. -/
theorem good_run (ops : List Op) : ∀ s : State, Good s → Good (run s ops) := by
  induction ops with
  | nil =>
    intro s h
    exact h
  | cons o os ih =>
    intro s h
    exact ih (step s o) (good_step s o h)

/-- Running `a + b` ticks is the same as running `a` ticks and then `b` ticks. -/
theorem run_add (s : State) (a b : Nat) :
    run s (List.replicate (a + b) Op.tick) = run (run s (List.replicate a Op.tick)) (List.replicate b Op.tick) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, List.replicate_succ, List.replicate_succ]
    simp only [run]
    exact ih (step s .tick)

/-- Distance from the current floor to the floor `h`, plus one if the doors are open. -/
def distTo (s : State) (h : Nat) : Nat :=
  (s.floor - h) + (h - s.floor) + (match s.door with | .opened => 1 | .closed => 0)

/-- If the head of the queue is `h`, then after finitely many ticks the head is removed. -/
theorem pop_aux (h : Nat) (rest : List Nat) : ∀ n : Nat, ∀ s : State,
    s.queue = h :: rest → distTo s h ≤ n → ∃ k, (run s (List.replicate k Op.tick)).queue = rest := by
  intro n
  induction n with
  | zero =>
    intro s hq hd
    have hfl : s.floor = h := by
      unfold distTo at hd
      omega
    have hdr : s.door = .closed := by
      unfold distTo at hd
      cases hd' : s.door <;> simp_all
    refine ⟨0 + 1, ?_⟩
    simp [run, step, hq, hdr, hfl]
  | succ n ih =>
    intro s hq hd
    cases hdr : s.door with
    | opened =>
      have hs : step s .tick = { s with door := .closed } := by
        simp [step, hdr]
      have hq' : (step s .tick).queue = h :: rest := by
        rw [hs]
        exact hq
      have hd' : distTo (step s .tick) h ≤ n := by
        rw [hs]
        unfold distTo at hd ⊢
        simp only [hdr] at hd ⊢
        omega
      obtain ⟨k, hk⟩ := ih (step s .tick) hq' hd'
      exact ⟨k + 1, by rw [List.replicate_succ]; exact hk⟩
    | closed =>
      by_cases hfl : s.floor = h
      · refine ⟨0 + 1, ?_⟩
        simp [run, step, hq, hdr, hfl]
      · by_cases hlt : s.floor < h
        · have hs : step s .tick = { s with floor := s.floor + 1, dir := .up } := by
            simp [step, hq, hdr, hfl, hlt]
          have hq' : (step s .tick).queue = h :: rest := by
            rw [hs]
            exact hq
          have hd' : distTo (step s .tick) h ≤ n := by
            rw [hs]
            unfold distTo at hd ⊢
            simp only [hdr] at hd ⊢
            omega
          obtain ⟨k, hk⟩ := ih (step s .tick) hq' hd'
          exact ⟨k + 1, by rw [List.replicate_succ]; exact hk⟩
        · have hs : step s .tick = { s with floor := s.floor - 1, dir := .down } := by
            simp [step, hq, hdr, hfl, hlt]
          have hq' : (step s .tick).queue = h :: rest := by
            rw [hs]
            exact hq
          have hd' : distTo (step s .tick) h ≤ n := by
            rw [hs]
            unfold distTo at hd ⊢
            simp only [hdr] at hd ⊢
            omega
          obtain ⟨k, hk⟩ := ih (step s .tick) hq' hd'
          exact ⟨k + 1, by rw [List.replicate_succ]; exact hk⟩

/-- From any state whose queue starts with `h`, some number of ticks removes `h` from
the head, leaving the rest of the queue. -/
theorem pop_head (h : Nat) (rest : List Nat) (s : State) (hq : s.queue = h :: rest) :
    ∃ k, (run s (List.replicate k Op.tick)).queue = rest :=
  pop_aux h rest (distTo s h) s hq (Nat.le_refl _)

/-- Every floor in a queue is eventually removed from it, for any starting state whose
queue is the given list. -/
theorem served_aux (f : Nat) : ∀ xs : List Nat, ∀ s : State,
    s.queue = xs → f ∈ xs → ∃ k, f ∉ (run s (List.replicate k Op.tick)).queue := by
  intro xs
  induction xs with
  | nil =>
    intro s _ hf
    simp at hf
  | cons h rest ih =>
    intro s hq hf
    obtain ⟨k1, hk1⟩ := pop_head h rest s hq
    by_cases hfr : f ∈ rest
    · obtain ⟨k2, hk2⟩ := ih (run s (List.replicate k1 Op.tick)) hk1 hfr
      refine ⟨k1 + k2, ?_⟩
      rw [run_add]
      exact hk2
    · exact ⟨k1, by rw [hk1]; exact hfr⟩

/-- The floor of the elevator stays between `0` and `maxFloor` for every sequence of
operations applied to the initial elevator. -/
theorem floor_in_range (ops : List Op) :
    (run initial ops).floor ≤ maxFloor :=
  (good_run ops initial good_initial).1

/-- During a tick in which the doors are open, the elevator does not move. -/
theorem no_move_with_doors_open (s : State) (h : s.door = Door.opened) :
    (step s .tick).floor = s.floor := by
  simp [step, h]

/-- The doors open only when the elevator is stopped: a tick that opens the doors
leaves the elevator idle and on the same floor. -/
theorem doors_open_only_when_stopped (s : State) (h : (step s .tick).door = Door.opened) :
    (step s .tick).dir = Dir.idle ∧ (step s .tick).floor = s.floor := by
  cases hdr : s.door with
  | opened =>
    simp [step, hdr] at h
  | closed =>
    cases hq : s.queue with
    | nil =>
      simp [step, hdr, hq] at h
    | cons x rest =>
      by_cases hfx : s.floor = x
      · simp [step, hdr, hq, hfx]
      · by_cases hlt : s.floor < x
        · simp [step, hdr, hq, hfx, hlt] at h
        · simp [step, hdr, hq, hfx, hlt] at h

/-- Every request is eventually served: if a floor is pending after some operations,
then after finitely many further ticks it is no longer in the queue. -/
theorem every_request_served (ops : List Op) (f : Nat) (h : f ∈ (run initial ops).queue) :
    ∃ k, f ∉ (run (run initial ops) (List.replicate k Op.tick)).queue :=
  served_aux f _ (run initial ops) rfl h
