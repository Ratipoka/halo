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

/-- During a tick in which the doors are open, the elevator does not move. -/
theorem no_move_with_doors_open (s : State) (h : s.door = Door.opened) :
    (step s .tick).floor = s.floor := by
  sorry

/-- The doors open only when the elevator is stopped: a tick that opens the doors
leaves the elevator idle and on the same floor. -/
theorem doors_open_only_when_stopped (s : State) (h : (step s .tick).door = Door.opened) :
    (step s .tick).dir = Dir.idle ∧ (step s .tick).floor = s.floor := by
  sorry

/-- The floor of the elevator stays between `0` and `maxFloor` for every sequence of
operations applied to the initial elevator. -/
theorem floor_in_range (ops : List Op) :
    (run initial ops).floor ≤ maxFloor := by
  sorry

/-- Every request is eventually served: if a floor is pending after some operations,
then after finitely many further ticks it is no longer in the queue. -/
theorem every_request_served (ops : List Op) (f : Nat) (h : f ∈ (run initial ops).queue) :
    ∃ k, f ∉ (run (run initial ops) (List.replicate k Op.tick)).queue := by
  sorry
