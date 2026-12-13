/-!
# Traffic light intersection

Two traffic lights control a crossing: one for the north-south street and one for the
east-west street. The controller runs a fixed cycle of six phases of 22 timer ticks:

* north-south green (8 ticks), north-south yellow (2 ticks), all red (1 tick);
* east-west green (8 ticks), east-west yellow (2 ticks), all red (1 tick).

The state is the number of ticks elapsed since start (the timer) and a latched
pedestrian request. The phase, and hence each light, is a function of the timer.
A pedestrian button press latches a request that is served (cleared) when the
east-west green starts. Pressing the button never changes the lights.

Operations: `tick` (the timer advances by one second) and `pressPed`.

To prove:
* safety: the two directions are never both non-red, from the initial state, after any
  sequence of operations;
* a green light is never switched straight to red: after any operation, a north-south
  or east-west green is still green or has become yellow;
* liveness: after a bounded number of ticks, each direction is green.
-/

/-- The phases of the crossing cycle, in order. -/
inductive Phase where
  | nsGreen
  | nsYellow
  | clearAfterNs
  | ewGreen
  | ewYellow
  | clearAfterEw
  deriving DecidableEq

/-- The colour shown by a traffic light. -/
inductive Light where
  | red
  | yellow
  | green
  deriving DecidableEq

/-- The phase of the cycle at timer value `c`. The cycle has length 22 ticks. -/
def phaseOf (c : Nat) : Phase :=
  if c % 22 < 8 then .nsGreen
  else if c % 22 < 10 then .nsYellow
  else if c % 22 < 11 then .clearAfterNs
  else if c % 22 < 19 then .ewGreen
  else if c % 22 < 21 then .ewYellow
  else .clearAfterEw

/-- The north-south light in a given phase. -/
def nsLight : Phase → Light
  | .nsGreen => .green
  | .nsYellow => .yellow
  | _ => .red

/-- The east-west light in a given phase. -/
def ewLight : Phase → Light
  | .ewGreen => .green
  | .ewYellow => .yellow
  | _ => .red

/-- Operations on the controller: the timer advancing by one tick, and a press of the
pedestrian button. -/
inductive Op where
  | tick
  | pressPed

/-- State of the crossing controller: the timer and the latched pedestrian request. -/
structure State where
  clock : Nat
  pedRequest : Bool

/-- The controller at start-up: timer at zero, no pedestrian request. -/
def initial : State where
  clock := 0
  pedRequest := false

/-- Effect of one operation. A tick advances the timer and clears the pedestrian
request when the east-west green starts; a button press latches the request. -/
def step (s : State) : Op → State
  | .tick =>
    { clock := s.clock + 1
      pedRequest := if phaseOf (s.clock + 1) = .ewGreen then false else s.pedRequest }
  | .pressPed =>
    { s with pedRequest := true }

/-- The state reached from `s` after applying the operations in order. -/
def run (s : State) : List Op → State
  | [] => s
  | o :: os => run (step s o) os

/-- The north-south light of a controller state. -/
def nsLightOf (s : State) : Light :=
  nsLight (phaseOf s.clock)

/-- The east-west light of a controller state. -/
def ewLightOf (s : State) : Light :=
  ewLight (phaseOf s.clock)

/-- Safety: whatever operations have been performed, at least one of the two directions
shows red. -/
theorem never_both_open (ops : List Op) :
    nsLightOf (run initial ops) = Light.red ∨ ewLightOf (run initial ops) = Light.red := by
  sorry

/-- A north-south green is never switched directly to red: after any operation it is
still green or has become yellow. -/
theorem ns_green_then_yellow (s : State) (o : Op) (h : nsLightOf s = Light.green) :
    nsLightOf (step s o) = Light.green ∨ nsLightOf (step s o) = Light.yellow := by
  sorry

/-- An east-west green is never switched directly to red: after any operation it is
still green or has become yellow. -/
theorem ew_green_then_yellow (s : State) (o : Op) (h : ewLightOf s = Light.green) :
    ewLightOf (step s o) = Light.green ∨ ewLightOf (step s o) = Light.yellow := by
  sorry

/-- Liveness: after the operations, at most 22 further ticks are enough for the
north-south light to be green. -/
theorem ns_gets_green (ops : List Op) :
    ∃ k, k ≤ 22 ∧ nsLightOf (run (run initial ops) (List.replicate k Op.tick)) = Light.green := by
  sorry

/-- Liveness: after the operations, at most 22 further ticks are enough for the
east-west light to be green. -/
theorem ew_gets_green (ops : List Op) :
    ∃ k, k ≤ 22 ∧ ewLightOf (run (run initial ops) (List.replicate k Op.tick)) = Light.green := by
  sorry
