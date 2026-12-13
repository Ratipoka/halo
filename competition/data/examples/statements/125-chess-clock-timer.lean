/-!
  Example 125: Chess Clock Timer

  A two-player chess clock. Each player has a remaining time in seconds, and one
  of the two clocks is the active one, the clock of the player to move. Operations:
  `press` ends the active player's turn (the other player's clock becomes active),
  `pause` toggles the pause (a paused clock does not run), and `tick n` removes
  `n` seconds from the active clock. When a clock reaches zero, its player has
  lost: the game is over and the clock is paused. Operations that are not allowed
  are rejected and leave the clock unchanged.

  Both players start with 300 seconds, white is the active player, and the
  game is not paused.

  To be proven:
  * when the game is not paused, exactly one of the two clocks runs;
  * remaining times never become negative;
  * a player whose time is zero has lost, and no operation changes the clock
    from that point on.
-/

/-- The two players of the game. -/
inductive Side where
  /-- The player with the white pieces, who moves first. -/
  | white
  /-- The player with the black pieces. -/
  | black
  deriving DecidableEq, Repr

/-- The other player. -/
def Side.other : Side → Side
  | .white => .black
  | .black => .white

/-- The state of a chess clock. -/
structure Clock where
  /-- Remaining time of the white player, in seconds. -/
  whiteTime : Int
  /-- Remaining time of the black player, in seconds. -/
  blackTime : Int
  /-- The player whose clock is the active one. -/
  side : Side
  /-- Whether the game is paused. -/
  paused : Bool
  /-- Whether a player has run out of time. -/
  over : Bool
  deriving Repr

/-- The operations on the clock. -/
inductive ClockOp where
  /-- The active player ends the turn, and the other player's clock becomes active. -/
  | press
  /-- Toggle the pause. -/
  | pause
  /-- Time passes: the given number of seconds is removed from the active clock. -/
  | tick (seconds : Nat)
  deriving Repr

/-- The clock at the start: 300 seconds each, white to move, not paused. -/
def initClock : Clock :=
  { whiteTime := 300, blackTime := 300, side := .white, paused := false, over := false }

/-- The remaining time after removing `n` seconds, never going below zero. -/
def tickTime (t : Int) (n : Nat) : Int :=
  if t - (n : Int) ≤ 0 then 0 else t - (n : Int)

/-- Whether the clock of player `s` is running. -/
def clockRuns (c : Clock) (s : Side) : Bool :=
  !c.paused && decide (c.side = s)

/-- Apply one operation to the clock. Operations that are not allowed are rejected and leave the clock unchanged. -/
def applyOp (c : Clock) : ClockOp → Clock
  | .press =>
    if c.paused = false then { c with side := c.side.other } else c
  | .pause =>
    if c.over = false then { c with paused := !c.paused } else c
  | .tick n =>
    if c.paused = true then c
    else
      match c.side with
      | .white =>
        if tickTime c.whiteTime n = 0 then
          { c with whiteTime := 0, paused := true, over := true }
        else { c with whiteTime := tickTime c.whiteTime n }
      | .black =>
        if tickTime c.blackTime n = 0 then
          { c with blackTime := 0, paused := true, over := true }
        else { c with blackTime := tickTime c.blackTime n }

/-- Run a list of operations, in order, starting from the initial clock. -/
def runClock (ops : List ClockOp) : Clock := ops.foldl applyOp initClock

/-- After any sequence of operations, when the game is not paused exactly one of the two clocks runs. -/
theorem exactly_one_clock_runs (ops : List ClockOp) (h : (runClock ops).paused = false) :
    clockRuns (runClock ops) .white ≠ clockRuns (runClock ops) .black := by
  sorry

/-- After any sequence of operations, neither remaining time is negative. -/
theorem times_never_negative (ops : List ClockOp) :
    0 ≤ (runClock ops).whiteTime ∧ 0 ≤ (runClock ops).blackTime := by
  sorry

/-- A player whose remaining time is zero has lost: the game is then over. -/
theorem zero_time_means_over (ops : List ClockOp) :
    ((runClock ops).whiteTime = 0 ∨ (runClock ops).blackTime = 0) →
      (runClock ops).over = true := by
  sorry

/-- Once a player's time has run out, no further operation changes the clock. -/
theorem lost_is_final (ops : List ClockOp) (op : ClockOp)
    (h : (runClock ops).whiteTime = 0 ∨ (runClock ops).blackTime = 0) :
    runClock (ops ++ [op]) = runClock ops := by
  sorry
