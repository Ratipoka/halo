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

/-- Helper: removing time never makes a non-negative remaining time negative. -/
theorem tickTime_nonneg (t : Int) (n : Nat) (h : 0 ≤ t) : 0 ≤ tickTime t n := by
  unfold tickTime
  have h0 : 0 ≤ t := h
  split <;> omega

/-- Helper invariant: both times are nonnegative; a zero time means the game is over; the game is over only when it is paused. -/
def ClockInv (c : Clock) : Prop :=
  0 ≤ c.whiteTime ∧ 0 ≤ c.blackTime ∧ (c.whiteTime = 0 → c.over = true) ∧
    (c.blackTime = 0 → c.over = true) ∧ (c.over = true → c.paused = true)

/-- Helper: the initial clock satisfies the invariant. -/
theorem init_inv : ClockInv initClock := by
  unfold ClockInv initClock
  simp

/-- Helper: one operation preserves the invariant. -/
theorem applyOp_inv (c : Clock) (op : ClockOp) (h : ClockInv c) : ClockInv (applyOp c op) := by
  obtain ⟨w, b, wz, bz, oz⟩ := h
  unfold ClockInv
  cases op with
  | press =>
    simp only [applyOp]
    split
    · exact ⟨w, b, wz, bz, oz⟩
    · exact ⟨w, b, wz, bz, oz⟩
  | pause =>
    simp only [applyOp]
    split
    · rename_i hn
      refine ⟨w, b, wz, bz, ?_⟩
      intro ho
      rw [hn] at ho
      cases ho
    · exact ⟨w, b, wz, bz, oz⟩
  | tick n =>
    simp only [applyOp]
    split
    · exact ⟨w, b, wz, bz, oz⟩
    · split
      · split
        · exact ⟨Int.le_refl _, b, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        · rename_i hne
          exact ⟨tickTime_nonneg _ n w, b, fun h0 => absurd h0 hne, bz, oz⟩
      · split
        · exact ⟨w, Int.le_refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        · rename_i hne
          exact ⟨w, tickTime_nonneg _ n b, wz, fun h0 => absurd h0 hne, oz⟩

/-- Helper: every run keeps the invariant. -/
theorem foldl_inv (ops : List ClockOp) (c : Clock) (h : ClockInv c) :
    ClockInv (ops.foldl applyOp c) := by
  induction ops generalizing c with
  | nil => exact h
  | cons op ops ih => exact ih _ (applyOp_inv c op h)

/-- Helper: a paused clock whose game is over ignores every operation. -/
theorem applyOp_final (c : Clock) (op : ClockOp) (hp : c.paused = true) (ho : c.over = true) :
    applyOp c op = c := by
  cases op with
  | press => simp [applyOp, hp]
  | pause => simp [applyOp, ho]
  | tick n => simp [applyOp, hp]

/-- After any sequence of operations, when the game is not paused exactly one of the two clocks runs. -/
theorem exactly_one_clock_runs (ops : List ClockOp) (h : (runClock ops).paused = false) :
    clockRuns (runClock ops) .white ≠ clockRuns (runClock ops) .black := by
  unfold clockRuns
  cases hs : (runClock ops).side <;> simp [h]

/-- After any sequence of operations, neither remaining time is negative. -/
theorem times_never_negative (ops : List ClockOp) :
    0 ≤ (runClock ops).whiteTime ∧ 0 ≤ (runClock ops).blackTime := by
  have hI : ClockInv (runClock ops) := foldl_inv ops initClock init_inv
  exact ⟨hI.1, hI.2.1⟩

/-- A player whose remaining time is zero has lost: the game is then over. -/
theorem zero_time_means_over (ops : List ClockOp) :
    ((runClock ops).whiteTime = 0 ∨ (runClock ops).blackTime = 0) →
      (runClock ops).over = true := by
  have hI : ClockInv (runClock ops) := foldl_inv ops initClock init_inv
  intro h
  rcases h with h | h
  · exact hI.2.2.1 h
  · exact hI.2.2.2.1 h

/-- Once a player's time has run out, no further operation changes the clock. -/
theorem lost_is_final (ops : List ClockOp) (op : ClockOp)
    (h : (runClock ops).whiteTime = 0 ∨ (runClock ops).blackTime = 0) :
    runClock (ops ++ [op]) = runClock ops := by
  have hI : ClockInv (runClock ops) := foldl_inv ops initClock init_inv
  have hzero : (runClock ops).over = true := by
    rcases h with h | h
    · exact hI.2.2.1 h
    · exact hI.2.2.2.1 h
  have hpaused : (runClock ops).paused = true := hI.2.2.2.2 hzero
  unfold runClock
  rw [List.foldl_append]
  simp only [List.foldl]
  exact applyOp_final (ops.foldl applyOp initClock) op hpaused hzero
