/-!
  Example 124: Game of Tic-Tac-Toe

  A game of tic-tac-toe on a board of 9 cells, numbered 0 to 8 row by row.
  Player X moves first, then the players alternate. A move places the mover's
  mark on an empty cell. A move is rejected when it is made by the player whose
  turn it is not, when its cell is out of range or already occupied, or when the
  game is already finished. The game is finished when a player has three marks
  in a row, or when the board is full.

  To be proven:
  * the number of X marks minus the number of O marks is always 0 or 1;
  * once a player has won, no further move is accepted;
  * the two players can never both have a winning line at the same time;
  * a move on an occupied cell, or by the wrong player, is rejected.
-/

/-- The content of a cell: empty, or marked by player X or player O. -/
inductive Mark where
  /-- An empty cell. -/
  | empty
  /-- A cell marked by player X. -/
  | X
  /-- A cell marked by player O. -/
  | O
  deriving DecidableEq, Repr

/-- The state of a game: the board, the player whose turn it is, and the winner if the game has been won. -/
structure Game where
  /-- The mark in each cell, cells numbered 0 to 8. -/
  board : Nat → Mark
  /-- The player who makes the next move. -/
  turn : Mark
  /-- The player who has completed a line, if any. -/
  winner : Option Mark

/-- The lines of three cells that win the game. -/
def winLines : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8), (0, 4, 8), (2, 4, 6)]

/-- Whether player `m` has marked all three cells of some winning line. -/
def hasLine (b : Nat → Mark) (m : Mark) : Bool :=
  winLines.any fun l => decide (b l.1 = m ∧ b l.2.1 = m ∧ b l.2.2 = m)

/-- The number of cells among the first `n` cells that carry the mark `m`. -/
def countMark (b : Nat → Mark) (m : Mark) : Nat → Nat
  | 0 => 0
  | n + 1 => countMark b m n + (if b n = m then 1 else 0)

/-- The board with the cell `c` set to the mark `m`. -/
def setCell (b : Nat → Mark) (c : Nat) (m : Mark) : Nat → Mark :=
  fun i => if i = c then m else b i

/-- The operations on the game: a player marks a cell. -/
inductive GameOp where
  /-- Player `player` places a mark in cell `cell`. -/
  | play (player : Mark) (cell : Nat)
  deriving Repr

/-- The game before the first move: an empty board, X to move, nobody has won. -/
def initGame : Game :=
  { board := fun _ => .empty, turn := .X, winner := none }

/-- Apply one operation to the game. A move that is not allowed is rejected and leaves the game unchanged. -/
def applyOp (g : Game) : GameOp → Game
  | .play p c =>
    if g.winner = none ∧ p = g.turn ∧ c < 9 ∧ g.board c = .empty then
      { board := setCell g.board c p,
        turn := if g.turn = .X then .O else .X,
        winner := if hasLine (setCell g.board c p) p = true then some p else none }
    else g

/-- Run a list of operations, in order, starting from the initial game. -/
def runGame (ops : List GameOp) : Game := ops.foldl applyOp initGame

/-- Helper: a cell that was just changed to mark `p` does not carry a different mark `m` unless the old cell did. -/
theorem setCell_old (b : Nat → Mark) (c : Nat) (p m : Mark) (i : Nat) (hm : m ≠ p)
    (h : setCell b c p i = m) : b i = m := by
  unfold setCell at h
  split at h
  · exact absurd h.symm hm
  · exact h

/-- Helper: a winning line for a mark other than the one just placed was already a winning line before the move. -/
theorem hasLine_setCell_other (b : Nat → Mark) (c : Nat) (p q : Mark) (hq : q ≠ p)
    (h : hasLine (setCell b c p) q = true) : hasLine b q = true := by
  simp only [hasLine, List.any_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨l, hl, h1, h2, h3⟩ := h
  exact ⟨l, hl, setCell_old b c p q _ hq h1, setCell_old b c p q _ hq h2,
    setCell_old b c p q _ hq h3⟩

/-- Helper: two boards that agree on the first `n` cells have the same count of a mark. -/
theorem countMark_congr (b b' : Nat → Mark) (m : Mark) (n : Nat) (h : ∀ i, i < n → b i = b' i) :
    countMark b m n = countMark b' m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countMark]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Helper: placing a mark on one cell changes the count of a mark by the new mark's contribution. -/
theorem count_setCell (b : Nat → Mark) (c : Nat) (p m : Mark) (n : Nat) (hc : c < n) :
    countMark (setCell b c p) m n + (if b c = m then 1 else 0)
      = countMark b m n + (if p = m then 1 else 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [countMark]
    by_cases hcn : c = n
    · rw [← hcn]
      have hcong : countMark (setCell b c p) m c = countMark b m c :=
        countMark_congr _ _ _ _ (fun i hi => by
          have hne : i ≠ c := by omega
          simp [setCell, hne])
      have e1 : setCell b c p c = p := by simp [setCell]
      rw [hcong, e1]
      by_cases h1 : b c = m <;> by_cases h2 : p = m <;> simp [h1, h2] <;> omega
    · have hlt : c < n := by omega
      have ih' := ih hlt
      have e2 : setCell b c p n = b n := by
        simp [setCell, Ne.symm hcn]
      rw [e2]
      by_cases h1 : b c = m <;> by_cases h2 : p = m <;> by_cases h3 : b n = m <;>
        simp [h1, h2, h3] at ih' ⊢ <;> omega

/-- Helper invariant: the turn belongs to X or O; the counts match the turn; a winning line of a player implies that player is recorded as the winner. -/
def GameInv (g : Game) : Prop :=
  (g.turn = .X ∨ g.turn = .O) ∧
  (g.turn = .X → countMark g.board .X 9 = countMark g.board .O 9) ∧
  (g.turn = .O → countMark g.board .X 9 = countMark g.board .O 9 + 1) ∧
  (∀ q, q ≠ .empty → hasLine g.board q = true → g.winner = some q)

/-- Helper: the initial game satisfies the invariant. -/
theorem init_inv : GameInv initGame := by
  refine ⟨Or.inl rfl, fun _ => by decide, fun h => absurd h (by decide), ?_⟩
  intro q hq hl
  cases q with
  | empty => exact absurd rfl hq
  | X => exact absurd hl (by decide)
  | O => exact absurd hl (by decide)

/-- Helper: one move preserves the invariant. -/
theorem applyOp_inv (g : Game) (op : GameOp) (h : GameInv g) : GameInv (applyOp g op) := by
  obtain ⟨t1, t2, t3, t4⟩ := h
  cases op with
  | play p c =>
    simp only [applyOp]
    split
    · rename_i hg
      obtain ⟨hw, hp, hc, hb⟩ := hg
      have hX := count_setCell g.board c p .X 9 hc
      have hO := count_setCell g.board c p .O 9 hc
      rw [hb] at hX hO
      simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at hX hO
      unfold GameInv
      dsimp only
      rcases t1 with hT | hT
      · have hpX : p = .X := hp.trans hT
        have hX1 : countMark (setCell g.board c p) .X 9 = countMark g.board .X 9 + 1 := by
          rw [hX, hpX]
          simp
        have hO1 : countMark (setCell g.board c p) .O 9 = countMark g.board .O 9 := by
          rw [hO, hpX]
          simp
        have hcnt := t2 hT
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [hT]
        · intro h
          simp [hT] at h
        · intro _
          omega
        · intro q hq hl
          by_cases hqp : q = p
          · rw [hqp] at hl ⊢
            simp [hl]
          · have hlo := hasLine_setCell_other g.board c p q hqp hl
            have h5 := t4 q hq hlo
            rw [hw] at h5
            cases h5
      · have hpO : p = .O := hp.trans hT
        have hX1 : countMark (setCell g.board c p) .X 9 = countMark g.board .X 9 := by
          rw [hX, hpO]
          simp
        have hO1 : countMark (setCell g.board c p) .O 9 = countMark g.board .O 9 + 1 := by
          rw [hO, hpO]
          simp
        have hcnt := t3 hT
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [hT]
        · intro _
          omega
        · intro h
          simp [hT] at h
        · intro q hq hl
          by_cases hqp : q = p
          · rw [hqp] at hl ⊢
            simp [hl]
          · have hlo := hasLine_setCell_other g.board c p q hqp hl
            have h5 := t4 q hq hlo
            rw [hw] at h5
            cases h5
    · exact ⟨t1, t2, t3, t4⟩

/-- Helper: a run keeps the invariant. -/
theorem foldl_inv (ops : List GameOp) (g : Game) (h : GameInv g) :
    GameInv (ops.foldl applyOp g) := by
  induction ops generalizing g with
  | nil => exact h
  | cons op ops ih => exact ih _ (applyOp_inv g op h)

/-- After any sequence of moves, the number of X marks minus the number of O marks is 0 or 1. -/
theorem x_minus_o_is_zero_or_one (ops : List GameOp) :
    countMark (runGame ops).board .X 9 = countMark (runGame ops).board .O 9
      ∨ countMark (runGame ops).board .X 9 = countMark (runGame ops).board .O 9 + 1 := by
  have hI : GameInv (runGame ops) := foldl_inv ops initGame init_inv
  rcases hI.1 with h | h
  · exact Or.inl (hI.2.1 h)
  · exact Or.inr (hI.2.2.1 h)

/-- Once a player has won, a further move leaves the game unchanged. -/
theorem no_move_after_win (ops : List GameOp) (op : GameOp) (h : (runGame ops).winner ≠ none) :
    runGame (ops ++ [op]) = runGame ops := by
  unfold runGame at *
  rw [List.foldl_append]
  have h' : (ops.foldl applyOp initGame).winner ≠ none := h
  simp [List.foldl, applyOp, h']

/-- After any sequence of moves, the two players do not both have a winning line. -/
theorem not_both_win (ops : List GameOp) :
    ¬ (hasLine (runGame ops).board .X = true ∧ hasLine (runGame ops).board .O = true) := by
  intro ⟨hx, ho⟩
  have hI : GameInv (runGame ops) := foldl_inv ops initGame init_inv
  have x := hI.2.2.2 .X (by decide) hx
  have o := hI.2.2.2 .O (by decide) ho
  have e : Mark.X = Mark.O := Option.some.inj (x.symm.trans o)
  cases e

/-- A move on a cell that is already occupied is rejected. -/
theorem occupied_cell_rejected (g : Game) (p : Mark) (c : Nat) (h : g.board c ≠ .empty) :
    applyOp g (.play p c) = g := by
  simp [applyOp, h]

/-- A move by the player whose turn it is not is rejected. -/
theorem wrong_turn_rejected (g : Game) (p : Mark) (c : Nat) (h : p ≠ g.turn) :
    applyOp g (.play p c) = g := by
  simp [applyOp, h]
