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

/-- After any sequence of moves, the number of X marks minus the number of O marks is 0 or 1. -/
theorem x_minus_o_is_zero_or_one (ops : List GameOp) :
    countMark (runGame ops).board .X 9 = countMark (runGame ops).board .O 9
      ∨ countMark (runGame ops).board .X 9 = countMark (runGame ops).board .O 9 + 1 := by
  sorry

/-- Once a player has won, a further move leaves the game unchanged. -/
theorem no_move_after_win (ops : List GameOp) (op : GameOp) (h : (runGame ops).winner ≠ none) :
    runGame (ops ++ [op]) = runGame ops := by
  sorry

/-- After any sequence of moves, the two players do not both have a winning line. -/
theorem not_both_win (ops : List GameOp) :
    ¬ (hasLine (runGame ops).board .X = true ∧ hasLine (runGame ops).board .O = true) := by
  sorry

/-- A move on a cell that is already occupied is rejected. -/
theorem occupied_cell_rejected (g : Game) (p : Mark) (c : Nat) (h : g.board c ≠ .empty) :
    applyOp g (.play p c) = g := by
  sorry

/-- A move by the player whose turn it is not is rejected. -/
theorem wrong_turn_rejected (g : Game) (p : Mark) (c : Nat) (h : p ≠ g.turn) :
    applyOp g (.play p c) = g := by
  sorry
