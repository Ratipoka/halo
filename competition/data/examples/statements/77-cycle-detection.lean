/-
  Example 77: Cycle Detection with Three-Color DFS

  Detects whether a directed graph on the vertices 0, ..., n-1 (adjacency lists
  `Array (List Nat)`) has a cycle, using depth-first search with three colors:
  white (not yet discovered), gray (on the current DFS path), and black (finished).

  The search is written as an explicit-stack DFS so that it is a single loop. The
  state is:
  * `unv`: the white vertices, not yet discovered;
  * `stack`: the gray vertices, as frames (v, pending) where `pending` lists the
    neighbours of v not yet examined; the top of the stack is the current vertex;
  * `fin`: the black vertices, most recently finished first.

  The loop examines the top frame's next neighbour w. If w is white, it becomes
  the new top frame. If w is gray (already on the stack), the DFS has found a
  back edge and reports a cycle. If w is black, the edge is skipped. When a frame
  has no pending neighbours left, its vertex becomes black. The search returns the
  flag together with the final list of finished vertices.

  To be proven: the flag is true exactly when there is a nonempty path from some
  vertex to itself.
-/

/-- A directed graph on vertices 0, ..., size-1: entry u is the list of out-neighbours of u. -/
abbrev Graph := Array (List Nat)

/-- `NonEmptyPath g x y` holds when there is a path of one or more edges from x to y. -/
inductive NonEmptyPath (g : Graph) : Nat → Nat → Prop
  | edge (u v : Nat) : v ∈ g.getD u [] → NonEmptyPath g u v
  | step (u v w : Nat) : v ∈ g.getD u [] → NonEmptyPath g v w → NonEmptyPath g u w

/-- The graph has a cycle when some vertex is reached from itself by a nonempty path. -/
def HasCycle (g : Graph) : Prop :=
  ∃ v, NonEmptyPath g v v

/-- The vertices of the gray frames, from the top of the stack down. -/
def stackVerts (stack : List (Nat × List Nat)) : List Nat :=
  stack.map Prod.fst

/-- The total number of neighbours still pending over all gray frames. -/
def pendingTotal (stack : List (Nat × List Nat)) : Nat :=
  (stack.map fun f => f.2.length).sum

/-- Three-color DFS as a loop over the state (white vertices, gray frames, black vertices). Returns whether a back edge was found, and the final black vertices. -/
def dfs (g : Graph) (unv : List Nat) (stack : List (Nat × List Nat)) (fin : List Nat) :
    Bool × List Nat :=
  match stack, unv with
  | [], [] => (false, fin)
  | [], r :: rest0 => dfs g rest0 [(r, g.getD r [])] fin
  | (v, []) :: rest, u => dfs g u rest (v :: fin)
  | (v, w :: ws) :: rest, u =>
    if _h : w ∈ u then
      dfs g (u.erase w) ((w, g.getD w []) :: (v, ws) :: rest) fin
    else if w ∈ stackVerts ((v, w :: ws) :: rest) then
      (true, fin)
    else
      dfs g u ((v, ws) :: rest) fin
termination_by (unv.length, pendingTotal stack, stack.length)
decreasing_by all_goals sorry

/-- Detects a cycle: start with every vertex white and an empty stack and finished list. -/
def hasCycleDFS (g : Graph) : Bool :=
  (dfs g (List.range g.size) [] []).1

/-- The three-color DFS reports a cycle exactly when the graph has a cycle. -/
theorem dfs_cycle_iff (g : Graph) (hg : ∀ u v, v ∈ g.getD u [] → v < g.size) :
    hasCycleDFS g = true ↔ HasCycle g := by
  sorry
