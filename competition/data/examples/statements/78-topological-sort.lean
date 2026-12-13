/-
  Example 78: Topological Sort (Kahn's algorithm)

  A directed graph on the vertices 0, ..., n-1 is given by adjacency lists: the
  out-neighbours of vertex u are `g.getD u []`. Kahn's algorithm produces a
  topological order: it repeatedly removes a remaining vertex with no incoming
  edge from another remaining vertex (its in-degree among the remaining vertices
  is zero) and appends it to the output. If at some point vertices remain but
  every one of them has an incoming edge from a remaining vertex, the algorithm
  stops and reports failure.

  In-degrees are recomputed from the set of remaining vertices at each step, so
  the set of remaining vertices (a list that shrinks by one at each step) is the
  only state, and termination is by its length.

  To be proven: the output is a permutation of the vertices; for every edge u -> v
  the vertex u appears before v in the output; and the algorithm fails exactly
  when the graph contains a cycle, i.e. a nonempty path from a vertex to itself.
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

/-- The number of remaining vertices that have an edge into v. -/
def inDegree (g : Graph) (rem : List Nat) (v : Nat) : Nat :=
  (rem.filter fun u => decide (v ∈ g.getD u [])).length

/-- The first remaining vertex with no incoming edge from the remaining vertices, if there is one. -/
def firstSource (g : Graph) (rem : List Nat) : Option Nat :=
  rem.find? fun v => inDegree g rem v == 0

/-- Kahn's loop on the remaining vertices: output a source and continue without it; fail if vertices remain but none is a source. -/
def kahn (g : Graph) (rem : List Nat) : Option (List Nat) :=
  match rem with
  | [] => some []
  | x :: xs =>
    match _h : firstSource g (x :: xs) with
    | none => none
    | some u => (kahn g ((x :: xs).erase u)).map (u :: ·)
termination_by rem.length
decreasing_by sorry

/-- Topological sort of a graph on vertices 0, ..., size-1, or none if the graph has a cycle. -/
def topoSort (g : Graph) : Option (List Nat) :=
  kahn g (List.range g.size)

/-- A successful run outputs every vertex exactly once. -/
theorem topoSort_perm (g : Graph) (out : List Nat) (h : topoSort g = some out) :
    out.Perm (List.range g.size) := by
  sorry

/-- In a successful run, every edge u -> v has u listed before v in the output. -/
theorem topoSort_edge_order (g : Graph) (hg : ∀ u v, v ∈ g.getD u [] → v < g.size)
    (out : List Nat) (h : topoSort g = some out) (u v : Nat) (huv : v ∈ g.getD u []) :
    ∃ i j : Nat, i < j ∧ out[i]? = some u ∧ out[j]? = some v := by
  sorry

/-- The topological sort fails exactly when the graph has a cycle. -/
theorem topoSort_none_iff (g : Graph) (hg : ∀ u v, v ∈ g.getD u [] → v < g.size) :
    topoSort g = none ↔ HasCycle g := by
  sorry
