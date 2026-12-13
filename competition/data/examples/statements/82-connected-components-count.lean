/-
  Example 82: Connected Components Count

  The connected components of an undirected graph on the vertices 0, ..., n-1,
  given by adjacency lists. Components are computed with the union-find
  structure of example 80: every edge (u, v) of the graph is unioned, and the
  label of a vertex is the root of its set. Two vertices carry the same label
  exactly when they are connected by a path of edges. The number of components
  is the number of vertices that are their own label (the roots), which is also
  the number of distinct labels.

  The union-find definitions below (`ufFind`, `ufUnion`, `runUnions`, `ufState`)
  are the same as in example 80. The graph is `Array (List Nat)`; vertex v is
  adjacent to every u with v in the list of u.

  To be proven: two vertices receive the same label iff they are connected, where
  connectedness is the equivalence closure of adjacency; and the component count
  equals the number of distinct labels.
-/

/-- Follow parent pointers from x until reaching an element that is its own parent; the parent pointer always points to an index not larger than the element, so the recursion is on x. -/
def ufFind (p : Array Nat) (x : Nat) : Nat :=
  if p.getD x x < x then ufFind p (p.getD x x) else x
termination_by x
decreasing_by sorry

/-- Merge the sets of a and b: the root with the larger index is attached below the root with the smaller index. -/
def ufUnion (p : Array Nat) (a b : Nat) : Array Nat :=
  let ra := ufFind p a
  let rb := ufFind p b
  if ra < rb then p.setIfInBounds rb ra
  else if rb < ra then p.setIfInBounds ra rb
  else p

/-- Perform a sequence of unions, given as pairs (a, b), in order. -/
def runUnions : List (Nat × Nat) → Array Nat → Array Nat
  | [], p => p
  | (a, b) :: rest, p => runUnions rest (ufUnion p a b)

/-- The parent array after the given unions, starting from the singleton partition of 0, ..., n-1. -/
def ufState (pairs : List (Nat × Nat)) (n : Nat) : Array Nat :=
  runUnions pairs (Array.range n)

/-- A graph on vertices 0, ..., size-1: entry u is the list of neighbours of u. -/
abbrev Graph := Array (List Nat)

/-- The graph's edges as ordered pairs (u, v) with v a neighbour of u. -/
def graphPairs (g : Graph) : List (Nat × Nat) :=
  (List.range g.size).flatMap fun u => (g.getD u []).map fun v => (u, v)

/-- Two vertices are connected when they are equal, joined by an edge, or connected through a chain of such steps taken in either direction. -/
inductive Connected (g : Graph) : Nat → Nat → Prop
  | refl (x : Nat) : Connected g x x
  | edge (u v : Nat) : v ∈ g.getD u [] → Connected g u v
  | symm (u v : Nat) : Connected g u v → Connected g v u
  | trans (u v w : Nat) : Connected g u v → Connected g v w → Connected g u w

/-- Union-find state after uniting the endpoints of every edge of the graph. -/
def labelState (g : Graph) : Array Nat :=
  ufState (graphPairs g) g.size

/-- The component label of a vertex: the root of its set in the union-find state. -/
def labelOf (g : Graph) (x : Nat) : Nat :=
  ufFind (labelState g) x

/-- The number of components: the vertices among 0, ..., size-1 that are their own label. -/
def componentCount (g : Graph) : Nat :=
  ((List.range g.size).filter fun v => labelOf g v == v).length

/-- Two vertices have the same label exactly when they are connected. -/
theorem labelOf_eq_iff_connected (g : Graph) (hg : ∀ u v, v ∈ g.getD u [] → v < g.size)
    (x y : Nat) :
    labelOf g x = labelOf g y ↔ Connected g x y := by
  sorry

/-- The number of components equals the number of distinct component labels. -/
theorem componentCount_eq_distinct_labels (g : Graph) :
    componentCount g = ((List.range g.size).map (labelOf g)).eraseDups.length := by
  sorry
