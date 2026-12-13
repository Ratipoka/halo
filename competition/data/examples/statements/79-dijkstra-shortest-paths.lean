/-
  Example 79: Dijkstra Shortest Paths

  Single-source shortest path distances in a directed graph with natural-number
  edge weights. The graph has vertices 0, ..., n-1; entry u of the adjacency
  array lists the pairs (v, c) of edges u -> v with weight c.

  Dijkstra's algorithm keeps a tentative distance (an optional natural number,
  none meaning infinity) for every vertex and a list of unprocessed vertices. At
  each round it selects the unprocessed vertex with the smallest finite distance,
  removes it from the list, and relaxes its outgoing edges: a neighbour that is
  still unprocessed gets the smaller of its current distance and the selected
  distance plus the edge weight. The loop runs at most n rounds, and stops
  earlier when no unprocessed vertex has a finite distance.

  To be proven: every finite distance is the weight of an actual walk from the
  source; no walk from the source to a vertex is lighter than the computed
  distance of that vertex; and the vertices that have been processed (not in
  the returned list of unprocessed vertices) carry their final distance.
-/

/-- A weighted directed graph: entry u lists the pairs (v, c) of edges u -> v of weight c. -/
abbrev WGraph := Array (List (Nat × Nat))

/-- `WalkW g s t w`: there is a walk from s to t in g whose edge weights add up to w. -/
inductive WalkW (g : WGraph) (s : Nat) : Nat → Nat → Prop
  | nil : WalkW g s s 0
  | snoc (u v c W : Nat) : WalkW g s u W → (v, c) ∈ g.getD u [] → WalkW g s v (W + c)

/-- Among the unprocessed vertices with a finite distance, the one with the smallest distance, together with that distance. -/
def selectMin (dist : Array (Option Nat)) : List Nat → Option (Nat × Nat)
  | [] => none
  | v :: vs =>
    match dist.getD v none, selectMin dist vs with
    | none, best => best
    | some d, none => some (v, d)
    | some d, some (u, du) => if d < du then some (v, d) else some (u, du)

/-- Relax one edge (v, c) leaving a vertex at distance du: an unprocessed target v gets the better of its current distance and du + c. -/
def relaxOne (rem : List Nat) (du : Nat) (dist : Array (Option Nat)) (e : Nat × Nat) :
    Array (Option Nat) :=
  if rem.contains e.1 then
    match dist.getD e.1 none with
    | none => dist.setIfInBounds e.1 (some (du + e.2))
    | some d => dist.setIfInBounds e.1 (some (min d (du + e.2)))
  else dist

/-- Relax all outgoing edges of a processed vertex whose distance is du. -/
def relaxAll (rem : List Nat) (du : Nat) (es : List (Nat × Nat)) (dist : Array (Option Nat)) :
    Array (Option Nat) :=
  es.foldl (relaxOne rem du) dist

/-- The main loop: at most fuel rounds, each processing one vertex; returns the distances and the unprocessed vertices. -/
def dijkstraLoop (g : WGraph) : Nat → List Nat → Array (Option Nat) →
    Array (Option Nat) × List Nat
  | 0, rem, dist => (dist, rem)
  | fuel + 1, rem, dist =>
    match selectMin dist rem with
    | none => (dist, rem)
    | some (u, du) => dijkstraLoop g fuel (rem.erase u) (relaxAll (rem.erase u) du (g.getD u []) dist)

/-- Dijkstra's algorithm from source s: the distances (none for unreachable) and the unprocessed vertices. -/
def dijkstra (g : WGraph) (s : Nat) : Array (Option Nat) × List Nat :=
  dijkstraLoop g g.size (List.range g.size) ((Array.replicate g.size none).setIfInBounds s (some 0))

/-- Every finite distance computed by Dijkstra is the weight of an actual walk from the source. -/
theorem dijkstra_realized (g : WGraph) (s v d : Nat)
    (h : (dijkstra g s).1.getD v none = some d) :
    WalkW g s v d := by
  sorry

/-- No walk from the source to a vertex is lighter than the distance computed for that vertex. -/
theorem dijkstra_no_shorter (g : WGraph) (s : Nat) (hs : s < g.size)
    (hg : ∀ u v c, (v, c) ∈ g.getD u [] → v < g.size)
    (v d W : Nat) (h : (dijkstra g s).1.getD v none = some d) (hw : WalkW g s v W) :
    d ≤ W := by
  sorry

/-- A vertex with a computed distance has that distance realized by a walk, and no walk to it is lighter. -/
theorem dijkstra_processed_final (g : WGraph) (s : Nat) (hs : s < g.size)
    (hg : ∀ u v c, (v, c) ∈ g.getD u [] → v < g.size)
    (v d : Nat)
    (h : (dijkstra g s).1.getD v none = some d) :
    WalkW g s v d ∧ ∀ W, WalkW g s v W → d ≤ W := by
  sorry
