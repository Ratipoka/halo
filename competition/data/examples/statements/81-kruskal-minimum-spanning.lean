/-
  Example 81: Kruskal Minimum Spanning Tree

  Kruskal's algorithm on an undirected weighted graph with vertices 0, ..., n-1.
  An edge is a triple (u, v, w): endpoints u and v, weight w. The algorithm sorts
  the edges by weight (insertion sort) and scans them in that order, keeping an
  edge exactly when its endpoints lie in different sets of a union-find structure
  (the structure of example 80: parent array, `ufFind` follows parents to a root,
  `ufUnion` attaches the larger root below the smaller one). Each kept edge is
  then merged into the union-find structure.

  To be proven: the kept edges form a forest, meaning that each kept edge joins
  two vertices not already connected by the kept edges before it; for a connected
  graph the kept edges connect all vertices; and for a connected graph the kept
  edges number exactly n - 1.

  Not formalized here: the guarantee that the total weight of the kept edges is
  minimal among all spanning trees. The sorting step that this guarantee relies on
  is implemented (see `sortByWeight`), but its optimality proof is not included.
-/

/-- Insert an edge into a list already sorted by weight, before the first edge of larger weight. -/
def insertByWeight (e : Nat × Nat × Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => [e]
  | f :: fs => if e.2.2 ≤ f.2.2 then e :: f :: fs else f :: insertByWeight e fs

/-- Sort a list of weighted edges by weight, by insertion. -/
def sortByWeight : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | e :: es => insertByWeight e (sortByWeight es)

/-- Follow parent pointers from x to the root of its set (parents never point above their own index). -/
def ufFind (p : Array Nat) (x : Nat) : Nat :=
  if p.getD x x < x then ufFind p (p.getD x x) else x
termination_by x
decreasing_by all_goals sorry

/-- Merge the sets of a and b: the root with the larger index is attached below the root with the smaller index. -/
def ufUnion (p : Array Nat) (a b : Nat) : Array Nat :=
  let ra := ufFind p a
  let rb := ufFind p b
  if ra < rb then p.setIfInBounds rb ra
  else if rb < ra then p.setIfInBounds ra rb
  else p

/-- Kruskal's scan over the sorted edges: keep an edge when its endpoints are in different sets, and merge them. -/
def kruskalAux : List (Nat × Nat × Nat) → Array Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | (u, v, w) :: es, p =>
    if ufFind p u = ufFind p v then kruskalAux es p
    else (u, v, w) :: kruskalAux es (ufUnion p u v)

/-- Kruskal's algorithm on n vertices: sort the edges by weight and keep the edges that join different sets. -/
def kruskal (n : Nat) (edges : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  kruskalAux (sortByWeight edges) (Array.range n)

/-- Equivalence closure of a list of pairs: x and y are joined if they are equal, or linked by a chain of pairs read in either direction. -/
inductive Joined : List (Nat × Nat) → Nat → Nat → Prop
  | refl (ps : List (Nat × Nat)) (x : Nat) : Joined ps x x
  | base (ps : List (Nat × Nat)) (a b : Nat) : (a, b) ∈ ps → Joined ps a b
  | symm (ps : List (Nat × Nat)) (a b : Nat) : Joined ps a b → Joined ps b a
  | trans (ps : List (Nat × Nat)) (a b c : Nat) : Joined ps a b → Joined ps b c → Joined ps a c

/-- The endpoints of weighted edges, as pairs. -/
def endpoints (es : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  es.map fun e => (e.1, e.2.1)

/-- The kept edges of Kruskal form a forest: each kept edge joins two vertices that are not joined by the kept edges before it. -/
theorem kruskal_forest (n : Nat) (edges : List (Nat × Nat × Nat))
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n) :
    ∀ (P : List (Nat × Nat × Nat)) (e : Nat × Nat × Nat) (S : List (Nat × Nat × Nat)),
      kruskal n edges = P ++ e :: S → ¬ Joined (endpoints P) e.1 e.2.1 := by
  sorry

/-- For a connected graph, the kept edges connect every pair of vertices. -/
theorem kruskal_connects (n : Nat) (edges : List (Nat × Nat × Nat))
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n)
    (hconn : ∀ x y, x < n → y < n → Joined (endpoints edges) x y) :
    ∀ x y, x < n → y < n → Joined (endpoints (kruskal n edges)) x y := by
  sorry

/-- For a connected graph on n ≥ 1 vertices, Kruskal keeps exactly n - 1 edges. -/
theorem kruskal_size (n : Nat) (edges : List (Nat × Nat × Nat))
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n)
    (hconn : ∀ x y, x < n → y < n → Joined (endpoints edges) x y) (hn : 0 < n) :
    (kruskal n edges).length = n - 1 := by
  sorry
