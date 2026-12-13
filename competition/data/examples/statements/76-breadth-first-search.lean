/-
Breadth-first search on a directed graph: distances from a source.

A graph on the vertices `0, ..., n - 1` is an array `g` of adjacency lists: the
entry `g[u]` is the list of out-neighbours of `u`. The distance array has one
entry per vertex; an entry `some (some d)` records that the vertex was reached
at distance `d`, and `some none` records that it has not been reached yet.

The search works level by level. Starting from the source `s` at distance 0, it
takes the frontier of the current level (the vertices found at the current
distance), looks at all their out-neighbours, and gives distance `level + 1` to
each neighbour not reached yet. The new vertices form the next frontier. The
search stops when the frontier is empty. The recursion of `bfsLevels` has no
fuel argument: it terminates because each call either lowers the number of
unreached vertices or, when all new neighbours are already reached, lowers the
frontier, as the definition makes precise. Proving termination is part of the
exercise.

`Walk g s v k` is the relation "there is a walk of length `k` from `s` to `v`"
(a sequence of edges); a shortest walk is a path, so a walk of length `d` to
`v` witnesses that the distance is at most `d`.

The theorems ask us to check that a recorded distance is realized by a walk
(soundness), that no walk is shorter than a recorded distance (optimality), and
that a vertex is left unreached exactly when no walk leads to it. Every theorem
below is left as `sorry`, and so is the termination argument of `bfsLevels`; the
complete development is in the matching proofs file.
-/

/-- `Walk g s v k`: there is a walk of length `k` from `s` to `v` in `g`, that is,
a sequence of `k` edges leading from `s` to `v`. -/
inductive Walk (g : Array (List Nat)) (s : Nat) : Nat → Nat → Prop
  | nil : Walk g s s 0
  | snoc {u v k : Nat} : Walk g s u k → v ∈ g[u]?.getD [] → Walk g s v (k + 1)

/-- Gives distance `ℓ + 1` to each vertex of the list `ns` that is still unreached,
and appends these vertices to `next`, in order. Returns the new `next` list and the
new distance array. -/
def bfsNeighbours (ℓ : Nat) : List Nat → List Nat → Array (Option Nat) →
    List Nat × Array (Option Nat)
  | [], next, dist => (next, dist)
  | w :: ws, next, dist =>
    if dist[w]? = some none then
      bfsNeighbours ℓ ws (next ++ [w]) (dist.setIfInBounds w (some (ℓ + 1)))
    else
      bfsNeighbours ℓ ws next dist

/-- Breadth-first search from a frontier at level `ℓ`: the out-neighbours of the
frontier vertices are assigned distance `ℓ + 1`, and the search goes on with the
newly found vertices as the next frontier. Returns the final distance array. -/
def bfsLevels (g : Array (List Nat)) : List Nat → Nat → Array (Option Nat) →
    Array (Option Nat)
  | [], _, dist => dist
  | u :: F, ℓ, dist =>
    match h : bfsNeighbours ℓ ((u :: F).flatMap (fun x => g[x]?.getD [])) [] dist with
    | (next, dist') => bfsLevels g next (ℓ + 1) dist'
termination_by frontier _ dist => frontier.length + dist.toList.countP (fun o => o.isNone)
decreasing_by sorry

/-- Breadth-first distances from the source `s`: the array starts with `s` at
distance `0` and every other vertex unreached, and the search fills it in. -/
def bfs (g : Array (List Nat)) (s : Nat) : Array (Option Nat) :=
  bfsLevels g [s] 0 ((Array.replicate g.size none).setIfInBounds s (some 0))

/-- Soundness: a recorded distance `d` for `v` is realized by a walk of length `d`
from `s` to `v`. -/
theorem bfs_walk (g : Array (List Nat)) (s v d : Nat)
    (h : (bfs g s)[v]? = some (some d)) : Walk g s v d := sorry

/-- Optimality: if `v` has recorded distance `d`, then no walk from `s` to `v` is
shorter than `d`. -/
theorem bfs_shortest (g : Array (List Nat)) (s v d : Nat)
    (h : (bfs g s)[v]? = some (some d)) (m : Nat) (hw : Walk g s v m) : d ≤ m := sorry

/-- A vertex of the graph is left unreached (`some none`) exactly when there is no
walk from `s` to it. -/
theorem bfs_none_iff (g : Array (List Nat)) (s v : Nat) (hv : v < g.size) :
    (bfs g s)[v]? = some none ↔ ¬ ∃ m, Walk g s v m := sorry
