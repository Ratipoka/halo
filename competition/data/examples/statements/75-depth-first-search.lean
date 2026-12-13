/-
Depth-first search on a directed graph, with a visited array.

A graph on the vertices `0, ..., n - 1` is an array `g` of adjacency lists: the
entry `g[u]` is the list of out-neighbours of `u`. The graph is well formed when
every neighbour is a valid vertex (`WellFormed`).

Depth-first search keeps a stack of vertices still to be explored and a visited
array of booleans, one per vertex. The top vertex of the stack is popped: if it
is not visited yet it is marked as visited and its out-neighbours are pushed on
the stack; otherwise it is discarded. The search ends when the stack is empty.
The result `dfs g s` is the visited array obtained from the source `s`.

The recursion of `dfsAux` has no fuel argument: it terminates because, at each
call, either the number of unvisited vertices decreases, or it stays the same
and the stack gets shorter. Proving this is part of the exercise.

`Reachable g s v` is the inductive relation "there is a path from `s` to `v`":
`s` is reachable from itself, and an out-neighbour of a reachable vertex is
reachable.

The theorems ask us to check that every vertex marked by the search is
reachable (soundness), and that every reachable vertex is marked (completeness,
for well formed graphs and a valid source). Every theorem below is left as
`sorry`, and so is the termination argument of `dfsAux`; the complete
development is in the matching proofs file.
-/

/-- A graph is well formed when every neighbour of every vertex is a valid vertex
index, that is, smaller than the number of vertices. -/
def WellFormed (g : Array (List Nat)) : Prop :=
  ∀ u (hu : u < g.size), ∀ v ∈ g[u], v < g.size

/-- One step-by-step run of depth-first search: the stack holds the vertices still
to explore, and the array holds the visited flags. -/
def dfsAux (g : Array (List Nat)) : List Nat → Array Bool → Array Bool
  | [], visited => visited
  | v :: rest, visited =>
    if visited[v]? = some false then
      dfsAux g ((g[v]?.getD []) ++ rest) (visited.setIfInBounds v true)
    else
      dfsAux g rest visited
termination_by stack visited => (visited.toList.countP (fun b => !b), stack.length)
decreasing_by all_goals sorry

/-- The visited array of a depth-first search from the source vertex `s`. -/
def dfs (g : Array (List Nat)) (s : Nat) : Array Bool :=
  dfsAux g [s] (Array.replicate g.size false)

/-- `Reachable g s v`: there is a path in `g` from `s` to `v`. -/
inductive Reachable (g : Array (List Nat)) (s : Nat) : Nat → Prop
  | refl : Reachable g s s
  | step {u v : Nat} : Reachable g s u → v ∈ g[u]?.getD [] → Reachable g s v

/-- Soundness: every vertex marked as visited by the search from `s` is reachable
from `s`. -/
theorem dfs_sound (g : Array (List Nat)) (s v : Nat)
    (h : (dfs g s)[v]? = some true) : Reachable g s v := sorry

/-- Completeness: in a well formed graph, every vertex reachable from a valid
source `s` is marked as visited by the search from `s`. -/
theorem dfs_complete (g : Array (List Nat)) (hg : WellFormed g) (s : Nat)
    (hs : s < g.size) (v : Nat) (hr : Reachable g s v) :
    (dfs g s)[v]? = some true := sorry
