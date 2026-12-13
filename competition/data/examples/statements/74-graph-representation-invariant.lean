/-
Directed graphs on the vertices 0, 1, ..., n - 1, stored as adjacency lists.

A graph is a structure with one field, `adj`: an array whose entry `i` is the
list of the out-neighbours of vertex `i`. Its size is the number of vertices.
A neighbour index is a valid vertex index when it is smaller than the number of
vertices, so every neighbour in every adjacency list should be a valid index.

Operations:
* `Graph.addVertex` appends a new vertex without neighbours.
* `Graph.addEdge g u v` adds the directed edge `u -> v`; if `u` or `v` is not an
  existing vertex, nothing happens.
* `Graph.edges` lists all edges as pairs `(source, target)`, vertex by vertex.
* `Graph.ofEdges n es` builds the graph on `n` vertices by adding the edges of
  `es` one after the other.

The theorems ask us to check that adding a vertex or an edge keeps every neighbour
index a valid vertex index, that building a graph from an edge list gives back the
same edges up to order, and that converting a graph to its edge list and back gives
the same neighbour lists up to order. Every theorem below is left as `sorry`; the
complete development is in the matching proofs file.
-/

/-- A directed graph given by adjacency lists: the entry at index `i` is the list
of out-neighbours of vertex `i`. -/
structure Graph where
  adj : Array (List Nat)

/-- The graph with `n` vertices and no edges. -/
def Graph.empty (n : Nat) : Graph :=
  ⟨Array.replicate n []⟩

/-- Adds one new vertex, numbered by the previous number of vertices, with no
neighbours. -/
def Graph.addVertex (g : Graph) : Graph :=
  ⟨g.adj.push []⟩

/-- Adds the directed edge from `u` to `v` when both are existing vertices;
otherwise returns the graph unchanged. -/
def Graph.addEdge (g : Graph) (u v : Nat) : Graph :=
  if u < g.adj.size ∧ v < g.adj.size then ⟨g.adj.modify u (fun ns => v :: ns)⟩ else g

/-- Edges of a list of adjacency lists, where the first list belongs to the
vertex with the given number and the following lists to the following numbers. -/
def Graph.edgesFrom : Nat → List (List Nat) → List (Nat × Nat)
  | _, [] => []
  | i, ns :: rest => ns.map (fun v => (i, v)) ++ Graph.edgesFrom (i + 1) rest

/-- The edges of a graph, as pairs `(source, target)`, vertex by vertex. -/
def Graph.edges (g : Graph) : List (Nat × Nat) :=
  Graph.edgesFrom 0 g.adj.toList

/-- The graph on `n` vertices whose edges are the pairs of `es`. -/
def Graph.ofEdges (n : Nat) (es : List (Nat × Nat)) : Graph :=
  es.foldl (fun g e => g.addEdge e.1 e.2) (Graph.empty n)

/-- Adding a vertex keeps every neighbour index below the number of vertices, when
this holds before the addition. -/
theorem Graph.addVertex_neighbours_lt (g : Graph)
    (hg : ∀ ns ∈ g.adj.toList, ∀ v ∈ ns, v < g.adj.size) :
    ∀ ns ∈ g.addVertex.adj.toList, ∀ v ∈ ns, v < g.addVertex.adj.size := sorry

/-- Adding an edge keeps every neighbour index below the number of vertices, when
this holds before the addition. -/
theorem Graph.addEdge_neighbours_lt (g : Graph) (u v : Nat)
    (hg : ∀ ns ∈ g.adj.toList, ∀ w ∈ ns, w < g.adj.size) :
    ∀ ns ∈ (g.addEdge u v).adj.toList, ∀ w ∈ ns, w < (g.addEdge u v).adj.size := sorry

/-- Building a graph from an edge list whose endpoints are all below `n` and then
listing its edges gives back the same edges, in a possibly different order. -/
theorem Graph.edges_ofEdges_perm (n : Nat) (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ((Graph.ofEdges n es).edges).Perm es := sorry

/-- Listing the edges of a graph whose neighbour indices are all valid vertex indices,
and building a graph from them, gives back the same neighbour list at every vertex,
up to order. -/
theorem Graph.ofEdges_edges_perm (g : Graph)
    (hg : ∀ ns ∈ g.adj.toList, ∀ v ∈ ns, v < g.adj.size) (i : Nat) :
    ((Graph.ofEdges g.adj.size g.edges).adj[i]?.getD []).Perm (g.adj[i]?.getD []) := sorry
