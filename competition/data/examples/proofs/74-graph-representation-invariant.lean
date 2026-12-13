/-
Directed graphs on the vertices 0, 1, ..., n - 1, stored as adjacency lists:
complete proofs.

This file has the same definitions and theorem statements as the statements
file, now fully proved. The main tool is the behaviour of an edge update on the
list of edges. Writing the adjacency list of the modified vertex as a split
`take u ++ x :: drop (u + 1)`, the edge list changes by moving one new pair to the
front, so it stays a permutation of the old one with that pair added. Edge lists
are then folded over, and the neighbour lists are obtained by a filter on the
source vertex.
-/

/-- A directed graph given by adjacency lists: the entry at index `i` is the list
of out-neighbours of vertex `i`. -/
structure Graph where
  adj : Array (List Nat)

/-- A graph is well formed when every neighbour of every vertex is a valid vertex
index, that is, smaller than the number of vertices. -/
def Graph.Valid (g : Graph) : Prop :=
  ∀ i (h : i < g.adj.size), ∀ v ∈ g.adj[i], v < g.adj.size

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

/-- Splitting the edge list of a concatenation of adjacency lists. -/
theorem Graph.edgesFrom_append (A B : List (List Nat)) (i : Nat) :
    Graph.edgesFrom i (A ++ B) = Graph.edgesFrom i A ++ Graph.edgesFrom (i + A.length) B := by
  induction A generalizing i with
  | nil => simp [Graph.edgesFrom]
  | cons ns A ih =>
    have e : i + (A.length + 1) = i + 1 + A.length := by omega
    simp only [List.cons_append, Graph.edgesFrom, List.length_cons, ih]
    rw [e, List.append_assoc]

/-- Every edge produced from a list of adjacency lists starting at vertex `j`
has a source of at least `j`. -/
theorem Graph.edgesFrom_source_ge (L : List (List Nat)) (j : Nat) (e : Nat × Nat)
    (he : e ∈ Graph.edgesFrom j L) : j ≤ e.1 := by
  induction L generalizing j with
  | nil => simp [Graph.edgesFrom] at he
  | cons ns L ih =>
    rw [Graph.edgesFrom, List.mem_append] at he
    rcases he with h | h
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      exact Nat.le_refl j
    · have := ih (j + 1) h
      omega

/-- Every edge produced from a list of adjacency lists starting at vertex `j`
has a source smaller than `j` plus the length of the list. -/
theorem Graph.edgesFrom_source_lt (L : List (List Nat)) (j : Nat) (e : Nat × Nat)
    (he : e ∈ Graph.edgesFrom j L) : e.1 < j + L.length := by
  induction L generalizing j with
  | nil => simp [Graph.edgesFrom] at he
  | cons ns L ih =>
    rw [Graph.edgesFrom, List.mem_append] at he
    rcases he with h | h
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      simp
    · have := ih (j + 1) h
      simp only [List.length_cons]
      omega

/-- Every target produced from a list of adjacency lists is below `n`, provided all
neighbours in the lists are. -/
theorem Graph.edgesFrom_target_lt (n : Nat) (L : List (List Nat))
    (hL : ∀ ns ∈ L, ∀ v ∈ ns, v < n) (j : Nat) (e : Nat × Nat)
    (he : e ∈ Graph.edgesFrom j L) : e.2 < n := by
  induction L generalizing j with
  | nil => simp [Graph.edgesFrom] at he
  | cons ns L ih =>
    rw [Graph.edgesFrom, List.mem_append] at he
    rcases he with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact hL ns (List.mem_cons_self) v hv
    · exact ih (fun ns' hns' => hL ns' (List.mem_cons_of_mem _ hns')) (j + 1) h

/-- Listing the edges of the empty graph gives no edges. -/
theorem Graph.edgesFrom_replicate_nil (n j : Nat) :
    Graph.edgesFrom j (List.replicate n []) = [] := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Graph.edgesFrom, ih]
    simp

/-- Exchanging a neighbour at the front of one adjacency list moves a single edge
to the front of the edge list; the rest of the list is unchanged up to order. -/
theorem Graph.edgesFrom_swap (i : Nat) (A C : List (List Nat)) (b : List Nat) (v : Nat) :
    (Graph.edgesFrom i (A ++ (v :: b) :: C)).Perm
      ((i + A.length, v) :: Graph.edgesFrom i (A ++ b :: C)) := by
  rw [Graph.edgesFrom_append, Graph.edgesFrom_append]
  simp only [Graph.edgesFrom, List.map_cons, List.cons_append]
  exact List.perm_middle

/-- Adding a neighbour `v` to the adjacency list of an existing vertex `u` adds the
edge `(u, v)` to the edge list, up to order. -/
theorem Graph.edgesFrom_modify (L : List (List Nat)) (u v : Nat) (hu : u < L.length) :
    (Graph.edgesFrom 0 (L.modify u (fun ns => v :: ns))).Perm
      ((u, v) :: Graph.edgesFrom 0 L) := by
  have hsplit : L.take u ++ L[u] :: L.drop (u + 1) = L := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hlen : (L.take u).length = u := by
    simp
    omega
  have key := Graph.edgesFrom_swap 0 (L.take u) (L.drop (u + 1)) (L[u]) v
  rw [hlen, Nat.zero_add] at key
  have hL : Graph.edgesFrom 0 L = Graph.edgesFrom 0 (L.take u ++ L[u] :: L.drop (u + 1)) := by
    rw [hsplit]
  rw [hL, List.modify_eq_take_cons_drop hu]
  exact key

/-- Adding an edge between two existing vertices adds that edge to the edge list,
up to order. -/
theorem Graph.edges_addEdge (g : Graph) (u v : Nat) (hu : u < g.adj.size)
    (hv : v < g.adj.size) :
    ((g.addEdge u v).edges).Perm ((u, v) :: g.edges) := by
  have hc : u < g.adj.size ∧ v < g.adj.size := ⟨hu, hv⟩
  simp only [Graph.edges, Graph.addEdge, hc, and_self, ite_true]
  rw [Array.toList_modify]
  exact Graph.edgesFrom_modify g.adj.toList u v (by simpa using hu)

/-- The size of the graph does not change when an edge is added. -/
theorem Graph.size_addEdge (g : Graph) (u v : Nat) :
    (g.addEdge u v).adj.size = g.adj.size := by
  unfold Graph.addEdge
  split <;> simp

/-- The neighbour list of a vertex after adding an edge `u -> v` between existing
vertices: `v` is put in front of the list of `u` and the other lists are unchanged. -/
theorem Graph.nbrs_addEdge (g : Graph) (u v i : Nat) (hu : u < g.adj.size)
    (hv : v < g.adj.size) :
    ((g.addEdge u v).adj[i]?.getD []) =
      if u = i then v :: ((g.adj[i]?).getD []) else (g.adj[i]?).getD [] := by
  unfold Graph.addEdge
  have hc : u < g.adj.size ∧ v < g.adj.size := ⟨hu, hv⟩
  simp only [hc, and_self, ite_true]
  simp only [Array.getElem?_modify]
  split <;> simp_all

/-- Adding a sequence of edges whose endpoints are all valid vertices adds these
edges to the edge list, up to order. -/
theorem Graph.edges_foldl (es : List (Nat × Nat)) :
    ∀ g : Graph, (∀ e ∈ es, e.1 < g.adj.size ∧ e.2 < g.adj.size) →
      ((es.foldl (fun g e => g.addEdge e.1 e.2) g).edges).Perm (es ++ g.edges) := by
  induction es with
  | nil =>
    intro g _
    simp
  | cons e es ih =>
    intro g hg
    have he := hg e (by simp)
    have hsz : (g.addEdge e.1 e.2).adj.size = g.adj.size := Graph.size_addEdge g e.1 e.2
    have h1 := ih (g.addEdge e.1 e.2) (fun x hx => by
      rw [hsz]
      exact hg x (by simp [hx]))
    have h2 : ((g.addEdge e.1 e.2).edges).Perm (e :: g.edges) := by
      have := Graph.edges_addEdge g e.1 e.2 he.1 he.2
      simpa using this
    simp only [List.foldl_cons]
    refine h1.trans ?_
    refine (List.Perm.append_left es h2).trans ?_
    rw [List.cons_append]
    exact List.perm_middle

/-- Neighbour lists of a graph built from a sequence of edges, up to order: at each
vertex, the neighbours are the targets of the edges leaving that vertex. -/
theorem Graph.nbrs_foldl (es : List (Nat × Nat)) :
    ∀ (g : Graph) (i : Nat), (∀ e ∈ es, e.1 < g.adj.size ∧ e.2 < g.adj.size) →
      (((es.foldl (fun g e => g.addEdge e.1 e.2) g).adj[i]?.getD []).Perm
        (((es.filter (fun e => e.1 == i)).map (fun e => e.2)) ++ (g.adj[i]?.getD []))) := by
  induction es with
  | nil =>
    intro g i _
    simp
  | cons e es ih =>
    intro g i hg
    have he := hg e (by simp)
    have hsz : (g.addEdge e.1 e.2).adj.size = g.adj.size := Graph.size_addEdge g e.1 e.2
    have h1 := ih (g.addEdge e.1 e.2) i (fun x hx => by
      rw [hsz]
      exact hg x (by simp [hx]))
    rw [Graph.nbrs_addEdge g e.1 e.2 i he.1 he.2] at h1
    simp only [List.foldl_cons]
    by_cases h : e.1 = i
    · simp only [h, ite_true] at h1
      subst h
      simp only [List.filter_cons, beq_self_eq_true, ite_true, List.map_cons]
      refine h1.trans ?_
      rw [List.cons_append]
      exact List.perm_middle
    · simp only [h, ite_false] at h1
      have hb : (e.1 == i) = false := by simpa using h
      simp only [List.filter_cons, hb]
      exact h1

/-- For the adjacency lists of a sequence of edges starting at vertex `j`, the
targets of the edges leaving vertex `i` are the list at position `i - j`. -/
theorem Graph.filter_edgesFrom (L : List (List Nat)) (j i : Nat) (hji : j ≤ i) :
    ((Graph.edgesFrom j L).filter (fun e => e.1 == i)).map (fun e => e.2) =
      (L[i - j]?).getD [] := by
  induction L generalizing j with
  | nil => simp [Graph.edgesFrom]
  | cons ns L ih =>
    rw [Graph.edgesFrom, List.filter_append, List.map_append]
    by_cases hij : i = j
    · subst hij
      have hfirst : List.filter (fun e => e.1 == i) (ns.map (fun v => (i, v))) =
          ns.map (fun v => (i, v)) := by
        rw [List.filter_eq_self]
        intro a ha
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
        simp
      rw [hfirst]
      have hrest : List.filter (fun e => e.1 == i) (Graph.edgesFrom (i + 1) L) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        have := Graph.edgesFrom_source_ge L (i + 1) a ha
        simp
        omega
      rw [hrest]
      simp [List.map_map, Function.comp_def]
    · have hfirst : List.filter (fun e => e.1 == i) (ns.map (fun v => (j, v))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
        simp
        omega
      rw [hfirst]
      have := ih (j + 1) (by omega)
      have hidx : i - j = (i - (j + 1)) + 1 := by omega
      rw [hidx]
      simp only [List.map_nil, List.nil_append, List.getElem?_cons_succ]
      exact this

/-- Helper: adding a vertex keeps the graph well formed (`Graph.Valid`). -/
theorem Graph.addVertex_valid (g : Graph) (hg : g.Valid) : g.addVertex.Valid := by
  intro i hi w hw
  simp only [Graph.addVertex, Array.size_push] at hi hw ⊢
  rw [Array.getElem_push] at hw
  split at hw
  · have := hg i ‹_› w hw
    omega
  · simp at hw

/-- Helper: adding an edge keeps the graph well formed (`Graph.Valid`). -/
theorem Graph.addEdge_valid (g : Graph) (u v : Nat) (hg : g.Valid) :
    (g.addEdge u v).Valid := by
  unfold Graph.addEdge
  split
  · rename_i hc
    intro i hi w hw
    simp only [Array.size_modify] at hi ⊢
    rw [Array.getElem_modify] at hw
    split at hw
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hc.2
      · exact hg i hi w hw
    · exact hg i hi w hw
  · exact hg

/-- Helper: the well formed condition `Graph.Valid` is equivalent to the list form used
in the statements, that every neighbour of every adjacency list is below the number
of vertices. -/
theorem Graph.valid_iff (g : Graph) :
    g.Valid ↔ ∀ ns ∈ g.adj.toList, ∀ v ∈ ns, v < g.adj.size := by
  constructor
  · intro hg ns hns v hv
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hns)
    exact hg i hi v hv
  · intro hL i hi v hv
    exact hL g.adj[i] (Array.mem_toList_iff.mpr (Array.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)) v hv

/-- Adding a vertex keeps every neighbour index below the number of vertices, when
this holds before the addition. -/
theorem Graph.addVertex_neighbours_lt (g : Graph)
    (hg : ∀ ns ∈ g.adj.toList, ∀ v ∈ ns, v < g.adj.size) :
    ∀ ns ∈ g.addVertex.adj.toList, ∀ v ∈ ns, v < g.addVertex.adj.size :=
  (Graph.valid_iff g.addVertex).1 (Graph.addVertex_valid g ((Graph.valid_iff g).2 hg))

/-- Adding an edge keeps every neighbour index below the number of vertices, when
this holds before the addition. -/
theorem Graph.addEdge_neighbours_lt (g : Graph) (u v : Nat)
    (hg : ∀ ns ∈ g.adj.toList, ∀ w ∈ ns, w < g.adj.size) :
    ∀ ns ∈ (g.addEdge u v).adj.toList, ∀ w ∈ ns, w < (g.addEdge u v).adj.size :=
  (Graph.valid_iff (g.addEdge u v)).1 (Graph.addEdge_valid g u v ((Graph.valid_iff g).2 hg))

/-- The graph with `n` vertices and no edges has `n` vertices. -/
theorem Graph.size_empty (n : Nat) : (Graph.empty n).adj.size = n := by
  simp [Graph.empty]

/-- Edges of the empty graph. -/
theorem Graph.edges_empty (n : Nat) : (Graph.empty n).edges = [] := by
  simp [Graph.edges, Graph.empty, Graph.edgesFrom_replicate_nil]

/-- Building a graph from an edge list whose endpoints are all below `n` and then
listing its edges gives back the same edges, in a possibly different order. -/
theorem Graph.edges_ofEdges_perm (n : Nat) (es : List (Nat × Nat))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ((Graph.ofEdges n es).edges).Perm es := by
  unfold Graph.ofEdges
  have h := Graph.edges_foldl es (Graph.empty n) (by
    intro e he
    rw [Graph.size_empty]
    exact hes e he)
  rw [Graph.edges_empty, List.append_nil] at h
  exact h

/-- Listing the edges of a graph whose neighbour indices are all valid vertex indices,
and building a graph from them, gives back the same neighbour list at every vertex,
up to order. -/
theorem Graph.ofEdges_edges_perm (g : Graph)
    (hg : ∀ ns ∈ g.adj.toList, ∀ v ∈ ns, v < g.adj.size) (i : Nat) :
    ((Graph.ofEdges g.adj.size g.edges).adj[i]?.getD []).Perm (g.adj[i]?.getD []) := by
  unfold Graph.ofEdges
  have hes : ∀ e ∈ g.edges, e.1 < (Graph.empty g.adj.size).adj.size ∧
      e.2 < (Graph.empty g.adj.size).adj.size := by
    intro e he
    rw [Graph.size_empty]
    constructor
    · have := Graph.edgesFrom_source_lt g.adj.toList 0 e he
      simp at this
      simpa using this
    · exact Graph.edgesFrom_target_lt g.adj.size g.adj.toList hg 0 e he
  have h := Graph.nbrs_foldl g.edges (Graph.empty g.adj.size) i hes
  have hfilt : ((g.edges).filter (fun e => e.1 == i)).map (fun e => e.2) = (g.adj[i]?).getD [] := by
    unfold Graph.edges
    rw [Graph.filter_edgesFrom g.adj.toList 0 i (Nat.zero_le i)]
    simp
  have hempty : ((Graph.empty g.adj.size).adj[i]?.getD []) = [] := by
    simp [Graph.empty, Array.getElem?_replicate]
    split <;> simp
  rw [hfilt, hempty, List.append_nil] at h
  exact h
