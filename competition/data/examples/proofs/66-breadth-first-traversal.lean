/-!
# Breadth-first traversal of a binary tree (complete proofs)

Same definitions and theorem statements as the statements file, now proved.

Three facts about the queue drive the proofs.

- Values: the values output from a queue are a permutation of the preorder
  traversals of the trees in the queue (`forestValues`).
- Lower bound: if every entry of the queue has depth at least `m`, then every
  depth output from it is at least `m`.
- Layering: a queue is *layered* when its depths are non-decreasing and any two
  entries differ in depth by at most one. Layered queues produce non-decreasing
  depths, and processing the head of a layered queue gives a layered queue.

The induction principle `bfs.induct` generated from the recursive definition is
used for all three facts.
-/

/-- A binary tree of natural numbers. `nil` is the empty tree; `node l v r` is a
tree whose root stores the value `v`, with `l` as left subtree and `r` as right
subtree. -/
inductive Tree where
  | nil : Tree
  | node : Tree → Nat → Tree → Tree

/-- The preorder traversal: the value of a node comes before the values of both of
its subtrees, which are visited left to right. -/
def preorder : Tree → List Nat
  | .nil => []
  | .node l v r => v :: (preorder l ++ preorder r)

/-- The weight of a tree, a natural number used to measure the work left to do
in a traversal. The empty tree weighs `1`, and a node weighs more than its two
subtrees taken together. -/
def weight : Tree → Nat
  | .nil => 1
  | .node l _ r => weight l + weight r + 3

/-- The total weight of the trees waiting in a queue of `(depth, tree)` pairs. -/
def queueWeight : List (Nat × Tree) → Nat
  | [] => 0
  | (_, t) :: q => weight t + queueWeight q

/-- The weight of a concatenation of two queues is the sum of their weights. -/
theorem queueWeight_append (q₁ q₂ : List (Nat × Tree)) :
    queueWeight (q₁ ++ q₂) = queueWeight q₁ + queueWeight q₂ := by
  induction q₁ with
  | nil => simp [queueWeight]
  | cons x xs ih =>
    obtain ⟨d, t⟩ := x
    simp [queueWeight, ih] <;> omega

/-- Breadth-first traversal driven by a queue of `(depth, tree)` pairs. An empty
tree is dropped. A node outputs its `(depth, value)` pair and sends its two
subtrees to the back of the queue, one level deeper. -/
def bfs : List (Nat × Tree) → List (Nat × Nat)
  | [] => []
  | (_, .nil) :: q => bfs q
  | (d, .node l v r) :: q => (d, v) :: bfs (q ++ [(d + 1, l), (d + 1, r)])
termination_by queue => queueWeight queue
decreasing_by all_goals simp [queueWeight_append, queueWeight, weight] <;> omega

/-- The breadth-first traversal of a tree: the queue starts with the whole tree at
depth `0`. -/
def breadthFirst (t : Tree) : List (Nat × Nat) := bfs [(0, t)]

/-- The preorder traversals of all the trees in a queue, concatenated in queue
order. This is the list of values that the queue is still going to produce, up to
permutation. -/
def forestValues : List (Nat × Tree) → List Nat
  | [] => []
  | (_, t) :: q => preorder t ++ forestValues q

/-- The forest of values of a concatenation is the concatenation of the forests. -/
theorem forestValues_append (q₁ q₂ : List (Nat × Tree)) :
    forestValues (q₁ ++ q₂) = forestValues q₁ ++ forestValues q₂ := by
  induction q₁ with
  | nil => simp [forestValues]
  | cons x xs ih =>
    obtain ⟨d, t⟩ := x
    simp [forestValues, ih, List.append_assoc]

/-- A queue is layered when its depths are non-decreasing from front to back, and
any two of its entries have depths differing by at most one. -/
def Layered (Q : List (Nat × Tree)) : Prop :=
  List.Pairwise (fun a b => a.1 ≤ b.1) Q ∧ ∀ a ∈ Q, ∀ b ∈ Q, a.1 ≤ b.1 + 1

/-- A queue with a single entry is layered. -/
theorem layered_singleton (p : Nat × Tree) : Layered [p] := by
  refine ⟨by simp, ?_⟩
  intro a ha b hb
  simp at ha hb
  subst ha
  subst hb
  simp

/-- The tail of a layered queue is layered. -/
theorem layered_tail (p : Nat × Tree) (q : List (Nat × Tree)) (h : Layered (p :: q)) :
    Layered q := by
  obtain ⟨hpair, hwin⟩ := h
  exact ⟨(List.pairwise_cons.1 hpair).2,
    fun a ha b hb => hwin a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩

/-- When a node at depth `d` is removed from the front of a layered queue, the two
children it adds at depth `d + 1` and everything already queued lie at depths
between `d` and `d + 1`. -/
theorem new_depths (d : Nat) (l r : Tree) (v : Nat) (q : List (Nat × Tree))
    (h : Layered ((d, .node l v r) :: q)) :
    ∀ a ∈ q ++ [(d + 1, l), (d + 1, r)], d ≤ a.1 ∧ a.1 ≤ d + 1 := by
  obtain ⟨hpair, hwin⟩ := h
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · constructor
    · exact List.rel_of_pairwise_cons hpair ha
    · have := hwin a (List.mem_cons_of_mem _ ha) (d, .node l v r) (by simp)
      omega
  · simp at ha
    rcases ha with rfl | rfl <;> simp

/-- Removing the front node of a layered queue and appending its children gives a
layered queue. -/
theorem layered_step (d : Nat) (l r : Tree) (v : Nat) (q : List (Nat × Tree))
    (h : Layered ((d, .node l v r) :: q)) :
    Layered (q ++ [(d + 1, l), (d + 1, r)]) := by
  have hdep := new_depths d l r v q h
  have hq := layered_tail _ q h
  obtain ⟨hpair, _⟩ := h
  constructor
  · rw [List.pairwise_append]
    refine ⟨hq.1, by simp, ?_⟩
    intro a ha b hb
    have h1 := (hdep a (List.mem_append_left _ ha)).2
    simp at hb
    rcases hb with rfl | rfl <;> simp <;> omega
  · intro a ha b hb
    have h1 := hdep a ha
    have h2 := hdep b hb
    omega

/-- The values produced by a queue form a permutation of the forest of preorder
traversals of the queued trees. -/
theorem bfs_values_perm (Q : List (Nat × Tree)) :
    List.Perm ((bfs Q).map Prod.snd) (forestValues Q) := by
  induction Q using bfs.induct with
  | case1 => simp [bfs, forestValues]
  | case2 d q ih =>
    simp only [bfs, forestValues, preorder, List.nil_append]
    exact ih
  | case3 d l v r q ih =>
    have hfv : forestValues (q ++ [(d + 1, l), (d + 1, r)]) =
        forestValues q ++ (preorder l ++ preorder r) := by
      simp [forestValues_append, forestValues]
    simp only [bfs, List.map_cons, forestValues, preorder, List.cons_append]
    rw [hfv] at ih
    exact List.Perm.cons v (ih.trans List.perm_append_comm)

/-- Every depth output from a queue is at least `m`, when all the queued entries
have depth at least `m`. -/
theorem bfs_depth_lower (m : Nat) (Q : List (Nat × Tree)) (h : ∀ a ∈ Q, m ≤ a.1) :
    ∀ x ∈ (bfs Q).map Prod.fst, m ≤ x := by
  induction Q using bfs.induct with
  | case1 => simp [bfs]
  | case2 d q ih =>
    intro x hx
    simp only [bfs] at hx
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) x hx
  | case3 d l v r q ih =>
    intro x hx
    simp only [bfs, List.map_cons, List.mem_cons] at hx
    have hd : m ≤ d := h (d, .node l v r) (by simp)
    rcases hx with hx | hx
    · omega
    · have hnew : ∀ a ∈ q ++ [(d + 1, l), (d + 1, r)], m ≤ a.1 := by
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact h a (List.mem_cons_of_mem _ ha)
        · simp at ha
          rcases ha with rfl | rfl <;> simp <;> omega
      exact ih hnew x hx

/-- The depths produced by a layered queue are non-decreasing. -/
theorem bfs_depths_sorted (Q : List (Nat × Tree)) (hQ : Layered Q) :
    List.Pairwise (· ≤ ·) ((bfs Q).map Prod.fst) := by
  induction Q using bfs.induct with
  | case1 => simp [bfs]
  | case2 d q ih =>
    simp only [bfs]
    exact ih (layered_tail _ q hQ)
  | case3 d l v r q ih =>
    simp only [bfs, List.map_cons]
    rw [List.pairwise_cons]
    refine ⟨?_, ih (layered_step d l r v q hQ)⟩
    intro x hx
    exact bfs_depth_lower d _ (fun a ha => (new_depths d l r v q hQ a ha).1) x hx

/-- The values produced by the breadth-first traversal form a permutation of the
preorder traversal of the tree: every node is visited exactly once. -/
theorem breadthFirst_values_perm (t : Tree) :
    List.Perm ((breadthFirst t).map Prod.snd) (preorder t) := by
  have h := bfs_values_perm [(0, t)]
  simpa [breadthFirst, forestValues] using h

/-- The depths of the nodes produced by the breadth-first traversal are
non-decreasing, so that nodes appear level by level. -/
theorem breadthFirst_depths_sorted (t : Tree) :
    List.Pairwise (· ≤ ·) ((breadthFirst t).map Prod.fst) :=
  bfs_depths_sorted [(0, t)] (layered_singleton (0, t))
