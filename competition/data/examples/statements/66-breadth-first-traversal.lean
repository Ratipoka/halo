/-!
# Breadth-first traversal of a binary tree

A binary tree stores one natural number at each node. A breadth-first (level
order) traversal visits the nodes level by level: first the root, then its
children, then their children, and so on. It is implemented with a queue.

The queue holds pairs `(depth, tree)`: a subtree together with its depth, the
root having depth `0`. Processing an empty subtree removes it from the queue.
Processing a node outputs its value, paired with its depth, and appends its two
subtrees at the back of the queue with depth one larger. The output of the
traversal is therefore a list of pairs `(depth, value)`.

Termination is part of the exercise. The measure `queueWeight` counts the total
weight of the trees waiting in the queue and must strictly decrease at each step.

The theorems at the end are to be proven: the values produced by the traversal
form a permutation of the preorder traversal of the tree, and the depths of the
produced nodes are non-decreasing.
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

/-- Breadth-first traversal driven by a queue of `(depth, tree)` pairs. An empty
tree is dropped. A node outputs its `(depth, value)` pair and sends its two
subtrees to the back of the queue, one level deeper. -/
def bfs : List (Nat × Tree) → List (Nat × Nat)
  | [] => []
  | (_, .nil) :: q => bfs q
  | (d, .node l v r) :: q => (d, v) :: bfs (q ++ [(d + 1, l), (d + 1, r)])
termination_by queue => queueWeight queue
decreasing_by all_goals sorry

/-- The breadth-first traversal of a tree: the queue starts with the whole tree at
depth `0`. -/
def breadthFirst (t : Tree) : List (Nat × Nat) := bfs [(0, t)]

/-- The values produced by the breadth-first traversal form a permutation of the
preorder traversal of the tree: every node is visited exactly once. -/
theorem breadthFirst_values_perm (t : Tree) :
    List.Perm ((breadthFirst t).map Prod.snd) (preorder t) := by
  sorry

/-- The depths of the nodes produced by the breadth-first traversal are
non-decreasing, so that nodes appear level by level. -/
theorem breadthFirst_depths_sorted (t : Tree) :
    List.Pairwise (· ≤ ·) ((breadthFirst t).map Prod.fst) := by
  sorry
