/-!
# Tree traversal orders

A binary tree stores one natural number at each node. A traversal lists all the
stored values in some order. This file defines the three classic depth-first
traversals, each in two styles:

- recursively, as `preorder`, `inorder` and `postorder`;
- with an explicit stack of pending work, as `preorderStack`, `inorderStack`
  and `postorderStack`. The stack holds `Item`s: either a subtree still to be
  expanded, or a value ready to be output.

The stack-based functions are not structurally recursive, so their termination
is part of the exercise: the measure `totalWeight` must strictly decrease at
every step. The theorems at the end are to be proven: the stack-based versions
agree with the recursive ones, every traversal lists each node exactly once, the
three traversals are permutations of each other, and inorder traversal of a
mirrored tree is the reverse of the inorder traversal.
-/

/-- A binary tree of natural numbers. `nil` is the empty tree; `node l v r` is a
tree whose root stores the value `v`, with `l` as left subtree and `r` as right
subtree. -/
inductive Tree where
  | nil : Tree
  | node : Tree → Nat → Tree → Tree

/-- The number of nodes of a tree, counting every stored value once. -/
def size : Tree → Nat
  | .nil => 0
  | .node l _ r => size l + 1 + size r

/-- The mirror image of a tree, obtained by exchanging the left and right subtrees
at every node. The stored values stay where they are. -/
def mirror : Tree → Tree
  | .nil => .nil
  | .node l v r => .node (mirror r) v (mirror l)

/-- The preorder traversal: the value of a node comes before the values of both of
its subtrees, which are visited left to right. -/
def preorder : Tree → List Nat
  | .nil => []
  | .node l v r => v :: (preorder l ++ preorder r)

/-- The inorder traversal: the left subtree is visited first, then the value of the
node, then the right subtree. -/
def inorder : Tree → List Nat
  | .nil => []
  | .node l v r => inorder l ++ v :: inorder r

/-- The postorder traversal: the value of a node comes after the values of both of
its subtrees, which are visited left to right. -/
def postorder : Tree → List Nat
  | .nil => []
  | .node l v r => postorder l ++ postorder r ++ [v]

/-- The weight of a tree, a natural number used to measure the work left to do
when the stack-based traversals run. The empty tree weighs `1`, and a node weighs
more than its two subtrees taken together. -/
def weight : Tree → Nat
  | .nil => 1
  | .node l _ r => weight l + weight r + 3

/-- A pending task on the explicit stack of a traversal: a subtree still to be
expanded, or a value that has been determined and is ready to be output. -/
inductive Item where
  | tree : Tree → Item
  | value : Nat → Item

/-- The weight of a single pending task. A value weighs `1`. -/
def itemWeight : Item → Nat
  | .tree t => weight t
  | .value _ => 1

/-- The total weight of all pending tasks on the stack. -/
def totalWeight : List Item → Nat
  | [] => 0
  | x :: xs => itemWeight x + totalWeight xs

/-- Preorder traversal driven by an explicit stack. Expanding a node outputs its
value and then schedules its left and right subtrees, left one first. -/
def preorderStack : List Item → List Nat
  | [] => []
  | .tree .nil :: rest => preorderStack rest
  | .tree (.node l v r) :: rest => v :: preorderStack (.tree l :: .tree r :: rest)
  | .value v :: rest => v :: preorderStack rest
termination_by stack => totalWeight stack
decreasing_by all_goals sorry

/-- Inorder traversal driven by an explicit stack. Expanding a node schedules its
left subtree, then its own value, then its right subtree. -/
def inorderStack : List Item → List Nat
  | [] => []
  | .tree .nil :: rest => inorderStack rest
  | .tree (.node l v r) :: rest => inorderStack (.tree l :: .value v :: .tree r :: rest)
  | .value v :: rest => v :: inorderStack rest
termination_by stack => totalWeight stack
decreasing_by all_goals sorry

/-- Postorder traversal driven by an explicit stack. Expanding a node schedules its
left subtree, then its right subtree, then its own value. -/
def postorderStack : List Item → List Nat
  | [] => []
  | .tree .nil :: rest => postorderStack rest
  | .tree (.node l v r) :: rest => postorderStack (.tree l :: .tree r :: .value v :: rest)
  | .value v :: rest => v :: postorderStack rest
termination_by stack => totalWeight stack
decreasing_by all_goals sorry

/-- The preorder traversal computed with the explicit stack gives the same list as
the recursive preorder traversal. -/
theorem preorderStack_eq (t : Tree) : preorderStack [.tree t] = preorder t := by
  sorry

/-- The inorder traversal computed with the explicit stack gives the same list as
the recursive inorder traversal. -/
theorem inorderStack_eq (t : Tree) : inorderStack [.tree t] = inorder t := by
  sorry

/-- The postorder traversal computed with the explicit stack gives the same list as
the recursive postorder traversal. -/
theorem postorderStack_eq (t : Tree) : postorderStack [.tree t] = postorder t := by
  sorry

/-- The preorder traversal lists exactly `size t` values. -/
theorem length_preorder (t : Tree) : (preorder t).length = size t := by
  sorry

/-- The inorder traversal lists exactly `size t` values. -/
theorem length_inorder (t : Tree) : (inorder t).length = size t := by
  sorry

/-- The postorder traversal lists exactly `size t` values. -/
theorem length_postorder (t : Tree) : (postorder t).length = size t := by
  sorry

/-- The three traversals list the same values, each the same number of times: each
of preorder and postorder is a permutation of the inorder traversal. -/
theorem perm_traversals (t : Tree) :
    List.Perm (preorder t) (inorder t) ∧ List.Perm (inorder t) (postorder t) := by
  sorry

/-- Inorder traversal of the mirror image of a tree is the reverse of the inorder
traversal of the tree. -/
theorem inorder_mirror (t : Tree) : inorder (mirror t) = (inorder t).reverse := by
  sorry
