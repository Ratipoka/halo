/-!
# Binary trees of natural numbers: basics

A binary tree is either empty (`nil`) or a node carrying a natural number,
together with a left subtree and a right subtree. This file defines the basic
measures of such trees (number of nodes, height, values of the leaves) and the
mirror image, which swaps the left and right subtrees at every node.

The theorems at the end are to be proven: mirroring is an involution, it
preserves the number of nodes and the height, and a tree of height `h` has at
most `2 ^ h - 1` nodes.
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

/-- The height of a tree: the length of the longest path from the root down to an
empty subtree. The empty tree has height `0`, and a single node has height `1`. -/
def height : Tree → Nat
  | .nil => 0
  | .node l _ r => 1 + max (height l) (height r)

/-- The mirror image of a tree, obtained by exchanging the left and right subtrees
at every node. The stored values stay where they are. -/
def mirror : Tree → Tree
  | .nil => .nil
  | .node l v r => .node (mirror r) v (mirror l)

/-- The values stored in the leaves of a tree, where a leaf is a node whose two
subtrees are both empty. The values are listed from left to right. -/
def leaves : Tree → List Nat
  | .nil => []
  | .node .nil v .nil => [v]
  | .node l _ r => leaves l ++ leaves r

/-- Mirroring a tree twice gives back the original tree. -/
theorem mirror_mirror (t : Tree) : mirror (mirror t) = t := by
  sorry

/-- Mirroring a tree does not change its number of nodes. -/
theorem size_mirror (t : Tree) : size (mirror t) = size t := by
  sorry

/-- Mirroring a tree does not change its height. -/
theorem height_mirror (t : Tree) : height (mirror t) = height t := by
  sorry

/-- A tree of height `h` has at most `2 ^ h - 1` nodes. -/
theorem size_le_two_pow_height (t : Tree) : size t ≤ 2 ^ height t - 1 := by
  sorry
