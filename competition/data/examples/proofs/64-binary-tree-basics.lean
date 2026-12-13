/-!
# Binary trees of natural numbers: basics (complete proofs)

Same definitions and theorem statements as the statements file, now proved.
The proofs are by structural induction on the tree. The bound on the size uses
the fact that the height of a node is one more than the larger height of its
two subtrees, so both subtrees fit under the bound `2 ^ (height - 1)`.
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
  induction t with
  | nil => rfl
  | node l v r ihl ihr => simp [mirror, ihl, ihr]

/-- Mirroring a tree does not change its number of nodes. -/
theorem size_mirror (t : Tree) : size (mirror t) = size t := by
  induction t with
  | nil => rfl
  | node l v r ihl ihr =>
    simp [mirror, size, ihl, ihr] <;> omega

/-- Mirroring a tree does not change its height. -/
theorem height_mirror (t : Tree) : height (mirror t) = height t := by
  induction t with
  | nil => rfl
  | node l v r ihl ihr =>
    simp [mirror, height, ihl, ihr] <;> omega

/-- A tree of height `h` has at most `2 ^ h - 1` nodes. -/
theorem size_le_two_pow_height (t : Tree) : size t ≤ 2 ^ height t - 1 := by
  induction t with
  | nil => simp [size, height]
  | node l v r ihl ihr =>
    have hl : 2 ^ height l ≤ 2 ^ max (height l) (height r) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hr : 2 ^ height r ≤ 2 ^ max (height l) (height r) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpl : 1 ≤ 2 ^ height l := Nat.one_le_two_pow
    have hpr : 1 ≤ 2 ^ height r := Nat.one_le_two_pow
    have hh : 2 ^ height (Tree.node l v r) = 2 ^ max (height l) (height r) * 2 := by
      rw [height, Nat.add_comm, Nat.pow_succ]
    simp only [size]
    omega
