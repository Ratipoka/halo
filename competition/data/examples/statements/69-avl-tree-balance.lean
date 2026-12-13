/-
AVL trees of natural numbers: insertion with rotations.

An AVL tree is a binary tree of natural numbers in which, at every node, the keys
of the left subtree are smaller than the key of the node, the keys of the right
subtree are larger, and the heights of the two subtrees differ by at most one.
The height of a tree is the number of nodes on a longest path from the root to an
empty subtree (`Tree.height`), and `Tree.size` counts the nodes. `Tree.subtrees`
lists the subtrees of a tree, each written as a node.

Insertion (`Tree.insert`) goes down the search path like an ordinary binary
search tree insertion; on the way back up, each node is rebuilt with
`Tree.balance`, which performs a single or double rotation when the two subtrees
differ by two in height. Rotations keep the keys in in-order.

The theorems ask us to check that insertion keeps the key order at every node,
keeps the height condition at every node, that the set of keys after an insertion
is the old set plus the new key, and that the height of such a tree is at most
`2 * log2 (size + 1)`. Every theorem below is left as `sorry`; the complete
development is in the matching proofs file.
-/

/-- A binary tree of natural numbers: the leaves are empty and each internal node
stores one key, with a left and a right subtree. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → Nat → Tree → Tree

/-- The keys of a tree, in in-order: the keys of the left subtree, then the root
key, then the keys of the right subtree. -/
def Tree.toList : Tree → List Nat
  | .leaf => []
  | .node l k r => l.toList ++ k :: r.toList

/-- The subtrees of a tree, each written as a node `Tree.node l k r`: the tree itself
comes first, followed by the subtrees of its left child and then of its right child.
The leaf has no subtrees. -/
def Tree.subtrees : Tree → List Tree
  | .leaf => []
  | .node l k r => .node l k r :: (l.subtrees ++ r.subtrees)

/-- The height of a tree: the number of nodes on a longest path from the root to an
empty subtree. -/
def Tree.height : Tree → Nat
  | .leaf => 0
  | .node l _ r => 1 + max l.height r.height

/-- The number of nodes of a tree. -/
def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

/-- Rebuilds a node from a left subtree `l`, a key `k` and a right subtree `r`, whose
heights may differ by two: when one side is too tall, a single rotation (if the
inner grandchild is not taller than the outer one) or a double rotation is made,
so that the result is balanced again. Keys are kept in in-order. -/
def Tree.balance (l : Tree) (k : Nat) (r : Tree) : Tree :=
  if r.height + 1 < l.height then
    match l with
    | .node ll lk lr =>
      if lr.height ≤ ll.height then .node ll lk (.node lr k r)
      else
        match lr with
        | .node lrl lrk lrr => .node (.node ll lk lrl) lrk (.node lrr k r)
        | .leaf => .node l k r
    | .leaf => .node l k r
  else if l.height + 1 < r.height then
    match r with
    | .node rl rk rr =>
      if rl.height ≤ rr.height then .node (.node l k rl) rk rr
      else
        match rl with
        | .node rll rlk rlr => .node (.node l k rll) rlk (.node rlr rk rr)
        | .leaf => .node l k r
    | .leaf => .node l k r
  else .node l k r

/-- AVL insertion of a key: the key goes to the place of an ordinary binary search
tree insertion, and every node on the way back up is rebuilt with `Tree.balance`.
A key that is already present leaves the tree unchanged. -/
def Tree.insert : Tree → Nat → Tree
  | .leaf, x => .node .leaf x .leaf
  | .node l k r, x =>
    if x < k then Tree.balance (l.insert x) k r
    else if k < x then Tree.balance l k (r.insert x)
    else .node l k r

/-- Inserting a key into a tree whose nodes all have smaller keys on the left and larger
keys on the right gives a tree with the same property at every node. -/
theorem Tree.insert_keeps_order (t : Tree) (x : Nat)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ (t.insert x).subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) := sorry

/-- Inserting a key into a tree whose nodes all have subtrees of heights differing by
at most one gives a tree with the same property at every node. -/
theorem Tree.insert_keeps_balance (t : Tree) (x : Nat)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1) :
    ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ (t.insert x).subtrees →
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 := sorry

/-- The set of keys after an insertion is the old set plus the new key. -/
theorem Tree.toList_insert (t : Tree) (x y : Nat) :
    y ∈ (t.insert x).toList ↔ y ∈ t.toList ∨ y = x := sorry

/-- The height of a tree whose nodes all have subtrees of heights differing by at most
one is at most twice the base-two logarithm of the number of its nodes plus one. -/
theorem Tree.height_le_log (t : Tree)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1) :
    t.height ≤ 2 * Nat.log2 (t.size + 1) := sorry
