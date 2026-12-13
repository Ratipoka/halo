/-
Red-black trees of natural numbers, with Okasaki's functional insertion.

A red-black tree is a binary tree of natural numbers whose nodes carry a color, red
or black; empty subtrees (leaves) are black. Its keys are in search-tree order: at
every node, the keys of the left subtree are smaller than the key of the node, and
the keys of the right subtree are larger. The coloring obeys the following rules:
the root is black, a red node has only black children (no red node has a red child),
and every path from the root to an empty subtree contains the same number of black
nodes.

Insertion follows Okasaki: a new red leaf is added at the place of an ordinary
binary search tree insertion, the nodes on the way back up are rebuilt with
`RBTree.balance`, which removes a red node with a red child by a local
restructuring, and finally the root is recolored black (`RBTree.insert`).
`RBTree.bh` counts the black nodes on the leftmost path from a node to an empty
subtree, and `RBTree.subtrees` lists the subtrees of a tree, each written as a node.

The theorems ask us to check that insertion produces a black root, removes all
red-red pairs, keeps the same number of black nodes on all paths, keeps the key order
at every node, and that the set of keys after insertion is the old set plus the new
key. Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- The two colors of a red-black tree node. -/
inductive Color where
  | red : Color
  | black : Color
  deriving DecidableEq

/-- A binary tree of natural numbers whose nodes carry a color; the leaves are empty
and count as black. -/
inductive RBTree where
  | leaf : RBTree
  | node : Color → RBTree → Nat → RBTree → RBTree

/-- The color of the root of a tree; an empty tree is black. -/
def RBTree.color : RBTree → Color
  | .leaf => .black
  | .node c _ _ _ => c

/-- The keys of a tree, in in-order. -/
def RBTree.toList : RBTree → List Nat
  | .leaf => []
  | .node _ l k r => l.toList ++ k :: r.toList

/-- The subtrees of a tree, each written as a node `RBTree.node c l k r`: the tree itself
comes first, followed by the subtrees of its left child and then of its right child.
The leaf has no subtrees. -/
def RBTree.subtrees : RBTree → List RBTree
  | .leaf => []
  | .node c l k r => .node c l k r :: (l.subtrees ++ r.subtrees)

/-- The number of black nodes on the leftmost path from the root down to an empty
subtree (the empty subtree itself is counted as a black node). -/
def RBTree.bh : RBTree → Nat
  | .leaf => 0
  | .node c l _ _ => l.bh + (if c = .black then 1 else 0)

/-- Okasaki's balance: a black node with a red child that has a red child is
restructured into a red node with two black children. The four configurations are
the four possible positions of the two red nodes. Other nodes are kept. -/
def RBTree.balance : Color → RBTree → Nat → RBTree → RBTree
  | .black, .node .red (.node .red a x b) y c, z, d =>
    .node .red (.node .black a x b) y (.node .black c z d)
  | .black, .node .red a x (.node .red b y c), z, d =>
    .node .red (.node .black a x b) y (.node .black c z d)
  | .black, a, x, .node .red (.node .red b y c) z d =>
    .node .red (.node .black a x b) y (.node .black c z d)
  | .black, a, x, .node .red b y (.node .red c z d) =>
    .node .red (.node .black a x b) y (.node .black c z d)
  | c, l, k, r => .node c l k r

/-- Insertion of a key into a tree before the final recoloring: the new key is
placed as a red leaf, and each node on the way back up is rebuilt with
`RBTree.balance`. A key already present leaves the tree unchanged. -/
def RBTree.ins : RBTree → Nat → RBTree
  | .leaf, x => .node .red .leaf x .leaf
  | .node c l k r, x =>
    if x < k then RBTree.balance c (l.ins x) k r
    else if k < x then RBTree.balance c l k (r.ins x)
    else .node c l k r

/-- Recolors the root of a nonempty tree black. -/
def RBTree.makeBlack : RBTree → RBTree
  | .leaf => .leaf
  | .node _ l k r => .node .black l k r

/-- Okasaki insertion: insert the key, then recolor the root black. -/
def RBTree.insert (t : RBTree) (x : Nat) : RBTree :=
  RBTree.makeBlack (RBTree.ins t x)

/-- After an insertion the root is black. -/
theorem RBTree.insert_color (t : RBTree) (x : Nat) : (t.insert x).color = .black := sorry

/-- Inserting a key into a tree whose nodes all have smaller keys on the left and larger
keys on the right gives a tree with the same property at every node. -/
theorem RBTree.insert_keeps_order (t : RBTree) (x : Nat)
    (h : ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ (t.insert x).subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) := sorry

/-- Inserting into a tree with a black root, in which no red node has a red child and the
two subtrees of every node have equal black counts, gives a tree in which no red node has
a red child. -/
theorem RBTree.insert_no_red_child (t : RBTree) (x : Nat)
    (hroot : t.color = .black) (hrr : ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      (c = .red → l.color = .black ∧ r.color = .black)) (hbb : ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      l.bh = r.bh) :
    ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ (t.insert x).subtrees →
      (c = .red → l.color = .black ∧ r.color = .black) := sorry

/-- Inserting into a tree with a black root, in which no red node has a red child and the
two subtrees of every node have equal black counts, gives a tree in which the two subtrees
of every node again have equal black counts. -/
theorem RBTree.insert_same_black_height (t : RBTree) (x : Nat)
    (hroot : t.color = .black) (hrr : ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      (c = .red → l.color = .black ∧ r.color = .black)) (hbb : ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      l.bh = r.bh) :
    ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ (t.insert x).subtrees →
      l.bh = r.bh := sorry

/-- The set of keys after an insertion is the old set plus the new key. -/
theorem RBTree.toList_insert (t : RBTree) (x y : Nat) :
    y ∈ (t.insert x).toList ↔ y ∈ t.toList ∨ y = x := sorry
