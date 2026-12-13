/-
Binary search trees of natural numbers: insertion, membership and deletion.

A binary tree stores one natural number at each internal node; its leaves are
empty. In a binary search tree, at every node the keys of the left subtree are
smaller than the key of the node, and the keys of the right subtree are larger.
Keys are therefore distinct in a binary search tree.

`Tree.insert` adds a key (adding a key already present changes nothing),
`Tree.member` tests whether a key is stored, and `Tree.delete` removes a key by
replacing the node with the smallest key of its right subtree when the node has
two children. `Tree.toList` lists the keys in in-order (left, root, right), and
`Tree.subtrees` lists the subtrees of a tree.

The theorems ask us to check that insertion and deletion keep the order condition
at every node, that insertion makes its key a member and does not change the answer
for other keys, that deleting a key removes it, and that the in-order list of a
tree satisfying the order condition at every node is strictly increasing. Every
theorem below is left as `sorry`; the complete development is in the matching
proofs file.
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

/-- Whether a key is stored in a tree, found by comparing the key with the root
and going left or right. -/
def Tree.member : Tree → Nat → Bool
  | .leaf, _ => false
  | .node l k r, x => if x < k then l.member x else if k < x then r.member x else true

/-- Inserts a key into a tree at the place where the search for it ends; a key that
is already present leaves the tree unchanged. -/
def Tree.insert : Tree → Nat → Tree
  | .leaf, x => .node .leaf x .leaf
  | .node l k r, x =>
    if x < k then .node (l.insert x) k r
    else if k < x then .node l k (r.insert x)
    else .node l k r

/-- Whether a tree is empty. -/
def Tree.isLeaf : Tree → Bool
  | .leaf => true
  | .node _ _ _ => false

/-- The smallest key of a tree, following left children; `0` for an empty tree. -/
def Tree.minKey : Tree → Nat
  | .leaf => 0
  | .node l k _ => if l.isLeaf then k else l.minKey

/-- Removes a key from a tree. A node whose key is removed is replaced by its left
subtree when the right subtree is empty, and otherwise by a node carrying the
smallest key of the right subtree, from which that key is removed. -/
def Tree.delete : Tree → Nat → Tree
  | .leaf, _ => .leaf
  | .node l k r, x =>
    if x < k then .node (l.delete x) k r
    else if k < x then .node l k (r.delete x)
    else if r.isLeaf then l
    else .node l r.minKey (r.delete r.minKey)

/-- The subtrees of a tree, each written as a node `Tree.node l k r`: the tree itself
comes first, followed by the subtrees of its left child and then of its right child.
The leaf has no subtrees. -/
def Tree.subtrees : Tree → List Tree
  | .leaf => []
  | .node l k r => .node l k r :: (l.subtrees ++ r.subtrees)

/-- Inserting a key into a tree whose nodes all have smaller keys on the left and larger
keys on the right gives a tree with the same property at every node. -/
theorem Tree.insert_keeps_order (t : Tree) (x : Nat)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ (t.insert x).subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) := sorry

/-- Deleting a key from a tree whose nodes all have smaller keys on the left and larger
keys on the right gives a tree with the same property at every node. -/
theorem Tree.delete_keeps_order (t : Tree) (x : Nat)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ (t.delete x).subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) := sorry

/-- A key is a member of the tree obtained by inserting it. -/
theorem Tree.member_insert_self (t : Tree) (x : Nat) : (t.insert x).member x = true := sorry

/-- Inserting a key does not change the membership answer for any other key. -/
theorem Tree.member_insert_ne (t : Tree) (x y : Nat) (h : y ≠ x) :
    (t.insert x).member y = t.member y := sorry

/-- After deleting a key from a tree whose nodes all have smaller keys on the left and
larger keys on the right, the key is no longer a member. -/
theorem Tree.member_delete_self (t : Tree) (x : Nat)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    (t.delete x).member x = false := sorry

/-- The in-order list of the keys of a tree whose nodes all have smaller keys on the
left and larger keys on the right is strictly increasing. -/
theorem Tree.toList_sorted (t : Tree)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    t.toList.Pairwise (· < ·) := sorry
