/-
Folds and maps on binary trees of natural numbers.

A binary tree stores a natural number at every internal node and is empty at
its leaves. `BTree.fold` is the standard fold: it gives a value for the empty
tree and combines the two folded subtrees with the stored value at each node.
`BTree.map` applies a function to every stored value and keeps the shape of the
tree.

Three quantities (number of nodes, sum of the stored values, height) are written
twice: once by direct recursion and once as an instance of `BTree.fold`. Since
a fold over this concrete tree produces a natural number, the fold-based
definitions are stated with result type `Nat`.

The theorems ask us to check the laws of `map` (identity and composition) and
that the fold-based definitions agree with the direct ones. Every theorem below
is left as `sorry`; the complete development is in the matching proofs file.
-/

/-- Binary tree with a natural number stored at each internal node; the leaves
are `empty`. -/
inductive BTree where
  | empty : BTree
  | node : BTree → Nat → BTree → BTree

/-- Fold over a tree: `base` is the result for the empty tree, and `combine l v r`
is the result for a node whose left subtree folds to `l`, whose right subtree
folds to `r`, and whose stored value is `v`. -/
def BTree.fold (base : Nat) (combine : Nat → Nat → Nat → Nat) : BTree → Nat
  | .empty => base
  | .node l v r => combine (BTree.fold base combine l) v (BTree.fold base combine r)

/-- Applies `f` to every stored value and keeps the shape of the tree. -/
def BTree.map (f : Nat → Nat) : BTree → BTree
  | .empty => .empty
  | .node l v r => .node (BTree.map f l) (f v) (BTree.map f r)

/-- Number of nodes of a tree, by direct recursion. -/
def BTree.size : BTree → Nat
  | .empty => 0
  | .node l _ r => BTree.size l + 1 + BTree.size r

/-- Sum of all stored values, by direct recursion. -/
def BTree.sum : BTree → Nat
  | .empty => 0
  | .node l v r => BTree.sum l + v + BTree.sum r

/-- Height of a tree, counted as the number of nodes on a longest path from the
root down to an empty subtree, by direct recursion. -/
def BTree.height : BTree → Nat
  | .empty => 0
  | .node l _ r => 1 + max (BTree.height l) (BTree.height r)

/-- Number of nodes, expressed as a fold. -/
def BTree.sizeFold (t : BTree) : Nat :=
  t.fold 0 (fun l _ r => l + 1 + r)

/-- Sum of the stored values, expressed as a fold. -/
def BTree.sumFold (t : BTree) : Nat :=
  t.fold 0 (fun l v r => l + v + r)

/-- Height, expressed as a fold. -/
def BTree.heightFold (t : BTree) : Nat :=
  t.fold 0 (fun l _ r => 1 + max l r)

/-- Mapping the identity function over a tree gives back the same tree. -/
theorem BTree.map_id (t : BTree) : t.map (fun x => x) = t := sorry

/-- Mapping `g` and then `f` is the same as mapping the composition `f ∘ g` once. -/
theorem BTree.map_map (f g : Nat → Nat) (t : BTree) :
    (t.map g).map f = t.map (fun x => f (g x)) := sorry

/-- The fold-based node count agrees with the direct one. -/
theorem BTree.sizeFold_eq (t : BTree) : t.sizeFold = t.size := sorry

/-- The fold-based sum agrees with the direct one. -/
theorem BTree.sumFold_eq (t : BTree) : t.sumFold = t.sum := sorry

/-- The fold-based height agrees with the direct one. -/
theorem BTree.heightFold_eq (t : BTree) : t.heightFold = t.height := sorry
