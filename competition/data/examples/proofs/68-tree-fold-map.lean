/-
Folds and maps on binary trees of natural numbers: complete proofs.

This file has the same definitions and theorem statements as the statements
file, now fully proved. The laws of `map` are shown by structural induction on
the tree. For the fold-based quantities, the induction hypotheses are rewritten
with the fold-based definitions unfolded, and the goal closes by `omega`, since
the subtree values are treated as atoms.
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
theorem BTree.map_id (t : BTree) : t.map (fun x => x) = t := by
  induction t with
  | empty => rfl
  | node l v r ihl ihr =>
    simp [BTree.map, ihl, ihr]

/-- Mapping `g` and then `f` is the same as mapping the composition `f ∘ g` once. -/
theorem BTree.map_map (f g : Nat → Nat) (t : BTree) :
    (t.map g).map f = t.map (fun x => f (g x)) := by
  induction t with
  | empty => rfl
  | node l v r ihl ihr =>
    simp [BTree.map, ihl, ihr]

/-- The fold-based node count agrees with the direct one. -/
theorem BTree.sizeFold_eq (t : BTree) : t.sizeFold = t.size := by
  induction t with
  | empty => rfl
  | node l v r ihl ihr =>
    simp only [BTree.sizeFold, BTree.fold, BTree.size] at ihl ihr ⊢
    omega

/-- The fold-based sum agrees with the direct one. -/
theorem BTree.sumFold_eq (t : BTree) : t.sumFold = t.sum := by
  induction t with
  | empty => rfl
  | node l v r ihl ihr =>
    simp only [BTree.sumFold, BTree.fold, BTree.sum] at ihl ihr ⊢
    omega

/-- The fold-based height agrees with the direct one. -/
theorem BTree.heightFold_eq (t : BTree) : t.heightFold = t.height := by
  induction t with
  | empty => rfl
  | node l v r ihl ihr =>
    simp only [BTree.heightFold, BTree.fold, BTree.height] at ihl ihr ⊢
    omega
