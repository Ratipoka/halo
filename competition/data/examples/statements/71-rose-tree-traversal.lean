/-
Rose trees: trees whose nodes have an arbitrary list of children.

A rose tree is a node holding a natural number and a list of subtrees. The type
is nested: the children are stored in a `List Rose`, so the recursion goes
through a list. The functions below are defined by mutual recursion on the
tree and on its list of children.

`Rose.size` counts the nodes. `Rose.depth` is the maximal number of nodes on a
path from the root to a leaf; its recursion goes through the children of a node
and is well-founded rather than structural, so its termination is part of the
exercise. `Rose.preorder` lists the stored values in depth-first preorder.

The theorems ask us to check the recursive characterization of the size and
that the preorder list has as many entries as the tree has nodes. Every theorem
below is left as `sorry`, and so is the termination argument of `depth`; the
complete development is in the matching proofs file.
-/

/-- A rose tree: a natural number at the root together with the list of its
child subtrees. -/
inductive Rose where
  | node : Nat → List Rose → Rose

mutual
/-- Number of nodes of a rose tree. -/
def Rose.size : Rose → Nat
  | .node _ cs => 1 + Rose.sizeList cs

/-- Total number of nodes in a list of rose trees. -/
def Rose.sizeList : List Rose → Nat
  | [] => 0
  | t :: ts => t.size + Rose.sizeList ts
end

/-- Depth of a rose tree: the maximal number of nodes on a path from the root
to a leaf. -/
def Rose.depth (t : Rose) : Nat :=
  match t with
  | .node _ cs => 1 + (cs.attach.map fun c => c.1.depth).foldr max 0
termination_by t
decreasing_by sorry

mutual
/-- Stored values of a rose tree in depth-first preorder: a node comes before
the values of its children, and the children are visited from left to right. -/
def Rose.preorder : Rose → List Nat
  | .node v cs => v :: Rose.preorderList cs

/-- Concatenation of the preorder lists of the trees in a list. -/
def Rose.preorderList : List Rose → List Nat
  | [] => []
  | t :: ts => t.preorder ++ Rose.preorderList ts
end

/-- The size of a node is one plus the sum of the sizes of its children. -/
theorem Rose.size_node (v : Nat) (cs : List Rose) :
    (Rose.node v cs).size = 1 + (cs.map Rose.size).sum := sorry

/-- The preorder list of a rose tree has one entry for each node. -/
theorem Rose.preorder_length (t : Rose) : t.preorder.length = t.size := sorry
