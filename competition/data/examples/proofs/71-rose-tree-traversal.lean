/-
Rose trees: trees whose nodes have an arbitrary list of children; complete
proofs.

This file has the same definitions and theorem statements as the statements
file, now fully proved. The type is nested, so the proofs go through mutual
statements: one about a tree and one about its list of children, each proved by
recursion on the structure. The termination of `depth` is established by
checking that each child is strictly smaller in size than its parent node.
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
decreasing_by
  simp
  have := List.sizeOf_lt_of_mem c.2
  omega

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

/-- The sum of the sizes of a list of rose trees, written with `List.map`. -/
theorem Rose.sizeList_eq_sum (cs : List Rose) :
    Rose.sizeList cs = (cs.map Rose.size).sum := by
  induction cs with
  | nil => rfl
  | cons t ts ih =>
    simp only [Rose.sizeList, List.map_cons, List.sum_cons, ih]

/-- The size of a node is one plus the sum of the sizes of its children. -/
theorem Rose.size_node (v : Nat) (cs : List Rose) :
    (Rose.node v cs).size = 1 + (cs.map Rose.size).sum := by
  simp only [Rose.size]
  rw [Rose.sizeList_eq_sum]

mutual
/-- The preorder list of a rose tree has one entry for each node. -/
theorem Rose.preorder_length (t : Rose) : t.preorder.length = t.size := by
  match t with
  | .node v cs =>
    simp only [Rose.preorder, Rose.size, List.length_cons]
    rw [Rose.preorderList_length cs]
    omega

/-- The preorder list of a list of trees has one entry per node of all the trees
in the list (part two of the mutual argument). -/
theorem Rose.preorderList_length (cs : List Rose) :
    (Rose.preorderList cs).length = Rose.sizeList cs := by
  match cs with
  | [] => rfl
  | t :: ts =>
    simp only [Rose.preorderList, Rose.sizeList, List.length_append]
    rw [Rose.preorder_length t, Rose.preorderList_length ts]
end
