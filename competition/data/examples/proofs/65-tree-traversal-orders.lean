/-!
# Tree traversal orders (complete proofs)

Same definitions and theorem statements as the statements file, now proved.

The stack-based traversals are proved to agree with the recursive ones through
a general lemma: running the stack on a task `tree t :: rest` outputs the
traversal of `t` followed by whatever the stack outputs on `rest`. This lemma is
proved by induction on `t`, generalizing over `rest`.

Termination of the stack machines uses `totalWeight`: each step replaces a task
by tasks of strictly smaller total weight.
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
decreasing_by all_goals simp [totalWeight, itemWeight, weight] <;> omega

/-- Inorder traversal driven by an explicit stack. Expanding a node schedules its
left subtree, then its own value, then its right subtree. -/
def inorderStack : List Item → List Nat
  | [] => []
  | .tree .nil :: rest => inorderStack rest
  | .tree (.node l v r) :: rest => inorderStack (.tree l :: .value v :: .tree r :: rest)
  | .value v :: rest => v :: inorderStack rest
termination_by stack => totalWeight stack
decreasing_by all_goals simp [totalWeight, itemWeight, weight] <;> omega

/-- Postorder traversal driven by an explicit stack. Expanding a node schedules its
left subtree, then its right subtree, then its own value. -/
def postorderStack : List Item → List Nat
  | [] => []
  | .tree .nil :: rest => postorderStack rest
  | .tree (.node l v r) :: rest => postorderStack (.tree l :: .tree r :: .value v :: rest)
  | .value v :: rest => v :: postorderStack rest
termination_by stack => totalWeight stack
decreasing_by all_goals simp [totalWeight, itemWeight, weight] <;> omega

/-- Running the preorder stack on a task `tree t` followed by `rest` outputs the
preorder traversal of `t`, followed by the output for `rest`. -/
theorem preorderStack_cons (t : Tree) (rest : List Item) :
    preorderStack (.tree t :: rest) = preorder t ++ preorderStack rest := by
  induction t generalizing rest with
  | nil => simp [preorderStack, preorder]
  | node l v r ihl ihr =>
    simp [preorderStack, preorder, ihl, ihr]

/-- Running the inorder stack on a task `tree t` followed by `rest` outputs the
inorder traversal of `t`, followed by the output for `rest`. -/
theorem inorderStack_cons (t : Tree) (rest : List Item) :
    inorderStack (.tree t :: rest) = inorder t ++ inorderStack rest := by
  induction t generalizing rest with
  | nil => simp [inorderStack, inorder]
  | node l v r ihl ihr =>
    simp [inorderStack, inorder, ihl, ihr]

/-- Running the postorder stack on a task `tree t` followed by `rest` outputs the
postorder traversal of `t`, followed by the output for `rest`. -/
theorem postorderStack_cons (t : Tree) (rest : List Item) :
    postorderStack (.tree t :: rest) = postorder t ++ postorderStack rest := by
  induction t generalizing rest with
  | nil => simp [postorderStack, postorder]
  | node l v r ihl ihr =>
    simp [postorderStack, postorder, ihl, ihr]

/-- The preorder traversal computed with the explicit stack gives the same list as
the recursive preorder traversal. -/
theorem preorderStack_eq (t : Tree) : preorderStack [.tree t] = preorder t := by
  simp [preorderStack_cons, preorderStack]

/-- The inorder traversal computed with the explicit stack gives the same list as
the recursive inorder traversal. -/
theorem inorderStack_eq (t : Tree) : inorderStack [.tree t] = inorder t := by
  simp [inorderStack_cons, inorderStack]

/-- The postorder traversal computed with the explicit stack gives the same list as
the recursive postorder traversal. -/
theorem postorderStack_eq (t : Tree) : postorderStack [.tree t] = postorder t := by
  simp [postorderStack_cons, postorderStack]

/-- The preorder traversal lists exactly `size t` values. -/
theorem length_preorder (t : Tree) : (preorder t).length = size t := by
  induction t with
  | nil => rfl
  | node l v r ihl ihr =>
    simp [preorder, size, ihl, ihr] <;> omega

/-- The inorder traversal lists exactly `size t` values. -/
theorem length_inorder (t : Tree) : (inorder t).length = size t := by
  induction t with
  | nil => rfl
  | node l v r ihl ihr =>
    simp [inorder, size, ihl, ihr] <;> omega

/-- The postorder traversal lists exactly `size t` values. -/
theorem length_postorder (t : Tree) : (postorder t).length = size t := by
  induction t with
  | nil => rfl
  | node l v r ihl ihr =>
    simp [postorder, size, ihl, ihr] <;> omega

/-- Preorder and inorder traversals are permutations of each other. -/
theorem perm_pre_in (t : Tree) : List.Perm (preorder t) (inorder t) := by
  induction t with
  | nil => exact List.Perm.refl _
  | node l v r ihl ihr =>
    exact (List.Perm.cons v (List.Perm.append ihl ihr)).trans List.perm_middle.symm

/-- Inorder and postorder traversals are permutations of each other. -/
theorem perm_in_post (t : Tree) : List.Perm (inorder t) (postorder t) := by
  induction t with
  | nil => exact List.Perm.refl _
  | node l v r ihl ihr =>
    simp only [inorder, postorder]
    rw [List.perm_iff_count] at ihl ihr ⊢
    intro a
    have hl := ihl a
    have hr := ihr a
    simp only [List.count_append, List.count_cons, List.count_nil]
    split <;> omega

/-- The three traversals list the same values, each the same number of times: each
of preorder and postorder is a permutation of the inorder traversal. -/
theorem perm_traversals (t : Tree) :
    List.Perm (preorder t) (inorder t) ∧ List.Perm (inorder t) (postorder t) :=
  ⟨perm_pre_in t, perm_in_post t⟩

/-- Inorder traversal of the mirror image of a tree is the reverse of the inorder
traversal of the tree. -/
theorem inorder_mirror (t : Tree) : inorder (mirror t) = (inorder t).reverse := by
  induction t with
  | nil => rfl
  | node l v r ihl ihr =>
    simp [mirror, inorder, ihl, ihr, List.reverse_append]
