/-
Binary search trees of natural numbers: complete proofs.

This file has the same definitions and theorem statements as the statements
file, now fully proved. The main tool is the in-order list `Tree.toList`: its
membership is described by the key structure of the tree, and for a search tree
the in-order list is sorted, so the bounds on the left and right subtrees are
enough to conclude. Helper lemmas describe the in-order list after insertion,
the smallest key of a tree, and the deletion of a key; they are proved by
structural induction on the tree, using equations for `Tree.insert` and
`Tree.delete` on each of the three comparison cases.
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

/-- Binary search tree: the keys of the left subtree of each node are smaller than
its key, the keys of the right subtree are larger, and the subtrees are binary
search trees too. -/
def Tree.isBST : Tree → Prop
  | .leaf => True
  | .node l k r => (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) ∧ l.isBST ∧ r.isBST

/-- A tree is a binary search tree exactly when the explicit node condition holds at
every node of the tree. -/
theorem Tree.isBST_iff_nodes (t : Tree) :
    t.isBST ↔ ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) := by
  induction t with
  | leaf => simp [Tree.isBST, Tree.subtrees]
  | node l k r ihl ihr =>
    constructor
    · intro hB l' k' r' hmem
      obtain ⟨hlk, hkr, hbl, hbr⟩ := id hB
      simp only [Tree.subtrees, List.mem_cons, List.mem_append] at hmem
      rcases hmem with hmem | hmem | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := Tree.node.inj hmem
        exact ⟨hlk, hkr⟩
      · exact (ihl.mp hbl) l' k' r' hmem
      · exact (ihr.mp hbr) l' k' r' hmem
    · intro h
      have hroot := h l k r (by simp [Tree.subtrees])
      simp only [Tree.isBST]
      refine ⟨hroot.1, hroot.2, ihl.mpr ?_, ihr.mpr ?_⟩
      · intro l' k' r' hmem
        exact h l' k' r' (by simp [Tree.subtrees, hmem])
      · intro l' k' r' hmem
        exact h l' k' r' (by simp [Tree.subtrees, hmem])

/-- The in-order list of an empty tree is empty. -/
theorem Tree.isLeaf_toList (t : Tree) (h : t.isLeaf = true) : t.toList = [] := by
  cases t with
  | leaf => rfl
  | node l k r => simp [Tree.isLeaf] at h

/-- The smallest key of a nonempty tree is one of its keys. -/
theorem Tree.minKey_mem (t : Tree) (h : t.isLeaf = false) : t.minKey ∈ t.toList := by
  induction t with
  | leaf => simp [Tree.isLeaf] at h
  | node l k r ihl _ =>
    by_cases hl : l.isLeaf = true
    · simp [Tree.minKey, hl, Tree.toList, Tree.isLeaf_toList l hl]
    · have hl' : l.isLeaf = false := by simpa using hl
      have hi := ihl hl'
      simp [Tree.minKey, hl', Tree.toList, hi]

/-- In a search tree the smallest key is at most every key of the tree. -/
theorem Tree.minKey_le (t : Tree) (h : t.isBST) : ∀ y ∈ t.toList, t.minKey ≤ y := by
  induction t with
  | leaf =>
    intro y hy
    simp [Tree.toList] at hy
  | node l k r ihl ihr =>
    obtain ⟨hlk, hkr, hbl, hbr⟩ := id h
    intro y hy
    by_cases hl : l.isLeaf = true
    · have hnil := Tree.isLeaf_toList l hl
      have hmk : (Tree.node l k r).minKey = k := by simp [Tree.minKey, hl]
      rw [hmk]
      have hy' : y = k ∨ y ∈ r.toList := by simpa [Tree.toList, hnil] using hy
      rcases hy' with hy' | hy'
      · rw [hy']
        exact Nat.le_refl _
      · exact Nat.le_of_lt (hkr y hy')
    · have hl' : l.isLeaf = false := by simpa using hl
      have hmk : (Tree.node l k r).minKey = l.minKey := by simp [Tree.minKey, hl']
      rw [hmk]
      have hmin := hlk _ (Tree.minKey_mem l hl')
      have hy' : y ∈ l.toList ∨ y = k ∨ y ∈ r.toList := by simpa [Tree.toList] using hy
      rcases hy' with hy' | hy' | hy'
      · exact ihl hbl y hy'
      · rw [hy']
        exact Nat.le_of_lt hmin
      · have := hkr y hy'
        omega

/-- Membership in the in-order list after insertion: the new list has the keys of
the old one plus the inserted key. -/
theorem Tree.mem_insert_toList (t : Tree) (x : Nat) :
    ∀ y : Nat, y ∈ (t.insert x).toList ↔ y ∈ t.toList ∨ y = x := by
  induction t with
  | leaf =>
    intro y
    simp [Tree.insert, Tree.toList]
  | node l k r ihl ihr =>
    intro y
    by_cases hxk : x < k
    · have e : (Tree.node l k r).insert x = Tree.node (l.insert x) k r := by
        simp [Tree.insert, hxk]
      rw [e]
      simp [Tree.toList, List.mem_append, List.mem_cons, ihl y, or_comm, or_left_comm, or_assoc]
    · by_cases hkx : k < x
      · have e : (Tree.node l k r).insert x = Tree.node l k (r.insert x) := by
          simp [Tree.insert, hxk, hkx]
        rw [e]
        simp [Tree.toList, List.mem_append, List.mem_cons, ihr y, or_comm, or_left_comm]
      · have e : (Tree.node l k r).insert x = Tree.node l k r := by
          simp [Tree.insert, hxk, hkx]
        rw [e]
        have hxeq : x = k := by omega
        constructor
        · intro h1
          exact Or.inl h1
        · rintro (h1 | h1)
          · exact h1
          · rw [h1, hxeq]
            simp [Tree.toList]

/-- Inserting a key into a binary search tree gives a binary search tree. -/
theorem Tree.insert_isBST (t : Tree) (x : Nat) (h : t.isBST) : (t.insert x).isBST := by
  induction t with
  | leaf =>
    simp [Tree.insert, Tree.isBST, Tree.toList]
  | node l k r ihl ihr =>
    obtain ⟨hlk, hkr, hbl, hbr⟩ := id h
    by_cases hxk : x < k
    · have e : (Tree.node l k r).insert x = Tree.node (l.insert x) k r := by
        simp [Tree.insert, hxk]
      rw [e]
      simp only [Tree.isBST]
      refine ⟨?_, hkr, ihl hbl, hbr⟩
      intro y hy
      rcases (Tree.mem_insert_toList l x y).mp hy with hy' | hy'
      · exact hlk y hy'
      · rw [hy']
        exact hxk
    · by_cases hkx : k < x
      · have e : (Tree.node l k r).insert x = Tree.node l k (r.insert x) := by
          simp [Tree.insert, hxk, hkx]
        rw [e]
        simp only [Tree.isBST]
        refine ⟨hlk, ?_, hbl, ihr hbr⟩
        intro y hy
        rcases (Tree.mem_insert_toList r x y).mp hy with hy' | hy'
        · exact hkr y hy'
        · rw [hy']
          exact hkx
      · have e : (Tree.node l k r).insert x = Tree.node l k r := by
          simp [Tree.insert, hxk, hkx]
        rw [e]
        exact h

/-- A key is a member of the tree obtained by inserting it. -/
theorem Tree.member_insert_self (t : Tree) (x : Nat) : (t.insert x).member x = true := by
  induction t with
  | leaf => simp [Tree.insert, Tree.member]
  | node l k r ihl ihr =>
    by_cases hxk : x < k
    · have e : (Tree.node l k r).insert x = Tree.node (l.insert x) k r := by
        simp [Tree.insert, hxk]
      rw [e]
      simp [Tree.member, hxk, ihl]
    · by_cases hkx : k < x
      · have e : (Tree.node l k r).insert x = Tree.node l k (r.insert x) := by
          simp [Tree.insert, hxk, hkx]
        rw [e]
        simp [Tree.member, hxk, hkx, ihr]
      · have e : (Tree.node l k r).insert x = Tree.node l k r := by
          simp [Tree.insert, hxk, hkx]
        rw [e]
        simp [Tree.member, hxk, hkx]

/-- Inserting a key does not change the membership answer for any other key. -/
theorem Tree.member_insert_ne (t : Tree) (x y : Nat) (h : y ≠ x) :
    (t.insert x).member y = t.member y := by
  induction t with
  | leaf =>
    by_cases hyx : y < x
    · simp [Tree.insert, Tree.member, hyx]
    · by_cases hxy : x < y
      · simp [Tree.insert, Tree.member, hyx, hxy]
      · exfalso
        exact h (by omega)
  | node l k r ihl ihr =>
    by_cases hxk : x < k
    · have e : (Tree.node l k r).insert x = Tree.node (l.insert x) k r := by
        simp [Tree.insert, hxk]
      rw [e]
      by_cases hyk : y < k
      · simp [Tree.member, hyk, ihl]
      · by_cases hky : k < y
        · simp [Tree.member, hyk, hky]
        · simp [Tree.member, hyk, hky]
    · by_cases hkx : k < x
      · have e : (Tree.node l k r).insert x = Tree.node l k (r.insert x) := by
          simp [Tree.insert, hxk, hkx]
        rw [e]
        by_cases hyk : y < k
        · simp [Tree.member, hyk]
        · by_cases hky : k < y
          · simp [Tree.member, hyk, hky, ihr]
          · simp [Tree.member, hyk, hky]
      · have e : (Tree.node l k r).insert x = Tree.node l k r := by
          simp [Tree.insert, hxk, hkx]
        rw [e]

/-- For a search tree, membership in the tree is membership of the key in the
in-order list. -/
theorem Tree.member_iff (t : Tree) (y : Nat) (h : t.isBST) :
    t.member y = true ↔ y ∈ t.toList := by
  induction t with
  | leaf => simp [Tree.member, Tree.toList]
  | node l k r ihl ihr =>
    obtain ⟨hlk, hkr, hbl, hbr⟩ := id h
    by_cases hyk : y < k
    · have hm : (Tree.node l k r).member y = l.member y := by simp [Tree.member, hyk]
      have hmem : y ∈ (Tree.node l k r).toList ↔ y ∈ l.toList := by
        have hk : y ≠ k := fun e => by omega
        have hr : y ∉ r.toList := fun hr' => by
          have := hkr y hr'
          omega
        simp [Tree.toList, hk, hr]
      rw [hm, hmem]
      exact ihl hbl
    · by_cases hky : k < y
      · have hm : (Tree.node l k r).member y = r.member y := by
          simp [Tree.member, hyk, hky]
        have hmem : y ∈ (Tree.node l k r).toList ↔ y ∈ r.toList := by
          have hk : y ≠ k := fun e => by omega
          have hl : y ∉ l.toList := fun hl' => by
            have := hlk y hl'
            omega
          simp [Tree.toList, hk, hl]
        rw [hm, hmem]
        exact ihr hbr
      · have hyeq : y = k := by omega
        rw [hyeq]
        simp [Tree.member, Tree.toList]

/-- Deleting a key takes out keys only: the in-order list after deletion is part of
the old one. -/
theorem Tree.delete_toList_subset (t : Tree) :
    ∀ x y : Nat, y ∈ (t.delete x).toList → y ∈ t.toList := by
  induction t with
  | leaf =>
    intro x y hy
    simp [Tree.delete, Tree.toList] at hy
  | node l k r ihl ihr =>
    intro x y hy
    by_cases hxk : x < k
    · have e : (Tree.node l k r).delete x = Tree.node (l.delete x) k r := by
        simp [Tree.delete, hxk]
      rw [e] at hy
      simp only [Tree.toList, List.mem_append, List.mem_cons] at hy ⊢
      rcases hy with hy | hy | hy
      · exact Or.inl (ihl x y hy)
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hy)
    · by_cases hkx : k < x
      · have e : (Tree.node l k r).delete x = Tree.node l k (r.delete x) := by
          simp [Tree.delete, hxk, hkx]
        rw [e] at hy
        simp only [Tree.toList, List.mem_append, List.mem_cons] at hy ⊢
        rcases hy with hy | hy | hy
        · exact Or.inl hy
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr (ihr x y hy))
      · by_cases hrl : r.isLeaf = true
        · have e : (Tree.node l k r).delete x = l := by
            simp [Tree.delete, hxk, hkx, hrl]
          rw [e] at hy
          simp only [Tree.toList, List.mem_append, List.mem_cons]
          exact Or.inl hy
        · have hrl' : r.isLeaf = false := by simpa using hrl
          have e : (Tree.node l k r).delete x = Tree.node l r.minKey (r.delete r.minKey) := by
            simp [Tree.delete, hxk, hkx, hrl']
          rw [e] at hy
          simp only [Tree.toList, List.mem_append, List.mem_cons] at hy ⊢
          rcases hy with hy | hy | hy
          · exact Or.inl hy
          · exact Or.inr (Or.inr (by rw [hy]; exact Tree.minKey_mem r hrl'))
          · exact Or.inr (Or.inr (ihr _ y hy))

/-- A deleted key is no longer in the in-order list of a search tree. -/
theorem Tree.delete_removes (t : Tree) :
    ∀ x : Nat, t.isBST → x ∉ (t.delete x).toList := by
  induction t with
  | leaf =>
    intro x _ hx
    simp [Tree.delete, Tree.toList] at hx
  | node l k r ihl ihr =>
    intro x hB hx
    obtain ⟨hlk, hkr, hbl, hbr⟩ := id hB
    by_cases hxk : x < k
    · have e : (Tree.node l k r).delete x = Tree.node (l.delete x) k r := by
        simp [Tree.delete, hxk]
      rw [e] at hx
      simp only [Tree.toList, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | hx | hx
      · exact ihl x hbl hx
      · omega
      · have := hkr x hx
        omega
    · by_cases hkx : k < x
      · have e : (Tree.node l k r).delete x = Tree.node l k (r.delete x) := by
          simp [Tree.delete, hxk, hkx]
        rw [e] at hx
        simp only [Tree.toList, List.mem_append, List.mem_cons] at hx
        rcases hx with hx | hx | hx
        · have := hlk x hx
          omega
        · omega
        · exact ihr x hbr hx
      · have hxeq : x = k := by omega
        by_cases hrl : r.isLeaf = true
        · have e : (Tree.node l k r).delete x = l := by
            simp [Tree.delete, hxk, hkx, hrl]
          rw [e] at hx
          have := hlk x hx
          omega
        · have hrl' : r.isLeaf = false := by simpa using hrl
          have e : (Tree.node l k r).delete x = Tree.node l r.minKey (r.delete r.minKey) := by
            simp [Tree.delete, hxk, hkx, hrl']
          rw [e] at hx
          simp only [Tree.toList, List.mem_append, List.mem_cons] at hx
          rcases hx with hx | hx | hx
          · have := hlk x hx
            omega
          · have := hkr _ (Tree.minKey_mem r hrl')
            omega
          · have := hkr x (Tree.delete_toList_subset r r.minKey x hx)
            omega

/-- Deleting a key from a binary search tree gives a binary search tree. -/
theorem Tree.delete_isBST (t : Tree) (x : Nat) (h : t.isBST) : (t.delete x).isBST := by
  induction t generalizing x with
  | leaf => simp [Tree.delete, Tree.isBST]
  | node l k r ihl ihr =>
    obtain ⟨hlk, hkr, hbl, hbr⟩ := id h
    by_cases hxk : x < k
    · have e : (Tree.node l k r).delete x = Tree.node (l.delete x) k r := by
        simp [Tree.delete, hxk]
      rw [e]
      simp only [Tree.isBST]
      exact ⟨fun y hy => hlk y (Tree.delete_toList_subset l x y hy), hkr, ihl x hbl, hbr⟩
    · by_cases hkx : k < x
      · have e : (Tree.node l k r).delete x = Tree.node l k (r.delete x) := by
          simp [Tree.delete, hxk, hkx]
        rw [e]
        simp only [Tree.isBST]
        exact ⟨hlk, fun y hy => hkr y (Tree.delete_toList_subset r x y hy), hbl, ihr x hbr⟩
      · by_cases hrl : r.isLeaf = true
        · have e : (Tree.node l k r).delete x = l := by
            simp [Tree.delete, hxk, hkx, hrl]
          rw [e]
          exact hbl
        · have hrl' : r.isLeaf = false := by simpa using hrl
          have e : (Tree.node l k r).delete x = Tree.node l r.minKey (r.delete r.minKey) := by
            simp [Tree.delete, hxk, hkx, hrl']
          rw [e]
          simp only [Tree.isBST]
          refine ⟨?_, ?_, hbl, ihr _ hbr⟩
          · intro y hy
            have h1 := hlk y hy
            have h2 := hkr _ (Tree.minKey_mem r hrl')
            omega
          · intro y hy
            have hyr := Tree.delete_toList_subset r r.minKey y hy
            have hle := Tree.minKey_le r hbr y hyr
            have hyne : y ≠ r.minKey := fun e' => Tree.delete_removes r r.minKey hbr (e' ▸ hy)
            omega

/-- After deleting a key from a binary search tree, the key is no longer a member. -/
theorem Tree.member_delete_self_isBST (t : Tree) (x : Nat) (h : t.isBST) :
    (t.delete x).member x = false := by
  cases hb : (t.delete x).member x with
  | false => rfl
  | true =>
    exfalso
    have hm := (Tree.member_iff (t.delete x) x (Tree.delete_isBST t x h)).mp hb
    exact Tree.delete_removes t x h hm

/-- The in-order list of the keys of a binary search tree is strictly increasing. -/
theorem Tree.toList_sorted_isBST (t : Tree) (h : t.isBST) : t.toList.Pairwise (· < ·) := by
  induction t with
  | leaf => simp [Tree.toList]
  | node l k r ihl ihr =>
    obtain ⟨hlk, hkr, hbl, hbr⟩ := id h
    simp only [Tree.toList]
    apply List.pairwise_append.mpr
    refine ⟨ihl hbl, ?_, ?_⟩
    · exact List.Pairwise.cons (fun b hb => hkr b hb) (ihr hbr)
    · intro a ha b hb
      rcases List.mem_cons.mp hb with hb | hb
      · rw [hb]
        exact hlk a ha
      · exact Nat.lt_trans (hlk a ha) (hkr b hb)

/-- Inserting a key into a tree whose nodes all have smaller keys on the left and larger
keys on the right gives a tree with the same property at every node. -/
theorem Tree.insert_keeps_order (t : Tree) (x : Nat)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ (t.insert x).subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) :=
  (Tree.isBST_iff_nodes (t.insert x)).mp (Tree.insert_isBST t x ((Tree.isBST_iff_nodes t).mpr h))

/-- Deleting a key from a tree whose nodes all have smaller keys on the left and larger
keys on the right gives a tree with the same property at every node. -/
theorem Tree.delete_keeps_order (t : Tree) (x : Nat)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ (t.delete x).subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) :=
  (Tree.isBST_iff_nodes (t.delete x)).mp (Tree.delete_isBST t x ((Tree.isBST_iff_nodes t).mpr h))

/-- After deleting a key from a tree whose nodes all have smaller keys on the left and
larger keys on the right, the key is no longer a member. -/
theorem Tree.member_delete_self (t : Tree) (x : Nat)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    (t.delete x).member x = false :=
  Tree.member_delete_self_isBST t x ((Tree.isBST_iff_nodes t).mpr h)

/-- The in-order list of the keys of a tree whose nodes all have smaller keys on the
left and larger keys on the right is strictly increasing. -/
theorem Tree.toList_sorted (t : Tree)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    t.toList.Pairwise (· < ·) :=
  Tree.toList_sorted_isBST t ((Tree.isBST_iff_nodes t).mpr h)
