/-
AVL trees of natural numbers: complete proofs.

This file has the same definitions and theorem statements as the statements
file, now fully proved. The balance proof splits the rotation cases by the
shapes of the subtrees; in each case the heights are related by linear facts,
which `omega` closes once the height of each node is unfolded. Insertion keeps
the in-order list as a sequence, since rotations preserve in-order, and the
height of a balanced tree is bounded by a power of two through an arithmetic
lemma on the exponents `(h + 1) / 2`.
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

/-- Binary search tree: the keys of the left subtree of each node are smaller than
its key, the keys of the right subtree are larger, and the subtrees are binary
search trees too. -/
def Tree.isBST : Tree → Prop
  | .leaf => True
  | .node l k r => (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) ∧ l.isBST ∧ r.isBST

/-- The height of a tree: the number of nodes on a longest path from the root to an
empty subtree. -/
def Tree.height : Tree → Nat
  | .leaf => 0
  | .node l _ r => 1 + max l.height r.height

/-- The number of nodes of a tree. -/
def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

/-- AVL balance: at every node, the heights of the two subtrees differ by at most
one. -/
def Tree.Balanced : Tree → Prop
  | .leaf => True
  | .node l _ r => l.Balanced ∧ r.Balanced ∧ l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1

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


/-- Unfolding the height of a node. -/
theorem Tree.height_node (l : Tree) (k : Nat) (r : Tree) :
    (Tree.node l k r).height = 1 + max l.height r.height := rfl

/-- Unfolding the keys of a node. -/
theorem Tree.toList_node (l : Tree) (k : Nat) (r : Tree) :
    (Tree.node l k r).toList = l.toList ++ k :: r.toList := rfl

/-- Unfolding the balance condition of a node. -/
theorem Tree.balanced_node (l : Tree) (k : Nat) (r : Tree) :
    (Tree.node l k r).Balanced ↔
      (l.Balanced ∧ r.Balanced ∧ l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1) :=
  Iff.rfl

/-- Unfolding the search-tree condition of a node. -/
theorem Tree.isBST_node (l : Tree) (k : Nat) (r : Tree) :
    (Tree.node l k r).isBST ↔
      ((∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) ∧ l.isBST ∧ r.isBST) :=
  Iff.rfl

/-- Balance, left-left case. -/
theorem Tree.balance_LL (ll : Tree) (lk : Nat) (lr r : Tree) (k : Nat)
    (hA : r.height + 1 < (Tree.node ll lk lr).height) (hB : lr.height ≤ ll.height) :
    Tree.balance (Tree.node ll lk lr) k r = Tree.node ll lk (Tree.node lr k r) := by
  unfold Tree.balance
  simp only [hA, hB, ↓reduceIte]

/-- Balance, left-right case. -/
theorem Tree.balance_LR (ll : Tree) (lk : Nat) (lrl : Tree) (lrk : Nat) (lrr r : Tree)
    (k : Nat) (hA : r.height + 1 < (Tree.node ll lk (Tree.node lrl lrk lrr)).height)
    (hB : ¬ (Tree.node lrl lrk lrr).height ≤ ll.height) :
    Tree.balance (Tree.node ll lk (Tree.node lrl lrk lrr)) k r =
      Tree.node (Tree.node ll lk lrl) lrk (Tree.node lrr k r) := by
  unfold Tree.balance
  simp only [hA, hB, ↓reduceIte]

/-- Balance, right-right case. -/
theorem Tree.balance_RR (l : Tree) (k : Nat) (rl : Tree) (rk : Nat) (rr : Tree)
    (hA : ¬ ((Tree.node rl rk rr).height + 1 < l.height))
    (hA2 : l.height + 1 < (Tree.node rl rk rr).height) (hB : rl.height ≤ rr.height) :
    Tree.balance l k (Tree.node rl rk rr) = Tree.node (Tree.node l k rl) rk rr := by
  unfold Tree.balance
  simp only [hA, hA2, hB, ↓reduceIte]

/-- Balance, right-left case. -/
theorem Tree.balance_RL (l : Tree) (k : Nat) (rll : Tree) (rlk : Nat) (rlr : Tree)
    (rk : Nat) (rr : Tree)
    (hA : ¬ ((Tree.node (Tree.node rll rlk rlr) rk rr).height + 1 < l.height))
    (hA2 : l.height + 1 < (Tree.node (Tree.node rll rlk rlr) rk rr).height)
    (hB : ¬ (Tree.node rll rlk rlr).height ≤ rr.height) :
    Tree.balance l k (Tree.node (Tree.node rll rlk rlr) rk rr) =
      Tree.node (Tree.node l k rll) rlk (Tree.node rlr rk rr) := by
  unfold Tree.balance
  simp only [hA, hA2, hB, ↓reduceIte]

/-- Balance, no rotation needed. -/
theorem Tree.balance_none (l : Tree) (k : Nat) (r : Tree)
    (h1 : ¬ (r.height + 1 < l.height)) (h2 : ¬ (l.height + 1 < r.height)) :
    Tree.balance l k r = Tree.node l k r := by
  unfold Tree.balance
  simp only [h1, h2, ↓reduceIte]

/-- Rotations keep the keys in in-order. -/
theorem Tree.balance_toList (l : Tree) (k : Nat) (r : Tree) :
    (Tree.balance l k r).toList = l.toList ++ k :: r.toList := by
  by_cases hA : r.height + 1 < l.height
  · cases l with
    | leaf => simp [Tree.height] at hA
    | node ll lk lr =>
      by_cases hB : lr.height ≤ ll.height
      · rw [Tree.balance_LL ll lk lr r k hA hB]
        simp only [Tree.toList_node, List.append_assoc, List.cons_append]
      · cases lr with
        | leaf => simp [Tree.height] at hB
        | node lrl lrk lrr =>
          rw [Tree.balance_LR ll lk lrl lrk lrr r k hA hB]
          simp only [Tree.toList_node, List.append_assoc, List.cons_append]
  · by_cases hA2 : l.height + 1 < r.height
    · cases r with
      | leaf => simp [Tree.height] at hA2
      | node rl rk rr =>
        by_cases hB : rl.height ≤ rr.height
        · rw [Tree.balance_RR l k rl rk rr hA hA2 hB]
          simp only [Tree.toList_node, List.append_assoc, List.cons_append]
        · cases rl with
          | leaf => simp [Tree.height] at hB
          | node rll rlk rlr =>
            rw [Tree.balance_RL l k rll rlk rlr rk rr hA hA2 hB]
            simp only [Tree.toList_node, List.append_assoc, List.cons_append]
    · rw [Tree.balance_none l k r hA hA2, Tree.toList_node]

/-- Balance: when the two subtrees differ by at most two in height, the rebuilt
node is balanced, and its height is the larger of the two subtree heights, or one
more. -/
theorem Tree.balance_spec (l : Tree) (k : Nat) (r : Tree) (hl : l.Balanced)
    (hr : r.Balanced) (h1 : l.height ≤ r.height + 2) (h2 : r.height ≤ l.height + 2) :
    (Tree.balance l k r).Balanced ∧ max l.height r.height ≤ (Tree.balance l k r).height ∧
      (Tree.balance l k r).height ≤ max l.height r.height + 1 := by
  by_cases hA : r.height + 1 < l.height
  · cases l with
    | leaf => simp [Tree.height] at hA
    | node ll lk lr =>
      obtain ⟨hll, hlr, hd1, hd2⟩ := (Tree.balanced_node ll lk lr).mp hl
      by_cases hB : lr.height ≤ ll.height
      · rw [Tree.balance_LL ll lk lr r k hA hB]
        simp only [Tree.balanced_node, Tree.height_node] at hA h1 h2 hd1 hd2 hB ⊢
        repeat' apply And.intro
        all_goals first | assumption | omega
      · cases lr with
        | leaf => simp [Tree.height] at hB
        | node lrl lrk lrr =>
          obtain ⟨hlrl, hlrr, hd3, hd4⟩ := (Tree.balanced_node lrl lrk lrr).mp hlr
          rw [Tree.balance_LR ll lk lrl lrk lrr r k hA hB]
          simp only [Tree.balanced_node, Tree.height_node] at hA h1 h2 hB hd1 hd2 hd3 hd4 ⊢
          repeat' apply And.intro
          all_goals first | assumption | omega
  · by_cases hA2 : l.height + 1 < r.height
    · cases r with
      | leaf => simp [Tree.height] at hA2
      | node rl rk rr =>
        obtain ⟨hrl, hrr, hd5, hd6⟩ := (Tree.balanced_node rl rk rr).mp hr
        by_cases hB : rl.height ≤ rr.height
        · rw [Tree.balance_RR l k rl rk rr hA hA2 hB]
          simp only [Tree.balanced_node, Tree.height_node] at hA hA2 h1 h2 hB hd5 hd6 ⊢
          repeat' apply And.intro
          all_goals first | assumption | omega
        · cases rl with
          | leaf => simp [Tree.height] at hB
          | node rll rlk rlr =>
            obtain ⟨hrll, hrlr, hd7, hd8⟩ := (Tree.balanced_node rll rlk rlr).mp hrl
            rw [Tree.balance_RL l k rll rlk rlr rk rr hA hA2 hB]
            simp only [Tree.balanced_node, Tree.height_node] at hA hA2 h1 h2 hB hd5 hd6 hd7 hd8 ⊢
            repeat' apply And.intro
            all_goals first | assumption | omega
    · rw [Tree.balance_none l k r hA hA2]
      simp only [Tree.balanced_node, Tree.height_node] at hA hA2 ⊢
      repeat' apply And.intro
      all_goals first | assumption | omega

/-- Balance preserves the search-tree property, given the bounds of the keys of the
two subtrees. -/
theorem Tree.balance_isBST (l : Tree) (k : Nat) (r : Tree) (hl : l.isBST) (hr : r.isBST)
    (hlk : ∀ y ∈ l.toList, y < k) (hkr : ∀ y ∈ r.toList, k < y) :
    (Tree.balance l k r).isBST := by
  by_cases hA : r.height + 1 < l.height
  · cases l with
    | leaf => simp [Tree.height] at hA
    | node ll lk lr =>
      obtain ⟨b1, b2, bll, blr⟩ := (Tree.isBST_node ll lk lr).mp hl
      have hlk' : lk < k := hlk lk (by simp [Tree.toList_node])
      by_cases hB : lr.height ≤ ll.height
      · rw [Tree.balance_LL ll lk lr r k hA hB, Tree.isBST_node]
        refine ⟨b1, ?_, bll, ?_⟩
        · intro y hy
          rw [Tree.toList_node] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact b2 y hy
          · rcases List.mem_cons.mp hy with hy | hy
            · rw [hy]
              exact hlk'
            · exact Nat.lt_trans hlk' (hkr y hy)
        · rw [Tree.isBST_node]
          exact ⟨fun y hy => hlk y (by simp [Tree.toList_node, hy]), hkr, blr, hr⟩
      · cases lr with
        | leaf => simp [Tree.height] at hB
        | node lrl lrk lrr =>
          obtain ⟨c1, c2, blrl, blrr⟩ := (Tree.isBST_node lrl lrk lrr).mp blr
          have hlrk' : lk < lrk := b2 lrk (by simp [Tree.toList_node])
          have hlrkk : lrk < k := hlk lrk (by simp [Tree.toList_node])
          rw [Tree.balance_LR ll lk lrl lrk lrr r k hA hB, Tree.isBST_node]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro y hy
            rw [Tree.toList_node] at hy
            rcases List.mem_append.mp hy with hy | hy
            · exact Nat.lt_trans (b1 y hy) hlrk'
            · rcases List.mem_cons.mp hy with hy | hy
              · rw [hy]
                exact hlrk'
              · exact c1 y hy
          · intro y hy
            rw [Tree.toList_node] at hy
            rcases List.mem_append.mp hy with hy | hy
            · exact c2 y hy
            · rcases List.mem_cons.mp hy with hy | hy
              · rw [hy]
                exact hlrkk
              · exact Nat.lt_trans hlrkk (hkr y hy)
          · rw [Tree.isBST_node]
            exact ⟨b1, fun y hy => b2 y (by simp [Tree.toList_node, hy]), bll, blrl⟩
          · rw [Tree.isBST_node]
            exact ⟨fun y hy => hlk y (by simp [Tree.toList_node, hy]), hkr, blrr, hr⟩
  · by_cases hA2 : l.height + 1 < r.height
    · cases r with
      | leaf => simp [Tree.height] at hA2
      | node rl rk rr =>
        obtain ⟨d1, d2, brl, brr⟩ := (Tree.isBST_node rl rk rr).mp hr
        have hkrk : k < rk := hkr rk (by simp [Tree.toList_node])
        by_cases hB : rl.height ≤ rr.height
        · rw [Tree.balance_RR l k rl rk rr hA hA2 hB, Tree.isBST_node]
          refine ⟨?_, d2, ?_, brr⟩
          · intro y hy
            rw [Tree.toList_node] at hy
            rcases List.mem_append.mp hy with hy | hy
            · exact Nat.lt_trans (hlk y hy) hkrk
            · rcases List.mem_cons.mp hy with hy | hy
              · rw [hy]
                exact hkrk
              · exact d1 y hy
          · rw [Tree.isBST_node]
            exact ⟨hlk, fun y hy => hkr y (by simp [Tree.toList_node, hy]), hl, brl⟩
        · cases rl with
          | leaf => simp [Tree.height] at hB
          | node rll rlk rlr =>
            obtain ⟨e1, e2, brll, brlr⟩ := (Tree.isBST_node rll rlk rlr).mp brl
            have hrlkk : rlk < rk := d1 rlk (by simp [Tree.toList_node])
            have hkrlk : k < rlk := hkr rlk (by simp [Tree.toList_node])
            rw [Tree.balance_RL l k rll rlk rlr rk rr hA hA2 hB, Tree.isBST_node]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro y hy
              rw [Tree.toList_node] at hy
              rcases List.mem_append.mp hy with hy | hy
              · exact Nat.lt_trans (hlk y hy) hkrlk
              · rcases List.mem_cons.mp hy with hy | hy
                · rw [hy]
                  exact hkrlk
                · exact e1 y hy
            · intro y hy
              rw [Tree.toList_node] at hy
              rcases List.mem_append.mp hy with hy | hy
              · exact e2 y hy
              · rcases List.mem_cons.mp hy with hy | hy
                · rw [hy]
                  exact hrlkk
                · exact Nat.lt_trans hrlkk (d2 y hy)
            · rw [Tree.isBST_node]
              exact ⟨hlk, fun y hy => hkr y (by simp [Tree.toList_node, hy]), hl, brll⟩
            · rw [Tree.isBST_node]
              exact ⟨fun y hy => d1 y (by simp [Tree.toList_node, hy]), d2, brlr, brr⟩
    · rw [Tree.balance_none l k r hA hA2, Tree.isBST_node]
      exact ⟨hlk, hkr, hl, hr⟩

/-- The set of keys after an insertion is the old set plus the new key. -/
theorem Tree.toList_insert (t : Tree) (x y : Nat) :
    y ∈ (t.insert x).toList ↔ y ∈ t.toList ∨ y = x := by
  induction t with
  | leaf => simp [Tree.insert, Tree.toList]
  | node l k r ihl ihr =>
    by_cases hxk : x < k
    · have e : (Tree.node l k r).insert x = Tree.balance (l.insert x) k r := by
        simp [Tree.insert, hxk]
      rw [e, Tree.balance_toList, Tree.toList_node]
      simp [List.mem_append, List.mem_cons, ihl, or_comm, or_left_comm, or_assoc]
    · by_cases hkx : k < x
      · have e : (Tree.node l k r).insert x = Tree.balance l k (r.insert x) := by
          simp [Tree.insert, hxk, hkx]
        rw [e, Tree.balance_toList, Tree.toList_node]
        simp [List.mem_append, List.mem_cons, ihr, or_comm, or_left_comm]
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

/-- Insertion and balance together: the inserted tree is balanced, and its height
is the old height or one more. -/
theorem Tree.insert_spec (t : Tree) (x : Nat) (h : t.Balanced) :
    (t.insert x).Balanced ∧ t.height ≤ (t.insert x).height ∧
      (t.insert x).height ≤ t.height + 1 := by
  induction t with
  | leaf => simp [Tree.insert, Tree.Balanced, Tree.height]
  | node l k r ihl ihr =>
    obtain ⟨hl, hr, hd1, hd2⟩ := (Tree.balanced_node l k r).mp h
    by_cases hxk : x < k
    · have e : (Tree.node l k r).insert x = Tree.balance (l.insert x) k r := by
        simp [Tree.insert, hxk]
      obtain ⟨B1, B2, B3⟩ := ihl hl
      rw [e]
      by_cases hs : (l.insert x).height ≤ r.height + 1 ∧ r.height ≤ (l.insert x).height + 1
      · rw [Tree.balance_none _ _ _ (by omega) (by omega), Tree.balanced_node]
        simp only [Tree.height_node]
        refine ⟨⟨B1, hr, by omega, by omega⟩, by omega, by omega⟩
      · obtain ⟨S1, S2, S3⟩ := Tree.balance_spec (l.insert x) k r B1 hr (by omega) (by omega)
        simp only [Tree.height_node]
        exact ⟨S1, by omega, by omega⟩
    · by_cases hkx : k < x
      · have e : (Tree.node l k r).insert x = Tree.balance l k (r.insert x) := by
          simp [Tree.insert, hxk, hkx]
        obtain ⟨B1, B2, B3⟩ := ihr hr
        rw [e]
        by_cases hs : r.height ≤ (r.insert x).height + 1 ∧ (r.insert x).height ≤ l.height + 1
        · rw [Tree.balance_none _ _ _ (by omega) (by omega), Tree.balanced_node]
          simp only [Tree.height_node]
          refine ⟨⟨hl, B1, by omega, by omega⟩, by omega, by omega⟩
        · obtain ⟨S1, S2, S3⟩ := Tree.balance_spec l k (r.insert x) hl B1 (by omega) (by omega)
          simp only [Tree.height_node]
          exact ⟨S1, by omega, by omega⟩
      · have e : (Tree.node l k r).insert x = Tree.node l k r := by
          simp [Tree.insert, hxk, hkx]
        rw [e]
        exact ⟨h, Nat.le_refl _, by omega⟩


/-- A tree is a binary search tree exactly when the explicit key-order condition holds at
every node of the tree. -/
theorem Tree.isBST_iff_nodes (t : Tree) :
    t.isBST ↔ ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) := by
  induction t with
  | leaf => simp [Tree.isBST, Tree.subtrees]
  | node l k r ihl ihr =>
    constructor
    · intro hB l' k' r' hmem
      obtain ⟨hlk, hkr, hbl, hbr⟩ := (Tree.isBST_node l k r).mp hB
      simp only [Tree.subtrees, List.mem_cons, List.mem_append] at hmem
      rcases hmem with hmem | hmem | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := Tree.node.inj hmem
        exact ⟨hlk, hkr⟩
      · exact (ihl.mp hbl) l' k' r' hmem
      · exact (ihr.mp hbr) l' k' r' hmem
    · intro h
      have hroot := h l k r (by simp [Tree.subtrees])
      refine (Tree.isBST_node l k r).mpr ⟨hroot.1, hroot.2, ihl.mpr ?_, ihr.mpr ?_⟩
      · intro l' k' r' hmem
        exact h l' k' r' (by simp [Tree.subtrees, hmem])
      · intro l' k' r' hmem
        exact h l' k' r' (by simp [Tree.subtrees, hmem])

/-- A tree is an AVL tree exactly when the explicit balance condition holds at every node
of the tree. -/
theorem Tree.balanced_iff_nodes (t : Tree) :
    t.Balanced ↔ ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 := by
  induction t with
  | leaf => simp [Tree.Balanced, Tree.subtrees]
  | node l k r ihl ihr =>
    constructor
    · intro hB l' k' r' hmem
      obtain ⟨hl, hr, hd1, hd2⟩ := (Tree.balanced_node l k r).mp hB
      simp only [Tree.subtrees, List.mem_cons, List.mem_append] at hmem
      rcases hmem with hmem | hmem | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := Tree.node.inj hmem
        exact ⟨hd1, hd2⟩
      · exact (ihl.mp hl) l' k' r' hmem
      · exact (ihr.mp hr) l' k' r' hmem
    · intro h
      have hroot := h l k r (by simp [Tree.subtrees])
      refine (Tree.balanced_node l k r).mpr ⟨ihl.mpr ?_, ihr.mpr ?_, hroot.1, hroot.2⟩
      · intro l' k' r' hmem
        exact h l' k' r' (by simp [Tree.subtrees, hmem])
      · intro l' k' r' hmem
        exact h l' k' r' (by simp [Tree.subtrees, hmem])

/-- Inserting a key into a binary search tree gives a binary search tree. -/
theorem Tree.insert_isBST (t : Tree) (x : Nat) (h : t.isBST) : (t.insert x).isBST := by
  induction t with
  | leaf => simp [Tree.insert, Tree.isBST, Tree.toList]
  | node l k r ihl ihr =>
    obtain ⟨hlk, hkr, hbl, hbr⟩ := (Tree.isBST_node l k r).mp h
    by_cases hxk : x < k
    · have e : (Tree.node l k r).insert x = Tree.balance (l.insert x) k r := by
        simp [Tree.insert, hxk]
      rw [e]
      apply Tree.balance_isBST (l.insert x) k r (ihl hbl) hbr
      · intro y hy
        rcases (Tree.toList_insert l x y).mp hy with hy | hy
        · exact hlk y hy
        · rw [hy]
          exact hxk
      · exact hkr
    · by_cases hkx : k < x
      · have e : (Tree.node l k r).insert x = Tree.balance l k (r.insert x) := by
          simp [Tree.insert, hxk, hkx]
        rw [e]
        apply Tree.balance_isBST l k (r.insert x) hbl (ihr hbr) hlk
        intro y hy
        rcases (Tree.toList_insert r x y).mp hy with hy | hy
        · exact hkr y hy
        · rw [hy]
          exact hkx
      · have e : (Tree.node l k r).insert x = Tree.node l k r := by
          simp [Tree.insert, hxk, hkx]
        rw [e]
        exact h

/-- Inserting a key into an AVL tree gives an AVL tree: the heights of the subtrees
of every node still differ by at most one. -/
theorem Tree.insert_balanced (t : Tree) (x : Nat) (h : t.Balanced) :
    (t.insert x).Balanced :=
  (Tree.insert_spec t x h).1

/-- Arithmetic on exponents: `2^((max a b + 2) / 2)` is at most the sum of
`2^((a + 1) / 2)` and `2^((b + 1) / 2)` when `a` and `b` differ by at most one. -/
theorem Tree.pow_ineq (a b : Nat) (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) :
    2 ^ ((max a b + 2) / 2) ≤ 2 ^ ((a + 1) / 2) + 2 ^ ((b + 1) / 2) := by
  have n1 := Nat.zero_le (2 ^ ((a + 1) / 2))
  have n2 := Nat.zero_le (2 ^ ((b + 1) / 2))
  by_cases he : (a + 1) / 2 = (b + 1) / 2
  · have hT : (max a b + 2) / 2 ≤ (b + 1) / 2 + 1 := by omega
    have h3 : 2 ^ ((max a b + 2) / 2) ≤ 2 ^ ((b + 1) / 2 + 1) :=
      Nat.pow_le_pow_right (by decide) hT
    rw [Nat.pow_succ] at h3
    rw [he]
    omega
  · rcases Nat.le_total ((a + 1) / 2) ((b + 1) / 2) with hle | hle
    · have hm : max ((a + 1) / 2) ((b + 1) / 2) = (b + 1) / 2 := Nat.max_eq_right hle
      have hT : (max a b + 2) / 2 ≤ (b + 1) / 2 := by omega
      have h3 : 2 ^ ((max a b + 2) / 2) ≤ 2 ^ ((b + 1) / 2) :=
        Nat.pow_le_pow_right (by decide) hT
      omega
    · have hm : max ((a + 1) / 2) ((b + 1) / 2) = (a + 1) / 2 := Nat.max_eq_left hle
      have hT : (max a b + 2) / 2 ≤ (a + 1) / 2 := by omega
      have h3 : 2 ^ ((max a b + 2) / 2) ≤ 2 ^ ((a + 1) / 2) :=
        Nat.pow_le_pow_right (by decide) hT
      omega

/-- The size bound: `2^((height + 1) / 2)` is at most the number of nodes plus one. -/
theorem Tree.pow_half (t : Tree) (h : t.Balanced) :
    2 ^ ((t.height + 1) / 2) ≤ t.size + 1 := by
  induction t with
  | leaf => simp [Tree.height, Tree.size]
  | node l k r ihl ihr =>
    obtain ⟨hl, hr, hd1, hd2⟩ := (Tree.balanced_node l k r).mp h
    have A := ihl hl
    have B := ihr hr
    have P := Tree.pow_ineq l.height r.height hd1 hd2
    show 2 ^ ((1 + max l.height r.height + 1) / 2) ≤ l.size + 1 + r.size + 1
    have e2 : (1 + max l.height r.height + 1) / 2 = (max l.height r.height + 2) / 2 := by
      omega
    rw [e2]
    omega

/-- The height of an AVL tree is at most twice the base-two logarithm of the number
of its nodes plus one. -/
theorem Tree.height_le_log_balanced (t : Tree) (h : t.Balanced) :
    t.height ≤ 2 * Nat.log2 (t.size + 1) := by
  have hp := Tree.pow_half t h
  have hlog : (t.height + 1) / 2 ≤ Nat.log2 (t.size + 1) :=
    (Nat.le_log2 (by omega)).mpr hp
  omega

/-- Inserting a key into a tree whose nodes all have smaller keys on the left and larger
keys on the right gives a tree with the same property at every node. -/
theorem Tree.insert_keeps_order (t : Tree) (x : Nat)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ (t.insert x).subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) :=
  (Tree.isBST_iff_nodes (t.insert x)).mp (Tree.insert_isBST t x ((Tree.isBST_iff_nodes t).mpr h))

/-- Inserting a key into a tree whose nodes all have subtrees of heights differing by
at most one gives a tree with the same property at every node. -/
theorem Tree.insert_keeps_balance (t : Tree) (x : Nat)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1) :
    ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ (t.insert x).subtrees →
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 :=
  (Tree.balanced_iff_nodes (t.insert x)).mp (Tree.insert_balanced t x ((Tree.balanced_iff_nodes t).mpr h))

/-- The height of a tree whose nodes all have subtrees of heights differing by at most
one is at most twice the base-two logarithm of the number of its nodes plus one. -/
theorem Tree.height_le_log (t : Tree)
    (h : ∀ (l : Tree) (k : Nat) (r : Tree), Tree.node l k r ∈ t.subtrees →
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1) :
    t.height ≤ 2 * Nat.log2 (t.size + 1) :=
  Tree.height_le_log_balanced t ((Tree.balanced_iff_nodes t).mpr h)
