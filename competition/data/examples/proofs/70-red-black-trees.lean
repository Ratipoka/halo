/-
Red-black trees of natural numbers, with Okasaki's functional insertion: complete
proofs.

This file has the same definitions and theorem statements as the statements
file, now fully proved. The invariant of the insertion helper `RBTree.ins` is
that its output has black heights agreeing on all paths, that the children of its
root are free of red-red pairs, and that the root itself may only be red with a
red child, which the enclosing `balance` call repairs. Each case of `balance` is
checked by splitting on the shapes of the subtrees, and the black heights are
compared with `omega` once they are unfolded.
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

/-- Binary search tree: the keys of the left subtree of each node are smaller than
its key, the keys of the right subtree are larger, and the subtrees are binary
search trees too. -/
def RBTree.isBST : RBTree → Prop
  | .leaf => True
  | .node _ l k r => (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) ∧ l.isBST ∧ r.isBST

/-- No red node has a red child. -/
def RBTree.noRedRed : RBTree → Prop
  | .leaf => True
  | .node c l _ r =>
    (c = .red → l.color = .black ∧ r.color = .black) ∧ l.noRedRed ∧ r.noRedRed

/-- The number of black nodes on the leftmost path from the root down to an empty
subtree (the empty subtree itself is counted as a black node). -/
def RBTree.bh : RBTree → Nat
  | .leaf => 0
  | .node c l _ _ => l.bh + (if c = .black then 1 else 0)

/-- Every path from a node to an empty subtree contains the same number of black
nodes: the two subtrees of each node have the same black count. -/
def RBTree.BlackBalanced : RBTree → Prop
  | .leaf => True
  | .node _ l _ r => l.BlackBalanced ∧ r.BlackBalanced ∧ l.bh = r.bh

/-- A red-black tree: the root is black, no red node has a red child, and all
paths have the same number of black nodes. -/
def RBTree.IsRB (t : RBTree) : Prop :=
  t.color = .black ∧ t.noRedRed ∧ t.BlackBalanced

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


/-- The children of a node satisfy the red-black condition (the node itself may
still be the root of a red-red pair). -/
def RBTree.childrenOK : RBTree → Prop
  | .leaf => True
  | .node _ l _ r => l.noRedRed ∧ r.noRedRed

/-- The in-order list of a balanced node is the same list before rebuilding. -/
theorem RBTree.balance_toList (c : Color) (l : RBTree) (k : Nat) (r : RBTree) :
    (RBTree.balance c l k r).toList = l.toList ++ k :: r.toList := by
  unfold RBTree.balance
  split <;> simp_all [RBTree.toList]

/-- The in-order list of an insertion: the old keys plus the new one. -/
theorem RBTree.ins_toList (t : RBTree) (x y : Nat) :
    y ∈ (t.ins x).toList ↔ y ∈ t.toList ∨ y = x := by
  induction t with
  | leaf =>
    simp [RBTree.ins, RBTree.toList]
  | node c l k r ihl ihr =>
    by_cases hxk : x < k
    · have e : (RBTree.node c l k r).ins x = RBTree.balance c (l.ins x) k r := by
        simp [RBTree.ins, hxk]
      rw [e, RBTree.balance_toList, RBTree.toList]
      simp [List.mem_append, List.mem_cons, ihl, or_comm, or_left_comm, or_assoc]
    · by_cases hkx : k < x
      · have e : (RBTree.node c l k r).ins x = RBTree.balance c l k (r.ins x) := by
          simp [RBTree.ins, hxk, hkx]
        rw [e, RBTree.balance_toList, RBTree.toList]
        simp [List.mem_append, List.mem_cons, ihr, or_comm, or_left_comm]
      · have e : (RBTree.node c l k r).ins x = RBTree.node c l k r := by
          simp [RBTree.ins, hxk, hkx]
        rw [e]
        have hxeq : x = k := by omega
        constructor
        · intro h1
          exact Or.inl h1
        · rintro (h1 | h1)
          · exact h1
          · rw [h1, hxeq]
            simp [RBTree.toList]

/-- Recoloring the root keeps the in-order list. -/
theorem RBTree.makeBlack_toList (t : RBTree) : (t.makeBlack).toList = t.toList := by
  cases t with
  | leaf => rfl
  | node c l k r => rfl

/-- A tree is a search tree exactly when its in-order list is strictly increasing. -/
theorem RBTree.isBST_iff_pairwise (t : RBTree) :
    t.isBST ↔ t.toList.Pairwise (· < ·) := by
  induction t with
  | leaf => simp [RBTree.isBST, RBTree.toList]
  | node c l k r ihl ihr =>
    simp only [RBTree.isBST, RBTree.toList]
    constructor
    · rintro ⟨h1, h2, hl, hr⟩
      apply List.pairwise_append.mpr
      refine ⟨ihl.mp hl, List.Pairwise.cons h2 (ihr.mp hr), ?_⟩
      intro a ha b hb
      rcases List.mem_cons.mp hb with hb | hb
      · rw [hb]
        exact h1 a ha
      · exact Nat.lt_trans (h1 a ha) (h2 b hb)
    · intro h
      obtain ⟨p1, p2, p3⟩ := List.pairwise_append.mp h
      obtain ⟨q1, q2⟩ := List.pairwise_cons.mp p2
      exact ⟨fun y hy => p3 y hy k List.mem_cons_self, q1, ihl.mpr p1, ihr.mpr q2⟩

/-- Balance keeps the search-tree property, given the key bounds of the subtrees. -/
theorem RBTree.balance_isBST (c : Color) (l : RBTree) (k : Nat) (r : RBTree)
    (hl : l.isBST) (hr : r.isBST) (hlk : ∀ y ∈ l.toList, y < k)
    (hkr : ∀ y ∈ r.toList, k < y) : (RBTree.balance c l k r).isBST := by
  rw [RBTree.isBST_iff_pairwise, RBTree.balance_toList]
  rw [RBTree.isBST_iff_pairwise] at hl hr
  apply List.pairwise_append.mpr
  refine ⟨hl, List.Pairwise.cons (fun b hb => hkr b hb) hr, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with hb | hb
  · rw [hb]
    exact hlk a ha
  · exact Nat.lt_trans (hlk a ha) (hkr b hb)

/-- Insertion into a search tree keeps it a search tree. -/
theorem RBTree.ins_isBST (t : RBTree) (x : Nat) (h : t.isBST) : (t.ins x).isBST := by
  induction t with
  | leaf => simp [RBTree.ins, RBTree.isBST, RBTree.toList]
  | node c l k r ihl ihr =>
    obtain ⟨hlk, hkr, hbl, hbr⟩ := id h
    by_cases hxk : x < k
    · have e : (RBTree.node c l k r).ins x = RBTree.balance c (l.ins x) k r := by
        simp [RBTree.ins, hxk]
      rw [e]
      apply RBTree.balance_isBST c (l.ins x) k r (ihl hbl) hbr
      · intro y hy
        rcases (RBTree.ins_toList l x y).mp hy with hy | hy
        · exact hlk y hy
        · rw [hy]
          exact hxk
      · exact hkr
    · by_cases hkx : k < x
      · have e : (RBTree.node c l k r).ins x = RBTree.balance c l k (r.ins x) := by
          simp [RBTree.ins, hxk, hkx]
        rw [e]
        apply RBTree.balance_isBST c l k (r.ins x) hbl (ihr hbr) hlk
        intro y hy
        rcases (RBTree.ins_toList r x y).mp hy with hy | hy
        · exact hkr y hy
        · rw [hy]
          exact hkx
      · have e : (RBTree.node c l k r).ins x = RBTree.node c l k r := by
          simp [RBTree.ins, hxk, hkx]
        rw [e]
        exact h

/-- Recoloring the root keeps the search-tree property. -/
theorem RBTree.makeBlack_isBST (t : RBTree) (h : t.isBST) : (t.makeBlack).isBST := by
  cases t with
  | leaf => exact h
  | node c l k r => exact h

/-- A left child whose children are free of red-red pairs is itself free of red-red
pairs, provided it does not have the two red-red shapes that balance repairs. -/
theorem RBTree.noRedRed_of_noPattern_l (l : RBTree) (hlo : l.childrenOK)
    (h1 : ∀ a x b y c, l ≠ .node .red (.node .red a x b) y c)
    (h2 : ∀ a x b y c, l ≠ .node .red a x (.node .red b y c)) : l.noRedRed := by
  cases l with
  | leaf => trivial
  | node cl a x b =>
    simp only [RBTree.childrenOK] at hlo
    simp only [RBTree.noRedRed]
    refine ⟨fun hc => ?_, hlo.1, hlo.2⟩
    subst hc
    constructor
    · cases a with
      | leaf => rfl
      | node ca a1 x1 b1 =>
        cases ca with
        | black => rfl
        | red => exact absurd rfl (h1 a1 x1 b1 x b)
    · cases b with
      | leaf => rfl
      | node cb b1 y1 c1 =>
        cases cb with
        | black => rfl
        | red => exact absurd rfl (h2 a x b1 y1 c1)

/-- A right child whose children are free of red-red pairs is itself free of
red-red pairs, provided it does not have the two red-red shapes that balance
repairs on the right. -/
theorem RBTree.noRedRed_of_noPattern_r (r : RBTree) (hro : r.childrenOK)
    (h3 : ∀ b y c z d, r ≠ .node .red (.node .red b y c) z d)
    (h4 : ∀ b y c z d, r ≠ .node .red b y (.node .red c z d)) : r.noRedRed := by
  cases r with
  | leaf => trivial
  | node cr a x b =>
    simp only [RBTree.childrenOK] at hro
    simp only [RBTree.noRedRed]
    refine ⟨fun hc => ?_, hro.1, hro.2⟩
    subst hc
    constructor
    · cases a with
      | leaf => rfl
      | node ca a1 x1 b1 =>
        cases ca with
        | black => rfl
        | red => exact absurd rfl (h3 a1 x1 b1 x b)
    · cases b with
      | leaf => rfl
      | node cb b1 y1 c1 =>
        cases cb with
        | black => rfl
        | red => exact absurd rfl (h4 a x b1 y1 c1)

/-- Balance: black heights are preserved, the children of the result are free of
red-red pairs, and the result is free of red-red pairs when it is black. -/
theorem RBTree.balance_spec (c : Color) (l : RBTree) (k : Nat) (r : RBTree)
    (hl : l.BlackBalanced) (hr : r.BlackBalanced) (hbh : l.bh = r.bh)
    (hlo : l.childrenOK) (hro : r.childrenOK) (hone : l.noRedRed ∨ r.noRedRed)
    (hred : c = .red → l.noRedRed ∧ r.noRedRed) :
    (RBTree.balance c l k r).BlackBalanced ∧
      (RBTree.balance c l k r).bh = (RBTree.node c l k r).bh ∧
      (RBTree.balance c l k r).childrenOK ∧
      (c = .black → (RBTree.balance c l k r).noRedRed) := by
  cases c with
  | red =>
    have e : RBTree.balance .red l k r = .node .red l k r := by
      simp [RBTree.balance]
    obtain ⟨hl1, hr1⟩ := hred rfl
    rw [e]
    refine ⟨?_, rfl, ⟨hl1, hr1⟩, fun h => by cases h⟩
    simp only [RBTree.BlackBalanced]
    exact ⟨hl, hr, hbh⟩
  | black =>
    unfold RBTree.balance
    split
    all_goals first
      | (simp_all [RBTree.BlackBalanced, RBTree.bh, RBTree.noRedRed, RBTree.childrenOK,
          RBTree.color]; try omega)
      | skip
    rename_i p1 p2 p3 p4
    exact ⟨RBTree.noRedRed_of_noPattern_l _ hlo p1 p2, RBTree.noRedRed_of_noPattern_r _ hro p3 p4⟩

/-- A tree whose children are free of red-red pairs (the tree itself may be a red
node with a red child, as produced by insertion). -/
theorem RBTree.childrenOK_of_noRedRed (t : RBTree) (h : t.noRedRed) : t.childrenOK := by
  cases t with
  | leaf => trivial
  | node c l k r =>
    simp only [RBTree.noRedRed] at h
    exact ⟨h.2.1, h.2.2⟩

/-- The output of balance is a node. -/
theorem RBTree.balance_isNode (c : Color) (l : RBTree) (k : Nat) (r : RBTree) :
    ∃ c' l' k' r', RBTree.balance c l k r = .node c' l' k' r' := by
  unfold RBTree.balance
  split
  all_goals exact ⟨_, _, _, _, rfl⟩

/-- The output of insertion is a node. -/
theorem RBTree.ins_isNode (t : RBTree) (x : Nat) :
    ∃ c l k r, t.ins x = .node c l k r := by
  cases t with
  | leaf => exact ⟨.red, .leaf, x, .leaf, rfl⟩
  | node c l k r =>
    unfold RBTree.ins
    split
    · exact RBTree.balance_isNode _ _ _ _
    · split
      · exact RBTree.balance_isNode _ _ _ _
      · exact ⟨c, l, k, r, rfl⟩

/-- Insertion invariant: the output has the same black height, its children are
free of red-red pairs, and it is free of red-red pairs when the input root is
black. -/
theorem RBTree.ins_spec (t : RBTree) (x : Nat) (hnr : t.noRedRed) (hbb : t.BlackBalanced) :
    (t.ins x).BlackBalanced ∧ (t.ins x).bh = t.bh ∧ (t.ins x).childrenOK ∧
      (t.color = .black → (t.ins x).noRedRed) := by
  induction t with
  | leaf =>
    simp [RBTree.ins, RBTree.BlackBalanced, RBTree.bh, RBTree.childrenOK, RBTree.noRedRed,
      RBTree.color]
  | node c l k r ihl ihr =>
    simp only [RBTree.noRedRed] at hnr
    simp only [RBTree.BlackBalanced] at hbb
    obtain ⟨hcol, hlnr, hrnr⟩ := hnr
    obtain ⟨hlbb, hrbb, hbh⟩ := hbb
    by_cases hxk : x < k
    · have e : (RBTree.node c l k r).ins x = RBTree.balance c (l.ins x) k r := by
        simp [RBTree.ins, hxk]
      obtain ⟨I1, I2, I3, I4⟩ := ihl hlnr hlbb
      rw [e]
      obtain ⟨B1, B2, B3, B4⟩ := RBTree.balance_spec c (l.ins x) k r I1 hrbb
        (by rw [I2]; exact hbh) I3 (RBTree.childrenOK_of_noRedRed r hrnr) (Or.inr hrnr)
        (fun hc => ⟨I4 (by have := hcol hc; exact this.1), hrnr⟩)
      refine ⟨B1, ?_, B3, B4⟩
      rw [B2]
      simp [RBTree.bh, I2]
    · by_cases hkx : k < x
      · have e : (RBTree.node c l k r).ins x = RBTree.balance c l k (r.ins x) := by
          simp [RBTree.ins, hxk, hkx]
        obtain ⟨I1, I2, I3, I4⟩ := ihr hrnr hrbb
        rw [e]
        obtain ⟨B1, B2, B3, B4⟩ := RBTree.balance_spec c l k (r.ins x) hlbb I1
          (by rw [I2]; exact hbh) (RBTree.childrenOK_of_noRedRed l hlnr) I3 (Or.inl hlnr)
          (fun hc => ⟨hlnr, I4 (hcol hc).2⟩)
        refine ⟨B1, ?_, B3, B4⟩
        rw [B2]
        simp [RBTree.bh]
      · have e : (RBTree.node c l k r).ins x = RBTree.node c l k r := by
          simp [RBTree.ins, hxk, hkx]
        rw [e]
        refine ⟨?_, rfl, ?_, fun _ => ?_⟩
        · simp only [RBTree.BlackBalanced]
          exact ⟨hlbb, hrbb, hbh⟩
        · simp only [RBTree.childrenOK]
          exact ⟨hlnr, hrnr⟩
        · simp only [RBTree.noRedRed]
          exact ⟨hcol, hlnr, hrnr⟩

/-- After an insertion the root is black. -/
theorem RBTree.insert_color (t : RBTree) (x : Nat) : (t.insert x).color = .black := by
  obtain ⟨c, l, k, r, e⟩ := RBTree.ins_isNode t x
  unfold RBTree.insert
  rw [e]
  rfl

/-- Inserting into a red-black tree gives a tree in which no red node has a red
child. -/
theorem RBTree.insert_noRedRed (t : RBTree) (x : Nat) (h : t.IsRB) :
    (t.insert x).noRedRed := by
  obtain ⟨hcol, hnr, hbb⟩ := h
  obtain ⟨_, _, _, hblack⟩ := RBTree.ins_spec t x hnr hbb
  have hn := hblack hcol
  obtain ⟨c, l, k, r, e⟩ := RBTree.ins_isNode t x
  rw [e] at hn
  unfold RBTree.insert
  rw [e]
  simp only [RBTree.makeBlack, RBTree.noRedRed] at hn ⊢
  exact ⟨fun hc => (by cases hc), hn.2.1, hn.2.2⟩

/-- Inserting into a red-black tree keeps the same number of black nodes on all
paths from the root to an empty subtree. -/
theorem RBTree.insert_BlackBalanced (t : RBTree) (x : Nat) (h : t.IsRB) :
    (t.insert x).BlackBalanced := by
  obtain ⟨hcol, hnr, hbb⟩ := h
  obtain ⟨hB, _, _, _⟩ := RBTree.ins_spec t x hnr hbb
  obtain ⟨c, l, k, r, e⟩ := RBTree.ins_isNode t x
  rw [e] at hB
  unfold RBTree.insert
  rw [e]
  simp only [RBTree.makeBlack, RBTree.BlackBalanced] at hB ⊢
  exact hB

/-- Inserting a key into a binary search tree gives a binary search tree. -/
theorem RBTree.insert_isBST (t : RBTree) (x : Nat) (h : t.isBST) :
    (t.insert x).isBST := by
  have hI := RBTree.ins_isBST t x h
  obtain ⟨c, l, k, r, e⟩ := RBTree.ins_isNode t x
  rw [e] at hI
  unfold RBTree.insert
  rw [e]
  simp only [RBTree.makeBlack, RBTree.isBST] at hI ⊢
  exact hI

/-- A tree is in search-tree order exactly when the explicit key-order condition holds at
every node of the tree. -/
theorem RBTree.isBST_iff_nodes (t : RBTree) :
    t.isBST ↔ ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) := by
  induction t with
  | leaf => simp [RBTree.isBST, RBTree.subtrees]
  | node c l k r ihl ihr =>
    constructor
    · intro hB c' l' k' r' hmem
      obtain ⟨hlk, hkr, hbl, hbr⟩ := id hB
      simp only [RBTree.subtrees, List.mem_cons, List.mem_append] at hmem
      rcases hmem with hmem | hmem | hmem
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := RBTree.node.inj hmem
        exact ⟨hlk, hkr⟩
      · exact (ihl.mp hbl) c' l' k' r' hmem
      · exact (ihr.mp hbr) c' l' k' r' hmem
    · intro h
      have hroot := h c l k r (by simp [RBTree.subtrees])
      simp only [RBTree.isBST]
      refine ⟨hroot.1, hroot.2, ihl.mpr ?_, ihr.mpr ?_⟩
      · intro c' l' k' r' hmem
        exact h c' l' k' r' (by simp [RBTree.subtrees, hmem])
      · intro c' l' k' r' hmem
        exact h c' l' k' r' (by simp [RBTree.subtrees, hmem])

/-- A tree has no red node with a red child exactly when the explicit condition holds at
every node of the tree. -/
theorem RBTree.noRedRed_iff_nodes (t : RBTree) :
    t.noRedRed ↔ ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      (c = .red → l.color = .black ∧ r.color = .black) := by
  induction t with
  | leaf => simp [RBTree.noRedRed, RBTree.subtrees]
  | node c l k r ihl ihr =>
    constructor
    · intro hB c' l' k' r' hmem
      obtain ⟨hc, hl, hr⟩ := id hB
      simp only [RBTree.subtrees, List.mem_cons, List.mem_append] at hmem
      rcases hmem with hmem | hmem | hmem
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := RBTree.node.inj hmem
        exact hc
      · exact (ihl.mp hl) c' l' k' r' hmem
      · exact (ihr.mp hr) c' l' k' r' hmem
    · intro h
      have hroot := h c l k r (by simp [RBTree.subtrees])
      simp only [RBTree.noRedRed]
      refine ⟨hroot, ihl.mpr ?_, ihr.mpr ?_⟩
      · intro c' l' k' r' hmem
        exact h c' l' k' r' (by simp [RBTree.subtrees, hmem])
      · intro c' l' k' r' hmem
        exact h c' l' k' r' (by simp [RBTree.subtrees, hmem])

/-- Every path from a node to an empty subtree has the same number of black nodes exactly
when the two subtrees of every node have equal black counts. -/
theorem RBTree.BlackBalanced_iff_nodes (t : RBTree) :
    t.BlackBalanced ↔ ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      l.bh = r.bh := by
  induction t with
  | leaf => simp [RBTree.BlackBalanced, RBTree.subtrees]
  | node c l k r ihl ihr =>
    constructor
    · intro hB c' l' k' r' hmem
      obtain ⟨hl, hr, hd⟩ := id hB
      simp only [RBTree.subtrees, List.mem_cons, List.mem_append] at hmem
      rcases hmem with hmem | hmem | hmem
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := RBTree.node.inj hmem
        exact hd
      · exact (ihl.mp hl) c' l' k' r' hmem
      · exact (ihr.mp hr) c' l' k' r' hmem
    · intro h
      have hroot := h c l k r (by simp [RBTree.subtrees])
      simp only [RBTree.BlackBalanced]
      refine ⟨ihl.mpr ?_, ihr.mpr ?_, hroot⟩
      · intro c' l' k' r' hmem
        exact h c' l' k' r' (by simp [RBTree.subtrees, hmem])
      · intro c' l' k' r' hmem
        exact h c' l' k' r' (by simp [RBTree.subtrees, hmem])

/-- The set of keys after an insertion is the old set plus the new key. -/
theorem RBTree.toList_insert (t : RBTree) (x y : Nat) :
    y ∈ (t.insert x).toList ↔ y ∈ t.toList ∨ y = x := by
  unfold RBTree.insert
  rw [RBTree.makeBlack_toList]
  exact RBTree.ins_toList t x y

/-- Inserting a key into a tree whose nodes all have smaller keys on the left and larger
keys on the right gives a tree with the same property at every node. -/
theorem RBTree.insert_keeps_order (t : RBTree) (x : Nat)
    (h : ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y)) :
    ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ (t.insert x).subtrees →
      (∀ y ∈ l.toList, y < k) ∧ (∀ y ∈ r.toList, k < y) :=
  (RBTree.isBST_iff_nodes (t.insert x)).mp (RBTree.insert_isBST t x ((RBTree.isBST_iff_nodes t).mpr h))

/-- Inserting into a tree with a black root, in which no red node has a red child and the
two subtrees of every node have equal black counts, gives a tree in which no red node has
a red child. -/
theorem RBTree.insert_no_red_child (t : RBTree) (x : Nat)
    (hroot : t.color = .black) (hrr : ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      (c = .red → l.color = .black ∧ r.color = .black)) (hbb : ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      l.bh = r.bh) :
    ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ (t.insert x).subtrees →
      (c = .red → l.color = .black ∧ r.color = .black) := by
  have hRB : t.IsRB := by
    unfold RBTree.IsRB
    exact ⟨hroot, (RBTree.noRedRed_iff_nodes t).mpr hrr, (RBTree.BlackBalanced_iff_nodes t).mpr hbb⟩
  exact (RBTree.noRedRed_iff_nodes (t.insert x)).mp (RBTree.insert_noRedRed t x hRB)

/-- Inserting into a tree with a black root, in which no red node has a red child and the
two subtrees of every node have equal black counts, gives a tree in which the two subtrees
of every node again have equal black counts. -/
theorem RBTree.insert_same_black_height (t : RBTree) (x : Nat)
    (hroot : t.color = .black) (hrr : ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      (c = .red → l.color = .black ∧ r.color = .black)) (hbb : ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ t.subtrees →
      l.bh = r.bh) :
    ∀ (c : Color) (l : RBTree) (k : Nat) (r : RBTree), RBTree.node c l k r ∈ (t.insert x).subtrees →
      l.bh = r.bh := by
  have hRB : t.IsRB := by
    unfold RBTree.IsRB
    exact ⟨hroot, (RBTree.noRedRed_iff_nodes t).mpr hrr, (RBTree.BlackBalanced_iff_nodes t).mpr hbb⟩
  exact (RBTree.BlackBalanced_iff_nodes (t.insert x)).mp (RBTree.insert_BlackBalanced t x hRB)
