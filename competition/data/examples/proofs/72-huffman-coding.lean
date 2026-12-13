/-
Huffman coding of characters: complete proofs for the code tree, encoding,
decoding and prefix-freeness.

This file has the same definitions and theorem statements as the statements
file, now fully proved. The termination of the merging loop uses the length of
the forest, which the insertion keeps one longer than before. Encoding and decoding
are linked by a walk lemma: the walk from the root along the bits of a code of a
character ends at that character's leaf and returns the remaining bits. The round
trip then follows by induction on the message, and prefix-freeness by induction on
the tree, since two codes of the same tree branch on their first bit.
-/

/-- A full binary code tree: a leaf carries a character and its weight, and an
internal node has a left and a right subtree. -/
inductive HTree where
  | leaf : Char → Nat → HTree
  | node : HTree → HTree → HTree

/-- The weight of a tree: the sum of the weights of its leaves. -/
def HTree.weight : HTree → Nat
  | .leaf _ w => w
  | .node l r => l.weight + r.weight

/-- The leaves of a tree, as (character, weight) pairs, from left to right. -/
def HTree.leaves : HTree → List (Char × Nat)
  | .leaf c w => [(c, w)]
  | .node l r => l.leaves ++ r.leaves

/-- The weighted depth sum of a tree whose root is at depth `d`: the sum over the
leaves of the leaf weight times the depth of the leaf. -/
def HTree.depthSum : Nat → HTree → Nat
  | d, .leaf _ w => w * d
  | d, .node l r => l.depthSum (d + 1) + r.depthSum (d + 1)

/-- The weighted path length of a tree, with the root at depth zero. -/
def HTree.wpl (t : HTree) : Nat :=
  t.depthSum 0

/-- Whether a tree is an internal node (a tree with at least two leaves). -/
def HTree.isNode : HTree → Bool
  | .leaf _ _ => false
  | .node _ _ => true

/-- Inserts a tree into a forest sorted by weight, before the first tree of larger
weight. -/
def insertByWeight (t : HTree) : List HTree → List HTree
  | [] => [t]
  | u :: us => if t.weight ≤ u.weight then t :: u :: us else u :: insertByWeight t us

/-- Inserting a tree into a forest makes the forest one tree longer. -/
theorem insertByWeight_length (t : HTree) (ts : List HTree) :
    (insertByWeight t ts).length = ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    unfold insertByWeight
    split
    · simp
    · simp [ih]

/-- Huffman's merging loop: the two lightest trees are joined under a new node, which
is inserted back into the forest, until a single tree remains. An empty forest gives
a dummy leaf. -/
def buildHuffman : List HTree → HTree
  | [] => .leaf ' ' 0
  | [t] => t
  | t1 :: t2 :: rest => buildHuffman (insertByWeight (.node t1 t2) rest)
termination_by ts => ts.length
decreasing_by
  simp [insertByWeight_length]

/-- The Huffman code tree of a table of (character, frequency) pairs. -/
def huffman (freqs : List (Char × Nat)) : HTree :=
  buildHuffman (freqs.foldr (fun p acc => insertByWeight (.leaf p.1 p.2) acc) [])

/-- The code of a character: the path from the root to the first leaf carrying it,
where left is `false` and right is `true`. -/
def HTree.code : HTree → Char → Option (List Bool)
  | .leaf d _, c => if d = c then some [] else none
  | .node l r, c =>
    match l.code c with
    | some p => some (false :: p)
    | none => (r.code c).map (true :: ·)

/-- The bit string of a message: the concatenation of the codes of its characters. -/
def HTree.encode (t : HTree) (msg : List Char) : List Bool :=
  msg.flatMap (fun c => (t.code c).getD [])

/-- Walks down the tree following the bits, and returns the character of the leaf
reached together with the unused bits; `none` if the bits run out first. -/
def HTree.walk : HTree → List Bool → Option (Char × List Bool)
  | .leaf c _, bs => some (c, bs)
  | .node _ _, [] => none
  | .node l r, b :: bs => if b then r.walk bs else l.walk bs

/-- A walk consumes no more bits than it is given. -/
theorem walk_length_le (t : HTree) : ∀ (bs : List Bool) (c : Char) (rest : List Bool),
    t.walk bs = some (c, rest) → rest.length ≤ bs.length := by
  induction t with
  | leaf d w =>
    intro bs c rest h
    simp only [HTree.walk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, h2⟩ := h
    subst h2
    exact Nat.le_refl _
  | node l r ihl ihr =>
    intro bs c rest h
    cases bs with
    | nil => simp [HTree.walk] at h
    | cons b bs' =>
      unfold HTree.walk at h
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        have := ihr bs' c rest h
        simp only [List.length_cons]
        omega
      | false =>
        simp at h
        have := ihl bs' c rest h
        simp only [List.length_cons]
        omega

/-- A walk from an internal node consumes at least one bit. -/
theorem walk_length_lt (l r : HTree) (bs : List Bool) (c : Char) (rest : List Bool)
    (h : (HTree.node l r).walk bs = some (c, rest)) : rest.length < bs.length := by
  cases bs with
  | nil => simp [HTree.walk] at h
  | cons b bs' =>
    have hle : rest.length ≤ bs'.length := by
      unfold HTree.walk at h
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        exact walk_length_le r bs' c rest h
      | false =>
        simp at h
        exact walk_length_le l bs' c rest h
    simp only [List.length_cons]
    omega

/-- Decodes a bit string with a code tree: from the root of an internal node, walk
down following the bits; each walk ends at a leaf and emits its character, and the
decoding continues from the root with the unused bits. A single-leaf tree has the
empty code and decodes to nothing. -/
def HTree.decode : HTree → List Bool → List Char
  | .leaf _ _, _ => []
  | .node l r, bs =>
    match _h : (HTree.node l r).walk bs with
    | some (c, rest) => c :: HTree.decode (.node l r) rest
    | none => []
termination_by _ bs => bs.length
decreasing_by
  all_goals first
    | exact walk_length_lt _ _ _ _ _ ‹_›
    | simp_all

/-- Walking the bits of a code of a character from the root reaches the leaf of that
character, and returns the bits that follow the code. -/
theorem walk_code (t : HTree) (c : Char) (p : List Bool) (h : t.code c = some p)
    (rest : List Bool) : t.walk (p ++ rest) = some (c, rest) := by
  induction t generalizing p with
  | leaf d w =>
    unfold HTree.code at h
    split at h
    · rename_i hdc
      simp only [Option.some.injEq] at h
      subst h
      subst hdc
      simp [HTree.walk]
    · simp at h
  | node l r ihl ihr =>
    unfold HTree.code at h
    split at h
    · rename_i p' hl
      simp only [Option.some.injEq] at h
      subst h
      have := ihl p' hl
      unfold HTree.walk
      simp only [List.cons_append, Bool.false_eq_true, ↓reduceIte]
      exact this
    · rename_i hl
      cases hr : r.code c with
      | none => simp [hr] at h
      | some p' =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst h
        have := ihr p' hr
        unfold HTree.walk
        simp only [List.cons_append, ↓reduceIte]
        exact this

/-- The code of a character in an internal node starts with a bit. -/
theorem code_node_ne_nil (l r : HTree) (c : Char) (p : List Bool)
    (h : (HTree.node l r).code c = some p) : p ≠ [] := by
  unfold HTree.code at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp
  · cases hr : r.code c with
    | none => simp [hr] at h
    | some p' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      simp

/-- Every character occurring as a leaf has a code. -/
theorem code_isSome (t : HTree) (c : Char) (hc : c ∈ t.leaves.map Prod.fst) :
    ∃ p, t.code c = some p := by
  induction t with
  | leaf d w =>
    simp only [HTree.leaves, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨[], by simp [HTree.code]⟩
  | node l r ihl ihr =>
    simp only [HTree.leaves, List.map_append, List.mem_append] at hc
    unfold HTree.code
    rcases hc with hc | hc
    · obtain ⟨p, hp⟩ := ihl hc
      exact ⟨false :: p, by simp [hp]⟩
    · obtain ⟨p, hp⟩ := ihr hc
      cases hl : l.code c with
      | some q => exact ⟨false :: q, by simp⟩
      | none => exact ⟨true :: p, by simp [hp]⟩

/-- The round trip for an internal tree and a message using only its characters. -/
theorem decode_encode_node (l r : HTree) (msg : List Char)
    (hmsg : ∀ c ∈ msg, c ∈ (HTree.node l r).leaves.map Prod.fst) :
    (HTree.node l r).decode ((HTree.node l r).encode msg) = msg := by
  induction msg with
  | nil =>
    simp [HTree.encode, HTree.decode, HTree.walk]
  | cons c msg ih =>
    have hc : c ∈ (HTree.node l r).leaves.map Prod.fst := hmsg c (List.mem_cons_self)
    have ih' := ih (fun x hx => hmsg x (List.mem_cons_of_mem _ hx))
    obtain ⟨p, hp⟩ := code_isSome (HTree.node l r) c hc
    have henc : (HTree.node l r).encode (c :: msg) =
        p ++ (HTree.node l r).encode msg := by
      simp [HTree.encode, hp]
    have hw := walk_code (HTree.node l r) c p hp ((HTree.node l r).encode msg)
    rw [henc]
    unfold HTree.decode
    rw [hw]
    simp only
    rw [ih']

/-- Decoding the encoding of a message gives back the message, provided every
character of the message is a leaf of the tree and the tree is an internal node. -/
theorem HTree.decode_encode (t : HTree) (hn : t.isNode = true) (msg : List Char)
    (hmsg : ∀ c ∈ msg, c ∈ t.leaves.map Prod.fst) :
    t.decode (t.encode msg) = msg := by
  cases t with
  | leaf d w => simp [HTree.isNode] at hn
  | node l r => exact decode_encode_node l r msg hmsg

/-- The code is prefix-free: a codeword that is a prefix of another codeword is equal
to it. -/
theorem HTree.code_prefix_free (t : HTree) (c₁ c₂ : Char) (p₁ p₂ : List Bool)
    (h₁ : t.code c₁ = some p₁) (h₂ : t.code c₂ = some p₂) (hp : List.IsPrefix p₁ p₂) :
    p₁ = p₂ := by
  induction t generalizing c₁ c₂ p₁ p₂ with
  | leaf d w =>
    unfold HTree.code at h₁ h₂
    split at h₁ <;> split at h₂
    all_goals simp_all
  | node l r ihl ihr =>
    unfold HTree.code at h₁ h₂
    obtain ⟨s, hs⟩ := hp
    cases hl₁ : l.code c₁ with
    | some a =>
      simp only [hl₁, Option.some.injEq] at h₁
      subst h₁
      cases hl₂ : l.code c₂ with
      | some b =>
        simp only [hl₂, Option.some.injEq] at h₂
        subst h₂
        simp only [List.cons_append, List.cons.injEq, true_and] at hs
        have := ihl c₁ c₂ a b hl₁ hl₂ ⟨s, hs⟩
        rw [this]
      | none =>
        cases hr₂ : r.code c₂ with
        | none => simp [hl₂, hr₂] at h₂
        | some b =>
          simp only [hl₂, hr₂, Option.map_some, Option.some.injEq] at h₂
          subst h₂
          simp at hs
    | none =>
      cases hr₁ : r.code c₁ with
      | none => simp [hl₁, hr₁] at h₁
      | some a =>
        simp only [hl₁, hr₁, Option.map_some, Option.some.injEq] at h₁
        subst h₁
        cases hl₂ : l.code c₂ with
        | some b =>
          simp only [hl₂, Option.some.injEq] at h₂
          subst h₂
          simp at hs
        | none =>
          cases hr₂ : r.code c₂ with
          | none => simp [hl₂, hr₂] at h₂
          | some b =>
            simp only [hl₂, hr₂, Option.map_some, Option.some.injEq] at h₂
            subst h₂
            simp only [List.cons_append, List.cons.injEq, true_and] at hs
            have := ihr c₁ c₂ a b hr₁ hr₂ ⟨s, hs⟩
            rw [this]

/-! Minimum-weight cost of a multiset of weights (Huffman cost). -/

def hmin : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: ys => min x (hmin (y :: ys))

theorem hmin_le : ∀ (ws : List Nat) (x : Nat), x ∈ ws → hmin ws ≤ x
  | [], x, hx => by simp at hx
  | [y], x, hx => by
    simp only [List.mem_singleton] at hx
    simp [hmin, hx]
  | y :: z :: zs, x, hx => by
    simp only [hmin]
    rcases List.mem_cons.mp hx with h | h
    · subst h
      exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (hmin_le (z :: zs) x h)

theorem hmin_mem : ∀ (ws : List Nat), ws ≠ [] → hmin ws ∈ ws
  | [], h => absurd rfl h
  | [y], _ => by simp [hmin]
  | y :: z :: zs, _ => by
    have ih := hmin_mem (z :: zs) (by simp)
    simp only [hmin]
    rcases Nat.le_total y (hmin (z :: zs)) with h | h
    · rw [Nat.min_eq_left h]
      exact List.mem_cons_self
    · rw [Nat.min_eq_right h]
      exact List.mem_cons_of_mem _ ih

theorem hmin_eq (ws : List Nat) (m : Nat) (hm : m ∈ ws) (hle : ∀ x ∈ ws, m ≤ x) :
    hmin ws = m :=
  Nat.le_antisymm (hmin_le ws m hm) (hle _ (hmin_mem ws (by intro h; simp [h] at hm)))

theorem hcost_dec (ws : List Nat) (h : 2 ≤ ws.length) :
    ((hmin ws + hmin (ws.erase (hmin ws))) :: ((ws.erase (hmin ws)).erase
      (hmin (ws.erase (hmin ws))))).length < ws.length := by
  have h1 : hmin ws ∈ ws := hmin_mem ws (by intro e; simp [e] at h)
  have hl1 : (ws.erase (hmin ws)).length = ws.length - 1 := List.length_erase_of_mem h1
  have h2 : hmin (ws.erase (hmin ws)) ∈ ws.erase (hmin ws) :=
    hmin_mem _ (by intro e; simp only [e, List.length_nil] at hl1; omega)
  have hl2 : ((ws.erase (hmin ws)).erase (hmin (ws.erase (hmin ws)))).length =
      (ws.erase (hmin ws)).length - 1 := List.length_erase_of_mem h2
  simp only [List.length_cons]
  omega

def hcost (ws : List Nat) : Nat :=
  if _h : 2 ≤ ws.length then
    hmin ws + hmin (ws.erase (hmin ws)) +
      hcost ((hmin ws + hmin (ws.erase (hmin ws))) :: ((ws.erase (hmin ws)).erase (hmin (ws.erase (hmin ws)))))
  else 0
termination_by ws.length
decreasing_by
  exact hcost_dec ws _h

theorem hcost_eq (ws : List Nat) (h : 2 ≤ ws.length) :
    hcost ws = hmin ws + hmin (ws.erase (hmin ws)) +
      hcost ((hmin ws + hmin (ws.erase (hmin ws))) :: ((ws.erase (hmin ws)).erase
        (hmin (ws.erase (hmin ws))))) := by
  rw [hcost]
  simp only [h, ↓reduceDIte]

theorem hcost_small (ws : List Nat) (h : ws.length < 2) : hcost ws = 0 := by
  unfold hcost
  simp only [show ¬ 2 ≤ ws.length by omega, ↓reduceDIte]

theorem hmin_perm (ws vs : List Nat) (hp : ws.Perm vs) (hne : ws ≠ []) :
    hmin ws = hmin vs :=
  (hmin_eq vs (hmin ws) (hp.mem_iff.mp (hmin_mem ws hne))
    (fun x hx => hmin_le ws x (hp.mem_iff.mpr hx))).symm

theorem hcost_perm_aux (n : Nat) : ∀ (ws vs : List Nat), ws.length = n → ws.Perm vs →
    hcost ws = hcost vs := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ws vs hn hp
    by_cases h2 : 2 ≤ ws.length
    · have hvl : 2 ≤ vs.length := by
        have := hp.length_eq
        omega
      have hne : ws ≠ [] := by
        intro e
        simp [e] at h2
      have hm := hmin_perm ws vs hp hne
      have hmem : hmin vs ∈ ws := hp.mem_iff.mpr (hmin_mem vs (by intro e; simp [e] at hvl))
      have hp2 : (ws.erase (hmin vs)).Perm (vs.erase (hmin vs)) := hp.erase _
      have hne2 : ws.erase (hmin vs) ≠ [] := by
        intro e
        have := congrArg List.length e
        rw [List.length_erase_of_mem hmem] at this
        simp only [List.length_nil] at this
        omega
      have hm2 := hmin_perm _ _ hp2 hne2
      have hlt : ((hmin vs + hmin (vs.erase (hmin vs))) :: ((ws.erase (hmin vs)).erase
          (hmin (vs.erase (hmin vs))))).length < n := by
        have := hcost_dec ws h2
        rw [hm, hm2] at this
        rw [← hn]
        exact this
      have hrest : ((hmin vs + hmin (vs.erase (hmin vs))) :: ((ws.erase (hmin vs)).erase
          (hmin (vs.erase (hmin vs))))).Perm
          ((hmin vs + hmin (vs.erase (hmin vs))) :: ((vs.erase (hmin vs)).erase
          (hmin (vs.erase (hmin vs))))) :=
        List.Perm.cons _ (hp2.erase _)
      have hc := ih _ hlt _ _ rfl hrest
      rw [hcost_eq ws h2, hcost_eq vs hvl, hm, hm2]
      omega
    · have hvl : ¬ 2 ≤ vs.length := by
        have := hp.length_eq
        omega
      rw [hcost_small ws (by omega), hcost_small vs (by omega)]

theorem hcost_perm (ws vs : List Nat) (hp : ws.Perm vs) : hcost ws = hcost vs :=
  hcost_perm_aux ws.length ws vs rfl hp

/-- The depth profile of a tree rooted at depth `d`: each leaf as a pair (weight,
depth). -/
def prof : Nat → HTree → List (Nat × Nat)
  | d, .leaf _ w => [(w, d)]
  | d, .node l r => prof (d + 1) l ++ prof (d + 1) r

/-- Cost of a profile: the sum of weight times depth. -/
def pcost (P : List (Nat × Nat)) : Nat := (P.map fun e => e.1 * e.2).sum

/-- Kraft sum of a profile, scaled by `2^M`. -/
def pkraft (M : Nat) (P : List (Nat × Nat)) : Nat := (P.map fun e => 2 ^ (M - e.2)).sum

/-- The largest depth of a tree below its root. -/
def dbound : HTree → Nat
  | .leaf _ _ => 0
  | .node l r => 1 + max (dbound l) (dbound r)

theorem pcost_append (A B : List (Nat × Nat)) : pcost (A ++ B) = pcost A + pcost B := by
  simp [pcost, List.map_append, List.sum_append]

theorem pkraft_append (M : Nat) (A B : List (Nat × Nat)) :
    pkraft M (A ++ B) = pkraft M A + pkraft M B := by
  simp [pkraft, List.map_append, List.sum_append]

theorem depthSum_eq_pcost : ∀ (S : HTree) (d : Nat), S.depthSum d = pcost (prof d S)
  | .leaf c w, d => by simp [HTree.depthSum, prof, pcost]
  | .node l r, d => by
    simp only [HTree.depthSum, prof, pcost_append]
    rw [depthSum_eq_pcost l, depthSum_eq_pcost r]

theorem pcost_shift : ∀ (S : HTree) (d : Nat),
    pcost (prof (d + 1) S) = pcost (prof d S) + S.weight
  | .leaf c w, d => by
    simp [prof, pcost, HTree.weight, Nat.mul_succ]
  | .node l r, d => by
    simp only [prof, pcost_append, HTree.weight]
    have hl := pcost_shift l (d + 1)
    have hr := pcost_shift r (d + 1)
    have hl' := pcost_shift l d
    have hr' := pcost_shift r d
    omega

theorem weights_prof : ∀ (S : HTree) (d : Nat),
    (prof d S).map Prod.fst = S.leaves.map Prod.snd
  | .leaf c w, d => by simp [prof, HTree.leaves]
  | .node l r, d => by
    simp only [prof, HTree.leaves, List.map_append]
    rw [weights_prof l (d + 1), weights_prof r (d + 1)]

theorem prof_depth_le : ∀ (S : HTree) (d : Nat), ∀ e ∈ prof d S, e.2 ≤ d + dbound S
  | .leaf c w, d => by
    intro e he
    simp only [prof, List.mem_singleton] at he
    subst he
    simp [dbound]
  | .node l r, d => by
    intro e he
    simp only [prof, List.mem_append] at he
    have hl := prof_depth_le l (d + 1)
    have hr := prof_depth_le r (d + 1)
    simp only [dbound]
    rcases he with he | he
    · have := hl e he
      omega
    · have := hr e he
      omega

theorem pkraft_tree : ∀ (S : HTree) (M d : Nat), d + dbound S ≤ M →
    pkraft M (prof d S) = 2 ^ (M - d)
  | .leaf c w, M, d, h => by
    simp [prof, pkraft]
  | .node l r, M, d, h => by
    simp only [dbound] at h
    have hl := pkraft_tree l M (d + 1) (by omega)
    have hr := pkraft_tree r M (d + 1) (by omega)
    simp only [prof]
    rw [pkraft_append, hl, hr]
    have e : M - d = (M - (d + 1)) + 1 := by omega
    rw [e, Nat.pow_succ]
    omega

theorem pkraft_split (M D : Nat) : ∀ (P : List (Nat × Nat)), (∀ e ∈ P, e.2 ≤ D) → D ≤ M →
    ∃ k, pkraft M P = (P.map Prod.snd).count D * 2 ^ (M - D) + 2 ^ (M - D) * (2 * k)
  | [], _, _ => ⟨0, by simp [pkraft]⟩
  | e :: P, hD, hDM => by
    obtain ⟨k, hk⟩ := pkraft_split M D P (fun x hx => hD x (List.mem_cons_of_mem _ hx)) hDM
    have hcons : pkraft M (e :: P) = 2 ^ (M - e.2) + pkraft M P := by
      simp [pkraft]
    have hcount : ((e :: P).map Prod.snd).count D =
        (P.map Prod.snd).count D + (if e.2 = D then 1 else 0) := by
      rw [List.map_cons, List.count_cons]
      simp only [beq_iff_eq]
    by_cases he : e.2 = D
    · refine ⟨k, ?_⟩
      rw [hcons, hcount, hk, he]
      simp only [ite_true, Nat.add_mul, Nat.one_mul]
      omega
    · have hlt : e.2 < D := Nat.lt_of_le_of_ne (hD e List.mem_cons_self) he
      obtain ⟨t, ht⟩ : ∃ t, D = e.2 + t + 1 := ⟨D - e.2 - 1, by omega⟩
      refine ⟨k + 2 ^ t, ?_⟩
      have e1 : M - e.2 = (M - D + 1) + t := by omega
      have e3 : 2 ^ (M - e.2) = 2 ^ (M - D) * 2 * 2 ^ t := by
        rw [e1, Nat.pow_add, Nat.pow_succ]
      have e4 : 2 ^ (M - D) * 2 * 2 ^ t = 2 ^ (M - D) * (2 * 2 ^ t) := Nat.mul_assoc _ _ _
      rw [hcons, hcount, hk, ite_eq_right he, e3, e4, Nat.add_zero,
        show 2 * (k + 2 ^ t) = 2 * k + 2 * 2 ^ t from Nat.mul_add 2 k (2 ^ t), Nat.mul_add]
      omega

theorem pkraft_split_pos (M D : Nat) (P : List (Nat × Nat)) (hD : ∀ e ∈ P, e.2 ≤ D)
    (hDM : D ≤ M) (hk : pkraft M P = 2 ^ M) :
    ∃ k, (P.map Prod.snd).count D + 2 * k = 2 ^ D := by
  obtain ⟨k, hk'⟩ := pkraft_split M D P hD hDM
  refine ⟨k, ?_⟩
  have hX : 0 < 2 ^ (M - D) := Nat.two_pow_pos _
  have hM : 2 ^ M = 2 ^ (M - D) * 2 ^ D := by
    rw [← Nat.pow_add]
    congr 1
    omega
  apply Nat.eq_of_mul_eq_mul_left hX
  rw [← hM, ← hk, hk', Nat.mul_add, Nat.mul_comm (2 ^ (M - D)) _]

theorem swap_le (a1 a2 b1 b2 : Nat)
    (h : (a1 ≤ b1 ∧ a2 ≤ b2) ∨ (b1 ≤ a1 ∧ b2 ≤ a2)) :
    b1 * a2 + a1 * b2 ≤ a1 * a2 + b1 * b2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2
    simp only [Nat.add_mul, Nat.mul_add]
    omega

theorem pcost_perm (P Q : List (Nat × Nat)) (h : P.Perm Q) : pcost P = pcost Q := by
  unfold pcost
  exact List.Perm.sum_nat (h.map _)

theorem pkraft_perm (M : Nat) (P Q : List (Nat × Nat)) (h : (P.map Prod.snd).Perm (Q.map Prod.snd)) :
    pkraft M P = pkraft M Q := by
  unfold pkraft
  have h2 : (P.map fun e => 2 ^ (M - e.2)) = (P.map Prod.snd).map (fun d => 2 ^ (M - d)) := by
    simp [List.map_map, Function.comp_def]
  have h3 : (Q.map fun e => 2 ^ (M - e.2)) = (Q.map Prod.snd).map (fun d => 2 ^ (M - d)) := by
    simp [List.map_map, Function.comp_def]
  rw [h2, h3]
  exact List.Perm.sum_nat (h.map _)

/-- Swapping the weights of two entries: the new profile is not more expensive when
the weight order and the depth order agree. -/
theorem pcost_swap (a b : Nat × Nat) (R : List (Nat × Nat))
    (h : (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2)) :
    pcost ((b.1, a.2) :: (a.1, b.2) :: R) ≤ pcost (a :: b :: R) := by
  simp only [pcost, List.map_cons, List.sum_cons]
  have := swap_le a.1 a.2 b.1 b.2 h
  omega

theorem exists_maxdepth : ∀ (P : List (Nat × Nat)), P ≠ [] →
    ∃ D, (∀ e ∈ P, e.2 ≤ D) ∧ ∃ e ∈ P, e.2 = D
  | [], h => absurd rfl h
  | [e], _ => ⟨e.2, fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact Nat.le_refl _, e, List.mem_singleton_self e, rfl⟩
  | e :: f :: P, _ => by
    obtain ⟨D, hD, x, hx, hxD⟩ := exists_maxdepth (f :: P) (by simp)
    by_cases hle : e.2 ≤ D
    · refine ⟨D, ?_, x, List.mem_cons_of_mem _ hx, hxD⟩
      intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · subst hy
        exact hle
      · exact hD y hy
    · refine ⟨e.2, ?_, e, List.mem_cons_self, rfl⟩
      intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · subst hy
        exact Nat.le_refl _
      · have := hD y hy
        omega

theorem count_all_eq (D : Nat) : ∀ (P : List (Nat × Nat)), (∀ e ∈ P, e.2 = D) →
    (P.map Prod.snd).count D = P.length
  | [], _ => rfl
  | e :: P, h => by
    have he := h e List.mem_cons_self
    have hP := count_all_eq D P (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.count_cons, beq_iff_eq, List.length_cons, he, ite_true]
    omega

theorem count_pos_of_mem (P : List (Nat × Nat)) (e : Nat × Nat) (he : e ∈ P) :
    0 < (P.map Prod.snd).count e.2 := by
  rw [List.count_pos_iff]
  exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- The lightest weight of a profile. -/
def hm1 (P : List (Nat × Nat)) : Nat := hmin (P.map Prod.fst)

/-- The second lightest weight of a profile. -/
def hm2 (P : List (Nat × Nat)) : Nat := hmin ((P.map Prod.fst).erase (hm1 P))

theorem exchange (M : Nat) (P : List (Nat × Nat)) (hk : pkraft M P = 2 ^ M)
    (hM : ∀ e ∈ P, e.2 ≤ M) (hn : 2 ≤ P.length) :
    ∃ D : Nat, ∃ R : List (Nat × Nat), 1 ≤ D ∧ D ≤ M ∧ (∀ e ∈ R, e.2 ≤ D) ∧
      (hm1 P :: hm2 P :: R.map Prod.fst).Perm (P.map Prod.fst) ∧
      (D :: D :: R.map Prod.snd).Perm (P.map Prod.snd) ∧
      pcost ((hm1 P, D) :: (hm2 P, D) :: R) ≤ pcost P := by
  have hne : P ≠ [] := by
    intro h
    simp [h] at hn
  have hmapne : P.map Prod.fst ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
  obtain ⟨D, hDle, e0, he0, he0D⟩ := exists_maxdepth P hne
  have hDM : D ≤ M := he0D ▸ hM e0 he0
  obtain ⟨k, hkc⟩ := pkraft_split_pos M D P hDle hDM hk
  have hcpos : 0 < (P.map Prod.snd).count D := by
    have := count_pos_of_mem P e0 he0
    rw [he0D] at this
    exact this
  have hD1 : 1 ≤ D := by
    rcases Nat.eq_zero_or_pos D with hD0 | hD0
    · exfalso
      have hall : ∀ e ∈ P, e.2 = D := fun e he => by
        have := hDle e he
        omega
      have hc' := count_all_eq D P hall
      have h1 : 2 ^ D = 1 := by simp [hD0]
      omega
    · exact hD0
  have hcnt2 : 2 ≤ (P.map Prod.snd).count D := by
    have h2 : 2 ^ D = 2 ^ (D - 1) * 2 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    omega
  obtain ⟨a, ha, ha1⟩ : ∃ a ∈ P, a.1 = hm1 P := by
    obtain ⟨a, ha, h⟩ := List.mem_map.mp (hmin_mem _ hmapne)
    exact ⟨a, ha, h⟩
  have hPa : P.Perm (a :: P.erase a) := List.perm_cons_erase ha
  have hcount_erase : 0 < ((P.erase a).map Prod.snd).count D := by
    have hc := (hPa.map Prod.snd).count_eq D
    simp only [List.map_cons, List.count_cons, beq_iff_eq] at hc
    by_cases hh : a.2 = D
    · simp only [hh, ite_true] at hc
      omega
    · simp only [hh, ite_false] at hc
      omega
  obtain ⟨c, hcE, hc2⟩ : ∃ c ∈ P.erase a, c.2 = D := by
    obtain ⟨c, hc, hcD⟩ := List.mem_map.mp (List.count_pos_iff.mp hcount_erase)
    exact ⟨c, hc, hcD⟩
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = (P.erase a).erase c := ⟨_, rfl⟩
  have hPc : P.Perm (a :: c :: R1) := by
    rw [hR1]
    exact hPa.trans (List.Perm.cons a (List.perm_cons_erase hcE))
  have hR1P : ∀ e ∈ R1, e ∈ P := fun e he => by
    rw [hR1] at he
    exact List.mem_of_mem_erase (List.mem_of_mem_erase he)
  have hcP : c ∈ P := List.mem_of_mem_erase hcE
  have ha2 : a.2 ≤ D := hDle a ha
  have hcle1 : hm1 P ≤ c.1 := hmin_le _ c.1 (List.mem_map.mpr ⟨c, hcP, rfl⟩)
  have hQ1 : pcost ((c.1, a.2) :: (a.1, c.2) :: R1) ≤ pcost P := by
    have key := pcost_swap a c R1 (Or.inl ⟨by omega, by omega⟩)
    have := pcost_perm _ _ hPc
    omega
  obtain ⟨T, hT⟩ : ∃ T, T = (c.1, a.2) :: R1 := ⟨_, rfl⟩
  have hTle : ∀ e ∈ T, e.2 ≤ D := by
    intro e he
    rw [hT] at he
    rcases List.mem_cons.mp he with h | h
    · rw [h]
      exact ha2
    · exact hDle e (hR1P e h)
  have hQ1' : hm1 P * D + pcost T ≤ pcost P := by
    have hpc : pcost ((c.1, a.2) :: (a.1, c.2) :: R1) = hm1 P * D + pcost T := by
      rw [hT, ← ha1, hc2]
      simp only [pcost, List.map_cons, List.sum_cons]
      omega
    omega
  have hwP : (P.map Prod.fst).Perm (hm1 P :: T.map Prod.fst) := by
    have h1 := hPc.map Prod.fst
    rw [← ha1, hT]
    simpa using h1
  have hW2 : ((P.map Prod.fst).erase (hm1 P)).Perm (T.map Prod.fst) := by
    have := hwP.erase (hm1 P)
    simpa using this
  have hne2 : (P.map Prod.fst).erase (hm1 P) ≠ [] := by
    intro h
    have := hW2.length_eq
    rw [h, hT] at this
    simp at this
  have hm2mem : hm2 P ∈ T.map Prod.fst := hW2.mem_iff.mp (hmin_mem _ hne2)
  have hm2le : ∀ x ∈ T.map Prod.fst, hm2 P ≤ x := fun x hx => hmin_le _ x (hW2.mem_iff.mpr hx)
  have hdT : 0 < (T.map Prod.snd).count D := by
    have hc := (hPc.map Prod.snd).count_eq D
    rw [hT]
    simp only [List.map_cons, List.count_cons, beq_iff_eq] at hc ⊢
    rw [hc2] at hc
    by_cases hh : a.2 = D
    · simp only [hh, ↓reduceIte] at hc ⊢
      omega
    · simp only [hh, ↓reduceIte] at hc ⊢
      omega
  obtain ⟨g, hgT, hgD⟩ : ∃ g ∈ T, g.2 = D := by
    obtain ⟨g, hg, hgD⟩ := List.mem_map.mp (List.count_pos_iff.mp hdT)
    exact ⟨g, hg, hgD⟩
  obtain ⟨b, hb, hb1⟩ : ∃ b ∈ T, b.1 = hm2 P := by
    obtain ⟨b, hb, h⟩ := List.mem_map.mp hm2mem
    exact ⟨b, hb, h⟩
  have hdP : (P.map Prod.snd).Perm (a.2 :: D :: R1.map Prod.snd) := by
    have h1 := hPc.map Prod.snd
    simpa [hc2] using h1
  have hTsnd : T.map Prod.snd = a.2 :: R1.map Prod.snd := by
    rw [hT]
    simp
  by_cases hbD : b.2 = D
  · refine ⟨D, T.erase b, hD1, hDM, ?_, ?_, ?_, ?_⟩
    · intro e he
      exact hTle e (List.mem_of_mem_erase he)
    · have hTw : (T.map Prod.fst).Perm (hm2 P :: (T.erase b).map Prod.fst) := by
        have := (List.perm_cons_erase hb).map Prod.fst
        simpa [hb1] using this
      exact (List.Perm.cons _ hTw.symm).trans hwP.symm
    · have hTs : (T.map Prod.snd).Perm (b.2 :: (T.erase b).map Prod.snd) := by
        have := (List.perm_cons_erase hb).map Prod.snd
        simpa using this
      rw [hbD] at hTs
      have hTs' : (a.2 :: R1.map Prod.snd).Perm (D :: (T.erase b).map Prod.snd) := by
        rw [← hTsnd]
        exact hTs
      exact ((List.Perm.cons D hTs'.symm).trans (List.Perm.swap a.2 D _)).trans hdP.symm
    · have hcostT := pcost_perm _ _ (List.perm_cons_erase hb)
      have hcostb : pcost (b :: T.erase b) = hm2 P * D + pcost (T.erase b) := by
        simp only [pcost, List.map_cons, List.sum_cons, hb1, hbD]
      have hout : pcost ((hm1 P, D) :: (hm2 P, D) :: T.erase b) = hm1 P * D + pcost T := by
        rw [hcostT, hcostb]
        simp only [pcost, List.map_cons, List.sum_cons]
      omega
  · have hgb : g ≠ b := by
      intro e
      rw [e] at hgD
      exact hbD hgD
    have hgE : g ∈ T.erase b := (List.mem_erase_of_ne hgb).mpr hgT
    obtain ⟨T2, hT2⟩ : ∃ T2, T2 = (T.erase b).erase g := ⟨_, rfl⟩
    have hTperm3 : T.Perm (b :: g :: T2) := by
      rw [hT2]
      exact (List.perm_cons_erase hb).trans (List.Perm.cons b (List.perm_cons_erase hgE))
    have hcond : b.1 ≤ g.1 ∧ b.2 ≤ g.2 :=
      ⟨by rw [hb1]; exact hm2le g.1 (List.mem_map.mpr ⟨g, hgT, rfl⟩),
        by rw [hgD]; exact hTle b hb⟩
    have hsw := pcost_swap b g T2 (Or.inl hcond)
    refine ⟨D, (g.1, b.2) :: T2, hD1, hDM, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with h | h
      · rw [h]
        exact hTle b hb
      · exact hTle e (hTperm3.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    · have hTw : (T.map Prod.fst).Perm (hm2 P :: g.1 :: T2.map Prod.fst) := by
        have := hTperm3.map Prod.fst
        simpa [hb1] using this
      exact (List.Perm.cons _ hTw.symm).trans hwP.symm
    · have hTs : (T.map Prod.snd).Perm (b.2 :: D :: T2.map Prod.snd) := by
        have := hTperm3.map Prod.snd
        simpa [hgD] using this
      have hTs' : (a.2 :: R1.map Prod.snd).Perm (b.2 :: D :: T2.map Prod.snd) := by
        rw [← hTsnd]
        exact hTs
      exact (((List.Perm.cons D (List.Perm.swap D b.2 _)).symm.trans
        (List.Perm.cons D hTs'.symm)).trans ((List.Perm.swap a.2 D _).trans hdP.symm))
    · have hTc := pcost_perm _ _ hTperm3
      rw [hTc] at hQ1'
      simp only [pcost, List.map_cons, List.sum_cons] at hQ1' hsw ⊢
      rw [hb1, hgD] at hQ1' hsw
      omega

/-- Lower bound on profiles: the Huffman cost of the weights is at most the cost of any
profile with a valid Kraft sum. -/
theorem lb_profile (n : Nat) : ∀ (M : Nat) (P : List (Nat × Nat)), P.length = n →
    pkraft M P = 2 ^ M → (∀ e ∈ P, e.2 ≤ M) → hcost (P.map Prod.fst) ≤ pcost P := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M P hn hk hM
    by_cases h2 : 2 ≤ P.length
    · obtain ⟨D, R, hD1, hDM, hRle, hwR, hdR, hcostR⟩ := exchange M P hk hM h2
      have hlenR : R.length + 2 = n := by
        have := hwR.length_eq
        simp at this
        omega
      have hkR : pkraft M ((hm1 P, D) :: (hm2 P, D) :: R) = pkraft M P :=
        pkraft_perm M ((hm1 P, D) :: (hm2 P, D) :: R) P hdR
      have hkR2 : pkraft M ((hm1 P, D) :: (hm2 P, D) :: R) =
          2 ^ (M - D) + (2 ^ (M - D) + pkraft M R) := by
        simp [pkraft]
      obtain ⟨d, hd⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
      have hkR'' : pkraft M ((hm1 P + hm2 P, D - 1) :: R) = 2 ^ M := by
        have e1 : pkraft M ((hm1 P + hm2 P, D - 1) :: R) = 2 ^ (M - (D - 1)) + pkraft M R := by
          simp [pkraft]
        have e2 : M - (D - 1) = (M - D) + 1 := by omega
        rw [e1, e2, Nat.pow_succ]
        omega
      have hR''M : ∀ e ∈ (hm1 P + hm2 P, D - 1) :: R, e.2 ≤ M := by
        intro e he
        rcases List.mem_cons.mp he with h | h
        · rw [h]
          simp only
          omega
        · have := hRle e h
          omega
      have hlen'' : (((hm1 P + hm2 P, D - 1) :: R)).length < n := by
        simp only [List.length_cons]
        omega
      have IH := ih _ hlen'' M _ rfl hkR'' hR''M
      have hcP : hcost (P.map Prod.fst) = hm1 P + hm2 P +
          hcost ((hm1 P + hm2 P) :: ((P.map Prod.fst).erase (hm1 P)).erase (hm2 P)) :=
        hcost_eq (P.map Prod.fst) (by simpa using h2)
      have hW : (((P.map Prod.fst).erase (hm1 P)).erase (hm2 P)).Perm (R.map Prod.fst) := by
        have h1 := (hwR.symm).erase (hm1 P)
        simp only [List.erase_cons_head] at h1
        have h2' := h1.erase (hm2 P)
        simpa using h2'
      have e1 : hcost ((hm1 P + hm2 P) :: ((P.map Prod.fst).erase (hm1 P)).erase (hm2 P)) =
          hcost (((hm1 P + hm2 P, D - 1) :: R).map Prod.fst) :=
        hcost_perm _ _ (List.Perm.cons _ hW)
      have hcR : pcost ((hm1 P + hm2 P, D - 1) :: R) + (hm1 P + hm2 P) =
          pcost ((hm1 P, D) :: (hm2 P, D) :: R) := by
        simp only [pcost, List.map_cons, List.sum_cons]
        rw [hd, Nat.add_sub_cancel]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
        omega
      have hfinal : hcost (P.map Prod.fst) ≤ pcost P := by
        rw [hcP, e1]
        omega
      exact hfinal
    · rw [hcost_small _ (by simp only [List.length_map]; omega)]
      exact Nat.zero_le _

/-- The Huffman cost of the weights of a code tree is at most its weighted path length. -/
theorem hcost_tree (S : HTree) : hcost (S.leaves.map Prod.snd) ≤ S.wpl := by
  have hk := pkraft_tree S (dbound S) 0 (by omega)
  have hb := prof_depth_le S 0
  have hlb := lb_profile (prof 0 S).length (dbound S) (prof 0 S) rfl (by
    rw [hk]
    simp) (fun e he => by have := hb e he; omega)
  rw [weights_prof S 0] at hlb
  have hd := depthSum_eq_pcost S 0
  unfold HTree.wpl
  rw [hd]
  exact hlb

/-- A forest is sorted when its trees have nondecreasing weights. -/
def sortedW (F : List HTree) : Prop := List.Pairwise (fun a b => a.weight ≤ b.weight) F

/-- Cost of a forest: the depth profile of all its trees, each rooted at depth zero. -/
def fcost (F : List HTree) : Nat := pcost (F.flatMap (prof 0))

theorem insertByWeight_perm (t : HTree) : ∀ (F : List HTree),
    (insertByWeight t F).Perm (t :: F)
  | [] => by simp [insertByWeight]
  | u :: us => by
    unfold insertByWeight
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons u (insertByWeight_perm t us)).trans (List.Perm.swap t u us)

theorem insertByWeight_sorted (t : HTree) : ∀ (F : List HTree), sortedW F →
    sortedW (insertByWeight t F)
  | [], _ => by simp [insertByWeight, sortedW]
  | u :: us, h => by
    have hu : ∀ v ∈ us, u.weight ≤ v.weight := (List.pairwise_cons.mp h).1
    have hus : sortedW us := (List.pairwise_cons.mp h).2
    unfold insertByWeight
    by_cases hle : t.weight ≤ u.weight
    · simp only [hle, ↓reduceIte, sortedW]
      apply List.Pairwise.cons
      · intro v hv
        rcases List.mem_cons.mp hv with h1 | h1
        · rw [h1]
          exact hle
        · exact Nat.le_trans hle (hu v h1)
      · exact h
    · simp only [hle, ↓reduceIte, sortedW]
      apply List.Pairwise.cons
      · intro v hv
        rcases List.mem_cons.mp ((insertByWeight_perm t us).mem_iff.mp hv) with h1 | h1
        · rw [h1]
          omega
        · exact hu v h1
      · exact insertByWeight_sorted t us hus

theorem fcost_insert (t : HTree) (F : List HTree) :
    fcost (insertByWeight t F) = fcost (t :: F) :=
  pcost_perm _ _ ((insertByWeight_perm t F).flatMap_right (prof 0))

theorem fcost_node (t1 t2 : HTree) (rest : List HTree) :
    fcost (HTree.node t1 t2 :: rest) = fcost (t1 :: t2 :: rest) + t1.weight + t2.weight := by
  unfold fcost
  have h1 : pcost (prof 1 t1) = pcost (prof 0 t1) + t1.weight := pcost_shift t1 0
  have h2 : pcost (prof 1 t2) = pcost (prof 0 t2) + t2.weight := pcost_shift t2 0
  simp only [List.flatMap_cons, prof, pcost_append, Nat.zero_add]
  omega

theorem fcost_leaf_cons (c : Char) (w : Nat) (F : List HTree) :
    fcost (HTree.leaf c w :: F) = fcost F := by
  unfold fcost
  simp [prof, pcost]

theorem hcost_sorted (w1 w2 : Nat) (rs : List Nat) (h1 : ∀ x ∈ w2 :: rs, w1 ≤ x)
    (h2 : ∀ x ∈ rs, w2 ≤ x) : hcost (w1 :: w2 :: rs) = w1 + w2 + hcost ((w1 + w2) :: rs) := by
  have e1 : hmin (w1 :: w2 :: rs) = w1 := hmin_eq _ _ (by simp) (fun x hx => by
    rcases List.mem_cons.mp hx with h | h
    · rw [h]
      exact Nat.le_refl _
    · exact h1 x h)
  have e2 : (w1 :: w2 :: rs).erase w1 = w2 :: rs := List.erase_cons_head _ _
  have e3 : hmin (w2 :: rs) = w2 := hmin_eq _ _ (by simp) (fun x hx => by
    rcases List.mem_cons.mp hx with h | h
    · rw [h]
      exact Nat.le_refl _
    · exact h2 x h)
  have e4 : (w2 :: rs).erase w2 = rs := List.erase_cons_head _ _
  rw [hcost_eq _ (by simp), e1, e2, e3, e4]

theorem buildHuffman_wpl (n : Nat) : ∀ (F : List HTree), F.length = n → sortedW F →
    (buildHuffman F).wpl = fcost F + hcost (F.map HTree.weight) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F hn hs
    match F, hn, hs with
    | [], _, _ =>
      simp [buildHuffman, HTree.wpl, HTree.depthSum, fcost, pcost, hcost_small]
    | [t], _, _ =>
      have hc : hcost [t.weight] = 0 := hcost_small _ (by simp)
      simp only [buildHuffman, fcost, List.flatMap_cons, List.flatMap_nil, List.map_cons,
        List.map_nil, List.append_nil, HTree.wpl]
      rw [hc, Nat.add_zero, depthSum_eq_pcost]
    | t1 :: t2 :: rest, hn, hs =>
      have hrest : sortedW rest := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2
      have hs' : sortedW (insertByWeight (HTree.node t1 t2) rest) :=
        insertByWeight_sorted _ _ hrest
      have hlen' : (insertByWeight (HTree.node t1 t2) rest).length < n := by
        rw [insertByWeight_length]
        simp at hn
        omega
      have IH := ih _ hlen' _ rfl hs'
      have hb : buildHuffman (t1 :: t2 :: rest) =
          buildHuffman (insertByWeight (HTree.node t1 t2) rest) := by
        rw [buildHuffman]
      have h12 : ∀ x ∈ t2 :: rest, t1.weight ≤ x.weight :=
        (List.pairwise_cons.mp hs).1
      have h2r : ∀ x ∈ rest, t2.weight ≤ x.weight :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
      rw [hb, IH, fcost_insert, fcost_node]
      have hperm_w : ((insertByWeight (HTree.node t1 t2) rest).map HTree.weight).Perm
          ((t1.weight + t2.weight) :: rest.map HTree.weight) := by
        have := (insertByWeight_perm (HTree.node t1 t2) rest).map HTree.weight
        simpa [HTree.weight] using this
      rw [hcost_perm _ _ hperm_w]
      have hc := hcost_sorted t1.weight t2.weight (rest.map HTree.weight)
        (by
          intro x hx
          rcases List.mem_cons.mp hx with h | h
          · rw [h]
            exact h12 t2 List.mem_cons_self
          · obtain ⟨v, hv, hvx⟩ := List.mem_map.mp h
            rw [← hvx]
            exact h12 v (List.mem_cons_of_mem _ hv))
        (by
          intro x hx
          obtain ⟨v, hv, hvx⟩ := List.mem_map.mp hx
          rw [← hvx]
          exact h2r v hv)
      simp only [List.map_cons]
      rw [hc]
      omega

theorem tbl_sorted : ∀ (freqs : List (Char × Nat)),
    sortedW (freqs.foldr (fun p acc => insertByWeight (HTree.leaf p.1 p.2) acc) [])
  | [] => by simp [sortedW]
  | p :: ps => by
    simp only [List.foldr_cons]
    exact insertByWeight_sorted _ _ (tbl_sorted ps)

theorem tbl_fcost : ∀ (freqs : List (Char × Nat)),
    fcost (freqs.foldr (fun p acc => insertByWeight (HTree.leaf p.1 p.2) acc) []) = 0
  | [] => by simp [fcost, pcost]
  | p :: ps => by
    simp only [List.foldr_cons]
    rw [fcost_insert, fcost_leaf_cons]
    exact tbl_fcost ps

theorem tbl_perm : ∀ (freqs : List (Char × Nat)),
    ((freqs.foldr (fun p acc => insertByWeight (HTree.leaf p.1 p.2) acc) []).map
      HTree.weight).Perm (freqs.map Prod.snd)
  | [] => by simp
  | p :: ps => by
    simp only [List.foldr_cons, List.map_cons]
    have h1 := (insertByWeight_perm (HTree.leaf p.1 p.2) (ps.foldr
      (fun p acc => insertByWeight (HTree.leaf p.1 p.2) acc) [])).map HTree.weight
    simp only [List.map_cons, HTree.weight] at h1
    exact h1.trans (List.Perm.cons _ (tbl_perm ps))

/-- The Huffman construction on a table of frequencies: the weighted path length is the
Huffman cost of the frequencies. -/
theorem huffman_wpl (freqs : List (Char × Nat)) :
    (huffman freqs).wpl = hcost (freqs.map Prod.snd) := by
  unfold huffman
  rw [buildHuffman_wpl _ _ rfl (tbl_sorted freqs), tbl_fcost freqs, Nat.zero_add]
  exact hcost_perm _ _ (tbl_perm freqs)

/-- The tree built by Huffman's algorithm has minimal weighted path length: among all
trees whose leaves are the given table, it has the smallest weighted depth sum. -/
theorem huffman_wpl_minimal (freqs : List (Char × Nat))
    (S : HTree) (hS : S.leaves.Perm freqs) :
    (huffman freqs).wpl ≤ S.wpl := by
  rw [huffman_wpl]
  have hp : (S.leaves.map Prod.snd).Perm (freqs.map Prod.snd) := hS.map _
  rw [← hcost_perm _ _ hp]
  exact hcost_tree S
