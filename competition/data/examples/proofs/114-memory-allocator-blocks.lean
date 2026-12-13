/-
  Example 114: Memory Allocator Blocks (proofs)

  Same definitions and theorem statements as the statements file, now with
  complete proofs. The heap is a list of blocks laid out one after another from
  address 0. The predicate `Laid` says that the blocks are contiguous, have
  positive sizes, and end exactly at `heapSize`; `NoAdjFree` says that no two
  neighbouring blocks are both free. Both are preserved by every operation, and
  `coalesce` merges neighbouring free blocks after each operation.
-/

/-- The size of the heap, in address units. -/
def heapSize : Nat := 16

/-- A block of the heap: the address where it starts, its size, and whether it is allocated. -/
structure Block where
  start : Nat
  size : Nat
  used : Bool

/-- The heap: its blocks in address order. -/
structure Heap where
  blocks : List Block

/-- Operations: allocate `n` units with the first-fit strategy, or free the block that
starts at address `addr`. -/
inductive Op where
  | malloc (n : Nat)
  | free (addr : Nat)

/-- The heap at the start: one free block covering everything. -/
def initHeap : Heap :=
  { blocks := [{ start := 0, size := heapSize, used := false }] }

/-- First fit: allocate `n` units from the first free block that is large enough. A block
larger than the request is split, the remainder staying free. -/
def mallocAux : List Block → Nat → Option (List Block)
  | [], _ => none
  | b :: bs, n =>
    if b.used = false ∧ n ≤ b.size then
      some (if b.size = n then { b with used := true } :: bs
            else { start := b.start, size := n, used := true } ::
                 { start := b.start + n, size := b.size - n, used := false } :: bs)
    else (mallocAux bs n).map (fun l => b :: l)

/-- Free the allocated block that starts at address `a`. Fails if no allocated block
starts there, so a free block cannot be freed twice. -/
def freeAux : List Block → Nat → Option (List Block)
  | [], _ => none
  | b :: bs, a =>
    if b.start = a ∧ b.used = true then some ({ b with used := false } :: bs)
    else (freeAux bs a).map (fun l => b :: l)

/-- Merge neighbouring free blocks, so that no two free blocks are next to each other. -/
def coalesce : List Block → List Block
  | [] => []
  | b :: rest =>
    match coalesce rest with
    | [] => [b]
    | c :: cs =>
      if b.used = false ∧ c.used = false then
        { start := b.start, size := b.size + c.size, used := false } :: cs
      else b :: c :: cs

/-- Apply one operation. Allocating zero units is rejected; a failed allocation or
free is rejected too. After each accepted operation, neighbouring free blocks are merged. -/
def step (h : Heap) : Op → Option Heap
  | .malloc n =>
    if 0 < n then (mallocAux h.blocks n).map (fun bs => { blocks := coalesce bs }) else none
  | .free a => (freeAux h.blocks a).map (fun bs => { blocks := coalesce bs })

/-- Apply one operation, leaving the heap unchanged when it is rejected. -/
def applyOp (h : Heap) (op : Op) : Heap :=
  (step h op).getD h

/-- The heap reached from the initial one by applying the operations in order. -/
def runOps (ops : List Op) : Heap :=
  ops.foldl applyOp initHeap

/-- The blocks, starting at address `s`, are contiguous, have positive sizes, and end
exactly at `heapSize`. -/
def Laid (s : Nat) : List Block → Prop
  | [] => s = heapSize
  | b :: bs => b.start = s ∧ 0 < b.size ∧ Laid (s + b.size) bs

/-- No two neighbouring blocks are both free. -/
def NoAdjFree : List Block → Prop
  | [] => True
  | [_] => True
  | b :: c :: rest => (b.used = true ∨ c.used = true) ∧ NoAdjFree (c :: rest)

/-- Invariant of reachable heaps: the blocks lay out the heap, and no two free blocks
are neighbours. -/
def HInv (h : Heap) : Prop :=
  Laid 0 h.blocks ∧ NoAdjFree h.blocks

/-- Unfolding the layout predicate on a block. -/
theorem laid_cons (s : Nat) (b : Block) (bs : List Block) :
    Laid s (b :: bs) ↔ (b.start = s ∧ 0 < b.size ∧ Laid (s + b.size) bs) :=
  Iff.rfl

/-- The layout predicate on an empty list says that the layout reaches the heap size. -/
theorem laid_nil (s : Nat) : Laid s [] ↔ s = heapSize :=
  Iff.rfl

/-- Unfolding the no-adjacent-free predicate on two leading blocks. -/
theorem noadj_cons2 (b c : Block) (rest : List Block) :
    NoAdjFree (b :: c :: rest) ↔ ((b.used = true ∨ c.used = true) ∧ NoAdjFree (c :: rest)) :=
  Iff.rfl

/-- The tail of a list without two neighbouring free blocks also has none. -/
theorem noadj_tail (x : Block) (t : List Block) (h : NoAdjFree (x :: t)) : NoAdjFree t := by
  cases t with
  | nil => exact trivial
  | cons y ys => exact ((noadj_cons2 x y ys).1 h).2

/-- The initial heap satisfies the invariant. -/
theorem hInv_init : HInv initHeap := by
  simp [HInv, Laid, NoAdjFree, initHeap, heapSize]

/-- Allocation keeps the layout. -/
theorem mallocAux_laid (n : Nat) (hn : 0 < n) :
    ∀ (L : List Block) (s : Nat) (L' : List Block),
      Laid s L → mallocAux L n = some L' → Laid s L' := by
  intro L
  induction L with
  | nil =>
    intro s L' _ h
    simp [mallocAux] at h
  | cons b bs ih =>
    intro s L' hL hm
    rw [laid_cons] at hL
    obtain ⟨hstart, hpos, hbs⟩ := hL
    simp only [mallocAux] at hm
    split at hm
    · rename_i hc
      obtain ⟨_, hle⟩ := hc
      cases hm
      split
      · rw [laid_cons]
        exact ⟨hstart, hpos, hbs⟩
      · rw [laid_cons, laid_cons]
        refine ⟨hstart, hn, ?_, ?_, ?_⟩
        · show b.start + n = s + n
          omega
        · show 0 < b.size - n
          omega
        · show Laid (s + n + (b.size - n)) bs
          have hrest : s + n + (b.size - n) = s + b.size := by omega
          rw [hrest]
          exact hbs
    · cases hmb : mallocAux bs n with
      | none => simp [hmb] at hm
      | some l =>
        simp only [hmb, Option.map_some, Option.some.injEq] at hm
        subst hm
        rw [laid_cons]
        exact ⟨hstart, hpos, ih (s + b.size) l hbs hmb⟩

/-- Freeing keeps the layout, since it only changes the allocation flag of one block. -/
theorem freeAux_laid (a : Nat) :
    ∀ (L : List Block) (s : Nat) (L' : List Block),
      Laid s L → freeAux L a = some L' → Laid s L' := by
  intro L
  induction L with
  | nil =>
    intro s L' _ h
    simp [freeAux] at h
  | cons b bs ih =>
    intro s L' hL hm
    rw [laid_cons] at hL
    obtain ⟨hstart, hpos, hbs⟩ := hL
    simp only [freeAux] at hm
    split at hm
    · cases hm
      rw [laid_cons]
      exact ⟨hstart, hpos, hbs⟩
    · cases hmb : freeAux bs a with
      | none => simp [hmb] at hm
      | some l =>
        simp only [hmb, Option.map_some, Option.some.injEq] at hm
        subst hm
        rw [laid_cons]
        exact ⟨hstart, hpos, ih (s + b.size) l hbs hmb⟩

/-- Coalescing a block followed by an empty coalesced rest leaves the block alone. -/
theorem coalesce_nil_eq (b : Block) (rest : List Block) (hr : coalesce rest = []) :
    coalesce (b :: rest) = [b] := by
  simp only [coalesce, hr]

/-- Coalescing a block followed by a non-empty coalesced rest merges the two blocks when both
are free. -/
theorem coalesce_cons_eq (b : Block) (rest : List Block) (c : Block) (cs : List Block)
    (hr : coalesce rest = c :: cs) :
    coalesce (b :: rest) =
      (if b.used = false ∧ c.used = false then
        { start := b.start, size := b.size + c.size, used := false } :: cs
      else b :: c :: cs) := by
  simp only [coalesce, hr]

/-- Merging neighbouring free blocks keeps the layout. -/
theorem coalesce_laid : ∀ (L : List Block) (s : Nat), Laid s L → Laid s (coalesce L) := by
  intro L
  induction L with
  | nil =>
    intro s h
    exact h
  | cons b rest ih =>
    intro s hL
    rw [laid_cons] at hL
    obtain ⟨hstart, hpos, hrest⟩ := hL
    have hc := ih (s + b.size) hrest
    cases hr : coalesce rest with
    | nil =>
      rw [hr, laid_nil] at hc
      rw [coalesce_nil_eq b rest hr, laid_cons]
      exact ⟨hstart, hpos, (laid_nil _).2 hc⟩
    | cons c cs =>
      rw [hr, laid_cons] at hc
      obtain ⟨hcs, hcpos, hcrest⟩ := hc
      rw [coalesce_cons_eq b rest c cs hr]
      split
      · rw [laid_cons]
        refine ⟨hstart, ?_, ?_⟩
        · show 0 < b.size + c.size
          omega
        · show Laid (s + (b.size + c.size)) cs
          have hr2 : s + (b.size + c.size) = s + b.size + c.size := by omega
          rw [hr2]
          exact hcrest
      · rw [laid_cons]
        exact ⟨hstart, hpos, (laid_cons _ _ _).2 ⟨hcs, hcpos, hcrest⟩⟩

/-- Merging neighbouring free blocks leaves no two free blocks side by side. -/
theorem coalesce_noadj : ∀ (L : List Block), NoAdjFree (coalesce L) := by
  intro L
  induction L with
  | nil => exact trivial
  | cons b rest ih =>
    cases hr : coalesce rest with
    | nil =>
      rw [coalesce_nil_eq b rest hr]
      exact trivial
    | cons c cs =>
      rw [hr] at ih
      rw [coalesce_cons_eq b rest c cs hr]
      split
      · rename_i hcond
        obtain ⟨_, hc⟩ := hcond
        cases cs with
        | nil => exact trivial
        | cons d ds =>
          rw [noadj_cons2] at ih ⊢
          refine ⟨Or.inr ?_, ih.2⟩
          rcases ih.1 with h | h
          · rw [hc] at h
            exact absurd h (by decide)
          · exact h
      · rename_i hcond
        rw [noadj_cons2]
        refine ⟨?_, ih⟩
        have key : ∀ u v : Bool, ¬(u = false ∧ v = false) → (u = true ∨ v = true) := by
          decide
        exact key _ _ hcond

/-- A decomposition of a list without two neighbouring free blocks has an allocated block
in every adjacent pair. -/
theorem noadj_split : ∀ (l1 : List Block) (b c : Block) (l2 : List Block),
    NoAdjFree (l1 ++ b :: c :: l2) → b.used = true ∨ c.used = true := by
  intro l1
  induction l1 with
  | nil =>
    intro b c l2 h
    rw [List.nil_append] at h
    exact ((noadj_cons2 b c l2).1 h).1
  | cons x l1' ih =>
    intro b c l2 h
    rw [List.cons_append] at h
    exact ih b c l2 (noadj_tail x _ h)

/-- A step that is accepted keeps the invariant. -/
theorem hInv_step (h h' : Heap) (op : Op) (hI : HInv h) (hs : step h op = some h') :
    HInv h' := by
  obtain ⟨hL, _⟩ := hI
  cases op with
  | malloc n =>
    simp only [step] at hs
    split at hs
    · rename_i hn
      cases hm : mallocAux h.blocks n with
      | none => simp [hm] at hs
      | some bs =>
        simp only [hm, Option.map_some, Option.some.injEq] at hs
        subst hs
        exact ⟨coalesce_laid _ _ (mallocAux_laid n hn h.blocks 0 bs hL hm), coalesce_noadj _⟩
    · cases hs
  | free a =>
    simp only [step] at hs
    cases hm : freeAux h.blocks a with
    | none => simp [hm] at hs
    | some bs =>
      simp only [hm, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact ⟨coalesce_laid _ _ (freeAux_laid a h.blocks 0 bs hL hm), coalesce_noadj _⟩

/-- Applying one operation preserves the invariant, whether or not it is accepted. -/
theorem hInv_applyOp (h : Heap) (op : Op) (hI : HInv h) : HInv (applyOp h op) := by
  unfold applyOp
  cases hs : step h op with
  | none => simpa using hI
  | some h' =>
    simp only [Option.getD_some]
    exact hInv_step h h' op hI hs

/-- Any sequence of operations ends in a heap satisfying the invariant. -/
theorem hInv_foldl (ops : List Op) (h : Heap) (hI : HInv h) :
    HInv (ops.foldl applyOp h) := by
  induction ops generalizing h with
  | nil => exact hI
  | cons op ops ih => exact ih _ (hInv_applyOp h op hI)

/-- If blocks lay out the heap from address `s`, the block `b` in the middle starts after
the sizes of the blocks before it. -/
theorem laid_start_formula : ∀ (l1 : List Block) (s : Nat) (b : Block) (l2 : List Block),
    Laid s (l1 ++ b :: l2) → b.start = s + (l1.map (fun x => x.size)).sum := by
  intro l1
  induction l1 with
  | nil =>
    intro s b l2 h
    rw [List.nil_append, laid_cons] at h
    rw [List.map_nil, List.sum_nil, Nat.add_zero]
    exact h.1
  | cons x l1' ih =>
    intro s b l2 h
    rw [List.cons_append, laid_cons] at h
    have := ih (s + x.size) b l2 h.2.2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A block lying before another one ends before it starts. -/
theorem laid_tail_ge : ∀ (bs : List Block) (s : Nat) (b : Block),
    Laid s (b :: bs) → ∀ c ∈ bs, b.start + b.size ≤ c.start := by
  intro bs
  induction bs with
  | nil => intro s b _ c hc; simp at hc
  | cons x xs ih =>
    intro s b h c hc
    rw [laid_cons] at h
    obtain ⟨hb, _, hx⟩ := h
    rw [laid_cons] at hx
    obtain ⟨hxs, hxpos, hxr⟩ := hx
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · have := ih (s + b.size) x ((laid_cons _ _ _).2 ⟨hxs, hxpos, hxr⟩) c hc
      omega

/-- A block in a later position of a laid-out list starts after the block before it. -/
theorem laid_after : ∀ (l1 : List Block) (s : Nat) (b : Block) (l2 : List Block),
    Laid s (l1 ++ b :: l2) → ∀ c ∈ l2, b.start + b.size ≤ c.start := by
  intro l1
  induction l1 with
  | nil =>
    intro s b l2 h c hc
    rw [List.nil_append] at h
    exact laid_tail_ge l2 s b h c hc
  | cons x l1' ih =>
    intro s b l2 h c hc
    rw [List.cons_append, laid_cons] at h
    exact ih (s + x.size) b l2 h.2.2 c hc

/-- The sizes of the blocks of a laid-out list, starting at `s`, add up to the heap size. -/
theorem laid_total : ∀ (L : List Block) (s : Nat), Laid s L →
    s + (L.map (fun x => x.size)).sum = heapSize := by
  intro L
  induction L with
  | nil =>
    intro s h
    rw [laid_nil] at h
    rw [List.map_nil, List.sum_nil, Nat.add_zero]
    exact h
  | cons b bs ih =>
    intro s h
    rw [laid_cons] at h
    have := ih (s + b.size) h.2.2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Two different allocated blocks of the heap never overlap: the first ends before the
second one starts. -/
theorem allocated_never_overlap (ops : List Op) :
    ∀ (l1 : List Block) (b : Block) (l2 : List Block) (c : Block) (l3 : List Block),
      (runOps ops).blocks = l1 ++ b :: (l2 ++ c :: l3) →
      b.used = true → c.used = true → b.start + b.size ≤ c.start := by
  intro l1 b l2 c l3 hdec _ _
  have hI : HInv (runOps ops) := hInv_foldl ops initHeap hInv_init
  have hL := hI.1
  rw [hdec] at hL
  exact laid_after l1 0 b (l2 ++ c :: l3) hL c (by simp)

/-- The blocks are laid out in order, each starting where the sizes of the blocks before it
end, so that together they cover the heap exactly. -/
theorem blocks_cover_heap (ops : List Op) :
    (∀ (l1 : List Block) (b : Block) (l2 : List Block),
      (runOps ops).blocks = l1 ++ b :: l2 → b.start = (l1.map (fun x => x.size)).sum) ∧
    ((runOps ops).blocks.map (fun x => x.size)).sum = heapSize := by
  have hI : HInv (runOps ops) := hInv_foldl ops initHeap hInv_init
  constructor
  · intro l1 b l2 hdec
    have hL := hI.1
    rw [hdec] at hL
    have := laid_start_formula l1 0 b l2 hL
    simpa using this
  · have := laid_total _ 0 hI.1
    simpa using this

/-- Two neighbouring blocks in any reachable heap are not both free. -/
theorem no_adjacent_free (ops : List Op) :
    ∀ (l1 : List Block) (b c : Block) (l2 : List Block),
      (runOps ops).blocks = l1 ++ b :: c :: l2 → b.used = true ∨ c.used = true := by
  intro l1 b c l2 hdec
  have hI : HInv (runOps ops) := hInv_foldl ops initHeap hInv_init
  have hN := hI.2
  rw [hdec] at hN
  exact noadj_split l1 b c l2 hN

/-- A free request for an address that starts no allocated block is rejected. -/
theorem free_unallocated_rejected (h : Heap) (a : Nat)
    (hn : ¬ ∃ b ∈ h.blocks, b.start = a ∧ b.used = true) :
    step h (.free a) = none := by
  have key : ∀ (L : List Block), (¬ ∃ b ∈ L, b.start = a ∧ b.used = true) →
      freeAux L a = none := by
    intro L
    induction L with
    | nil => intro _; simp [freeAux]
    | cons b bs ih =>
      intro hL
      simp only [freeAux]
      split
      · rename_i hc
        exact absurd ⟨b, List.mem_cons_self, hc⟩ hL
      · have : freeAux bs a = none := by
          apply ih
          intro ⟨c, hc, hcc⟩
          exact hL ⟨c, List.mem_cons_of_mem _ hc, hcc⟩
        simp [this]
  simp only [step]
  rw [key h.blocks hn]
  rfl
