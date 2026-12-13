/-!
# Example 114: Memory Allocator Blocks

A heap of fixed size (`heapSize` address units) managed as a list of blocks in
address order, each block having a start address, a size and an allocation
flag. `malloc n` allocates `n` units with the first-fit strategy: the first free
block large enough is used, and split if it is larger than the request. `free a`
releases the allocated block that starts at address `a`. After each accepted
operation, neighbouring free blocks are merged. A rejected operation returns
`none`, and `runOps` keeps the heap unchanged in that case.

To be proven: in every reachable heap, allocated blocks never overlap; the free
and allocated blocks together cover the whole heap exactly (each block starts
where the blocks before it end, and the sizes add up to the heap size); no two
neighbouring blocks are both free; and freeing an address that does not start an
allocated block is rejected (so a block cannot be freed twice).

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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

/-- Two different allocated blocks of the heap never overlap: the first ends before the
second one starts. -/
theorem allocated_never_overlap (ops : List Op) :
    ∀ (l1 : List Block) (b : Block) (l2 : List Block) (c : Block) (l3 : List Block),
      (runOps ops).blocks = l1 ++ b :: (l2 ++ c :: l3) →
      b.used = true → c.used = true → b.start + b.size ≤ c.start := by
  sorry

/-- The blocks are laid out in order, each starting where the sizes of the blocks before it
end, so that together they cover the heap exactly. -/
theorem blocks_cover_heap (ops : List Op) :
    (∀ (l1 : List Block) (b : Block) (l2 : List Block),
      (runOps ops).blocks = l1 ++ b :: l2 → b.start = (l1.map (fun x => x.size)).sum) ∧
    ((runOps ops).blocks.map (fun x => x.size)).sum = heapSize := by
  sorry

/-- Two neighbouring blocks in any reachable heap are not both free. -/
theorem no_adjacent_free (ops : List Op) :
    ∀ (l1 : List Block) (b c : Block) (l2 : List Block),
      (runOps ops).blocks = l1 ++ b :: c :: l2 → b.used = true ∨ c.used = true := by
  sorry

/-- A free request for an address that starts no allocated block is rejected. -/
theorem free_unallocated_rejected (h : Heap) (a : Nat)
    (hn : ¬ ∃ b ∈ h.blocks, b.start = a ∧ b.used = true) :
    step h (.free a) = none := by
  sorry
