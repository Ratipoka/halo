/-!
# Persistent array versions

A persistent array stores its contents in a balanced binary tree, so that an
update does not modify the array it is applied to: it returns a new version,
and the old version stays readable with its old contents. Sharing the untouched
subtrees between versions is what makes this cheap in a real implementation.

An array of length `2 ^ d` is a perfect binary tree of depth `d`. Its leaves
hold the values. Position `i` lives in the left subtree when `i < 2 ^ (d - 1)`,
and in the right subtree (at position `i - 2 ^ (d - 1)`) otherwise.

The code below defines the tree, the read and write operations, and the
versions obtained from a sequence of updates. The theorems state:

* reading a position right after writing it returns the written value,
* writing a position does not change any other position,
* every old version keeps its contents after any number of later updates.

The versions considered start from the array filled with zeros of depth `d`, and
are obtained by applying updates. Every theorem is left as `sorry`; the complete
development is in the matching proofs file.
-/

/-- A binary tree of natural numbers. A leaf holds one value; a node holds a left
and a right subtree. -/
inductive PTree where
  /-- A single stored value. -/
  | leaf (v : Nat)
  /-- A pair of subtrees: the left one holds the first half of the positions. -/
  | node (left right : PTree)

/-- The perfect tree of depth `d` in which every position holds `v`. -/
def fill : Nat → Nat → PTree
  | 0, v => .leaf v
  | d + 1, v => .node (fill d v) (fill d v)

/-- The value stored at position `i` of a tree of depth `d`. -/
def readAt : Nat → PTree → Nat → Nat
  | _, .leaf v, _ => v
  | 0, .node l _, i => readAt 0 l i
  | d + 1, .node l r, i => if i < 2 ^ d then readAt d l i else readAt d r (i - 2 ^ d)

/-- The tree of depth `d` obtained from `t` by setting position `i` to `v`.
The tree `t` itself is not modified. -/
def writeAt : Nat → PTree → Nat → Nat → PTree
  | 0, _, _, v => .leaf v
  | _ + 1, .leaf w, _, _ => .leaf w
  | d + 1, .node l r, i, v =>
    if i < 2 ^ d then .node (writeAt d l i v) r else .node l (writeAt d r (i - 2 ^ d) v)

/-- Update an array of depth `d`: set position `i` to `v`. Positions outside the
array (`i ≥ 2 ^ d`) leave the array unchanged. -/
def update (d : Nat) (t : PTree) (i v : Nat) : PTree :=
  if i < 2 ^ d then writeAt d t i v else t

/-- The version reached from `t` after applying the updates `(position, value)`
one after the other. -/
def applyUpdates (d : Nat) (t : PTree) (ops : List (Nat × Nat)) : PTree :=
  ops.foldl (fun s p => update d s p.1 p.2) t

/-- The list of all versions produced while applying the updates to `t`: the
initial version first, then the version after the first update, and so on. -/
def versions (d : Nat) (t : PTree) : List (Nat × Nat) → List PTree
  | [] => [t]
  | p :: ps => t :: versions d (update d t p.1 p.2) ps

/-- Reading a position right after writing it returns the value written. -/
theorem get_set_same (d : Nat) (ops : List (Nat × Nat)) (i v : Nat) (hi : i < 2 ^ d) :
    readAt d (writeAt d (applyUpdates d (fill d 0) ops) i v) i = v := by sorry

/-- Writing position `i` does not change the value at any other position `j`. -/
theorem get_set_other (d : Nat) (ops : List (Nat × Nat)) (i v j : Nat)
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) (hne : j ≠ i) :
    readAt d (writeAt d (applyUpdates d (fill d 0) ops) i v) j =
      readAt d (applyUpdates d (fill d 0) ops) j := by sorry

/-- Every old version keeps the contents it had, whatever updates are applied
after it: version `k` reads as the zero array after the first `k` updates. -/
theorem old_versions_keep_content (d : Nat) (ops : List (Nat × Nat)) (k j : Nat)
    (hk : k ≤ ops.length) (hj : j < 2 ^ d) :
    readAt d ((versions d (fill d 0) ops).getD k (fill d 0)) j =
      ((ops.take k).foldl (fun f p => fun x => if x = p.1 then p.2 else f x)
        (fun _ => 0)) j := by sorry
