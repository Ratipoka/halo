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
are obtained by applying updates.

This file contains the same definitions and theorem statements as the statements
file, now fully proved. The proofs use a well-formedness predicate `WF` (every
tree has the shape of a perfect tree of its depth), which is preserved by writes,
and the fact that a write only affects the subtree that contains the position.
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

/-- A tree has the shape of a perfect tree of depth `d`. -/
def WF : Nat → PTree → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node l r => WF d l ∧ WF d r

/-- Splitting a power of two in halves. -/
theorem pow_split (d : Nat) : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
  rw [Nat.pow_succ]
  omega

/-- Filled trees have the right shape. -/
theorem fill_wf (d v : Nat) : WF d (fill d v) := by
  induction d with
  | zero => simp [fill, WF]
  | succ k ih => simp [fill, WF, ih]

/-- Every position of a filled tree holds the fill value. -/
theorem get_fill (d v x : Nat) (hx : x < 2 ^ d) : readAt d (fill d v) x = v := by
  induction d generalizing x with
  | zero =>
    simp at hx
    subst hx
    simp [fill, readAt]
  | succ k ih =>
    rw [pow_split] at hx
    simp only [fill, readAt]
    by_cases h : x < 2 ^ k
    · simp only [h, ↓reduceIte]
      exact ih x h
    · simp only [h, ↓reduceIte]
      exact ih (x - 2 ^ k) (by omega)

/-- Writing a position of a tree keeps its shape. -/
theorem set_wf (d : Nat) : ∀ (t : PTree) (i v : Nat), WF d t → WF d (writeAt d t i v) := by
  induction d with
  | zero =>
    intro t i v hw
    cases t with
    | leaf w => simp [writeAt, WF]
    | node l r => simp [WF] at hw
  | succ k ih =>
    intro t i v hw
    cases t with
    | leaf w => simp [WF] at hw
    | node l r =>
      simp only [WF] at hw
      by_cases h : i < 2 ^ k
      · simp [writeAt, WF, h, ih l i v hw.1, hw.2]
      · simp [writeAt, WF, h, ih r (i - 2 ^ k) v hw.2, hw.1]

/-- Reading the position that was just written gives the written value. -/
theorem get_set_eq (d : Nat) : ∀ (t : PTree) (i v : Nat), WF d t → i < 2 ^ d →
    readAt d (writeAt d t i v) i = v := by
  induction d with
  | zero =>
    intro t i v hw _
    cases t with
    | leaf w => simp [writeAt, readAt]
    | node l r => simp [WF] at hw
  | succ k ih =>
    intro t i v hw hi
    cases t with
    | leaf w => simp [WF] at hw
    | node l r =>
      simp only [WF] at hw
      rw [pow_split] at hi
      by_cases h : i < 2 ^ k
      · simp [writeAt, readAt, h]
        exact ih l i v hw.1 h
      · simp [writeAt, readAt, h]
        exact ih r (i - 2 ^ k) v hw.2 (by omega)

/-- Writing one position does not change the value at another position. -/
theorem get_set_ne (d : Nat) : ∀ (t : PTree) (i v j : Nat), WF d t → i < 2 ^ d →
    j < 2 ^ d → j ≠ i → readAt d (writeAt d t i v) j = readAt d t j := by
  induction d with
  | zero =>
    intro t i v j _ hi hj hne
    simp at hi hj
    omega
  | succ k ih =>
    intro t i v j hw hi hj hne
    cases t with
    | leaf w => simp [WF] at hw
    | node l r =>
      simp only [WF] at hw
      rw [pow_split] at hi hj
      by_cases h : i < 2 ^ k
      · by_cases hjk : j < 2 ^ k
        · simp [writeAt, readAt, h, hjk]
          exact ih l i v j hw.1 h hjk hne
        · simp [writeAt, readAt, h, hjk]
      · by_cases hjk : j < 2 ^ k
        · simp [writeAt, readAt, h, hjk]
        · simp [writeAt, readAt, h, hjk]
          exact ih r (i - 2 ^ k) v (j - 2 ^ k) hw.2 (by omega) (by omega) (by omega)

/-- Updating an array keeps its shape. -/
theorem update_wf (d : Nat) (t : PTree) (i v : Nat) (hw : WF d t) :
    WF d (update d t i v) := by
  unfold update
  split
  · exact set_wf d t i v hw
  · exact hw

/-- Reading after an update: the updated position takes the new value, the others
keep their old value. -/
theorem get_update (d : Nat) (t : PTree) (i v x : Nat) (hw : WF d t) (hx : x < 2 ^ d) :
    readAt d (update d t i v) x = if x = i then v else readAt d t x := by
  unfold update
  by_cases hi : i < 2 ^ d
  · simp only [hi, ↓reduceIte]
    by_cases hxi : x = i
    · simp only [hxi, ↓reduceIte]
      exact get_set_eq d t i v hw hi
    · simp only [hxi, ↓reduceIte]
      exact get_set_ne d t i v x hw hi hx hxi
  · have hxi : ¬ x = i := by omega
    simp only [hi, hxi, ↓reduceIte]

/-- Applying a list of updates keeps the shape of the tree. -/
theorem applyUpdates_wf (d : Nat) (ops : List (Nat × Nat)) : ∀ t : PTree,
    WF d t → WF d (applyUpdates d t ops) := by
  induction ops with
  | nil =>
    intro t hw
    simpa [applyUpdates] using hw
  | cons p ps ih =>
    intro t hw
    exact ih (update d t p.1 p.2) (update_wf d t p.1 p.2 hw)

/-- The versions of a list of updates, read at position `k`, reflect the first
`k` updates applied to a function `f` that describes the starting contents. -/
theorem versions_content (d : Nat) (ops : List (Nat × Nat)) : ∀ (dflt t : PTree) (f : Nat → Nat) (k : Nat),
    WF d t → (∀ x, x < 2 ^ d → readAt d t x = f x) → k ≤ ops.length → ∀ j, j < 2 ^ d →
    readAt d ((versions d t ops).getD k dflt) j =
      (ops.take k).foldl (fun g p => fun x => if x = p.1 then p.2 else g x) f j := by
  induction ops with
  | nil =>
    intro dflt t f k hw hf hk j hj
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp [versions, hf j hj]
  | cons p ps ih =>
    intro dflt t f k hw hf hk j hj
    cases k with
    | zero => simp [versions, hf j hj]
    | succ k' =>
      simp only [versions, List.getD_cons_succ, List.take_succ_cons, List.foldl_cons]
      apply ih dflt (update d t p.1 p.2) (fun x => if x = p.1 then p.2 else f x) k'
        (update_wf d t p.1 p.2 hw) _ (by simp at hk; omega) j hj
      intro x hx
      rw [get_update d t p.1 p.2 x hw hx, hf x hx]

/-- Reading a position right after writing it returns the value written. -/
theorem get_set_same (d : Nat) (ops : List (Nat × Nat)) (i v : Nat) (hi : i < 2 ^ d) :
    readAt d (writeAt d (applyUpdates d (fill d 0) ops) i v) i = v :=
  get_set_eq d _ i v (applyUpdates_wf d ops _ (fill_wf d 0)) hi

/-- Writing position `i` does not change the value at any other position `j`. -/
theorem get_set_other (d : Nat) (ops : List (Nat × Nat)) (i v j : Nat)
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) (hne : j ≠ i) :
    readAt d (writeAt d (applyUpdates d (fill d 0) ops) i v) j =
      readAt d (applyUpdates d (fill d 0) ops) j :=
  get_set_ne d _ i v j (applyUpdates_wf d ops _ (fill_wf d 0)) hi hj hne

/-- Every old version keeps the contents it had, whatever updates are applied
after it: version `k` reads as the zero array after the first `k` updates. -/
theorem old_versions_keep_content (d : Nat) (ops : List (Nat × Nat)) (k j : Nat)
    (hk : k ≤ ops.length) (hj : j < 2 ^ d) :
    readAt d ((versions d (fill d 0) ops).getD k (fill d 0)) j =
      ((ops.take k).foldl (fun f p => fun x => if x = p.1 then p.2 else f x)
        (fun _ => 0)) j :=
  versions_content d ops (fill d 0) (fill d 0) (fun _ => 0) k (fill_wf d 0)
    (fun x hx => get_fill d 0 x hx) hk j hj
