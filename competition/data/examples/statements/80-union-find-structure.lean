/-
  Example 80: Union-Find Structure

  Disjoint sets over the vertices 0, ..., n-1, stored as an array of parent
  pointers. Initially every element is its own parent. `ufFind` follows parent
  pointers up to a root. `ufUnion a b` merges the sets of a and b by making the
  larger of the two roots a child of the smaller one, so that each parent index
  is at most the index of the element itself. Following parents therefore always
  decreases the index, which makes `ufFind` terminate without a fuel argument.

  A sequence of unions is applied to the initial array with `runUnions`.

  To be proven: every root is its own parent; after a union the two arguments
  are in the same set; a union merges exactly the two sets it is given and leaves
  all other pairs of elements separated; and "in the same set" after any sequence
  of unions is exactly the equivalence closure of the pairs that were unioned.
-/

/-- Follow parent pointers from x until reaching an element that is its own parent; the parent pointer always points to an index not larger than the element, so the recursion is on x. -/
def ufFind (p : Array Nat) (x : Nat) : Nat :=
  if p.getD x x < x then ufFind p (p.getD x x) else x
termination_by x
decreasing_by sorry

/-- Merge the sets of a and b: the root with the larger index is attached below the root with the smaller index. -/
def ufUnion (p : Array Nat) (a b : Nat) : Array Nat :=
  let ra := ufFind p a
  let rb := ufFind p b
  if ra < rb then p.setIfInBounds rb ra
  else if rb < ra then p.setIfInBounds ra rb
  else p

/-- Perform a sequence of unions, given as pairs (a, b), in order. -/
def runUnions : List (Nat × Nat) → Array Nat → Array Nat
  | [], p => p
  | (a, b) :: rest, p => runUnions rest (ufUnion p a b)

/-- The parent array after the given unions, starting from the singleton partition of 0, ..., n-1. -/
def ufState (pairs : List (Nat × Nat)) (n : Nat) : Array Nat :=
  runUnions pairs (Array.range n)

/-- Equivalence closure of a list of pairs: x and y are joined if they are equal, or linked by a chain of pairs read in either direction. -/
inductive Joined : List (Nat × Nat) → Nat → Nat → Prop
  | refl (ps : List (Nat × Nat)) (x : Nat) : Joined ps x x
  | base (ps : List (Nat × Nat)) (a b : Nat) : (a, b) ∈ ps → Joined ps a b
  | symm (ps : List (Nat × Nat)) (a b : Nat) : Joined ps a b → Joined ps b a
  | trans (ps : List (Nat × Nat)) (a b c : Nat) : Joined ps a b → Joined ps b c → Joined ps a c

/-- The root of any element is its own parent in the structure produced by any sequence of unions. -/
theorem ufFind_root_parent (pairs : List (Nat × Nat)) (n x : Nat) :
    (ufState pairs n).getD (ufFind (ufState pairs n) x) (ufFind (ufState pairs n) x) =
      ufFind (ufState pairs n) x := by
  sorry

/-- After a union of a and b, the elements a and b belong to the same set. -/
theorem ufUnion_same_set (pairs : List (Nat × Nat)) (n a b : Nat)
    (ha : a < n) (hb : b < n) :
    ufFind (ufUnion (ufState pairs n) a b) a =
      ufFind (ufUnion (ufState pairs n) a b) b := by
  sorry

/-- A union merges exactly the two sets it is given: after the union, x and y are in the same set if and only if they were already, or both lie in the sets of a and b. -/
theorem ufUnion_same_set_iff (pairs : List (Nat × Nat)) (n a b x y : Nat)
    (ha : a < n) (hb : b < n) :
    ufFind (ufUnion (ufState pairs n) a b) x = ufFind (ufUnion (ufState pairs n) a b) y ↔
      (ufFind (ufState pairs n) x = ufFind (ufState pairs n) y ∨
        ((ufFind (ufState pairs n) x = ufFind (ufState pairs n) a ∨
            ufFind (ufState pairs n) x = ufFind (ufState pairs n) b) ∧
          (ufFind (ufState pairs n) y = ufFind (ufState pairs n) a ∨
            ufFind (ufState pairs n) y = ufFind (ufState pairs n) b))) := by
  sorry

/-- After any sequence of unions, two elements are in the same set exactly when they are joined by the equivalence closure of the unioned pairs. -/
theorem ufFind_eq_iff_joined (pairs : List (Nat × Nat)) (n x y : Nat)
    (hp : ∀ e ∈ pairs, e.1 < n ∧ e.2 < n) :
    ufFind (ufState pairs n) x = ufFind (ufState pairs n) y ↔ Joined pairs x y := by
  sorry
