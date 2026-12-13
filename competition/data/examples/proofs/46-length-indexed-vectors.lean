/-
Length-indexed vectors of natural numbers: complete proofs.

This file contains the same definitions and theorem statements as the statements
file, now fully proved. The `append` operation needs two casts, because the length
index `0 + m` and `(n + 1) + m` are not definitionally equal to `m` and
`(n + m) + 1`; the helper lemma `toList_cast` shows that such a cast does not
change the list view. The list-view theorems are then proved by induction on the
vectors, while the typing guarantees (head only on non-empty vectors, append
adding lengths, zip requiring equal lengths) are enforced by the types themselves.
-/

/-- Vectors of natural numbers indexed by their length: `Vec n` contains exactly
`n` elements. -/
inductive Vec : Nat → Type where
  /-- The empty vector, of length zero. -/
  | nil : Vec 0
  /-- A vector obtained by placing a natural number in front of a vector of
  length `n`. -/
  | cons {n : Nat} : Nat → Vec n → Vec (n + 1)

/-- The first element of a vector that is known to be non-empty. -/
def Vec.head {n : Nat} : Vec (n + 1) → Nat
  | .cons x _ => x

/-- The vector obtained by removing the first element of a non-empty vector. -/
def Vec.tail {n : Nat} : Vec (n + 1) → Vec n
  | .cons _ v => v

/-- The concatenation of two vectors; its length is the sum of the lengths. -/
def Vec.append {n m : Nat} : Vec n → Vec m → Vec (n + m)
  | .nil, w => cast (congrArg Vec (Nat.zero_add m).symm) w
  | .cons x v, w => cast (congrArg Vec (Nat.add_right_comm _ 1 m).symm) (.cons x (Vec.append v w))

/-- Applies a function to every element, keeping the length. -/
def Vec.map (f : Nat → Nat) {n : Nat} : Vec n → Vec n
  | .nil => .nil
  | .cons x v => .cons (f x) (Vec.map f v)

/-- Combines two vectors of the same length position by position with a
binary function on natural numbers. -/
def Vec.zipWith (f : Nat → Nat → Nat) {n : Nat} : Vec n → Vec n → Vec n
  | .nil, .nil => .nil
  | .cons x v, .cons y w => .cons (f x y) (Vec.zipWith f v w)

/-- The list of the elements of a vector, forgetting the length index. -/
def Vec.toList {n : Nat} : Vec n → List Nat
  | .nil => []
  | .cons x v => x :: v.toList

/-- Transporting a vector along an equality of lengths keeps its list view. -/
theorem toList_cast (a b : Nat) (h : a = b) (w : Vec a) :
    (cast (congrArg Vec h) w).toList = w.toList := by
  subst h
  rfl

/-- The head of a vector of length `n + 1` is the first element of its list
view. -/
theorem head_eq (v : Vec (n + 1)) : v.head = v.toList.headD 0 := by
  cases v with
  | cons x w => rfl

/-- Taking the head of a vector built with `cons` returns the element put in front. -/
theorem head_cons (x : Nat) (v : Vec n) : (Vec.cons x v).head = x := rfl

/-- Taking the tail of a vector built with `cons` returns the rest of it. -/
theorem tail_cons (x : Nat) (v : Vec n) : (Vec.cons x v).tail = v := rfl

/-- The list view of a vector of length `n` has length `n`. -/
theorem toList_length (v : Vec n) : v.toList.length = n := by
  induction v with
  | nil => rfl
  | cons x w ih => simp [Vec.toList, ih]

/-- The list view of an append is the append of the list views. -/
theorem toList_append (v : Vec n) (w : Vec m) :
    (v.append w).toList = v.toList ++ w.toList := by
  induction v with
  | nil =>
    rw [Vec.append, toList_cast _ _ (Nat.zero_add m).symm, Vec.toList, List.nil_append]
  | cons x u ih =>
    rw [Vec.append, toList_cast _ _ (Nat.add_right_comm _ 1 m).symm, Vec.toList, Vec.toList, ih,
      List.cons_append]

/-- The list view of a mapped vector is the map of the list view. -/
theorem toList_map (f : Nat → Nat) (v : Vec n) : (v.map f).toList = v.toList.map f := by
  induction v with
  | nil => rfl
  | cons x u ih => simp [Vec.map, Vec.toList, ih]

/-- The list view of a zipped vector is the list zip of the list views. -/
theorem toList_zipWith (f : Nat → Nat → Nat) (v w : Vec n) :
    (Vec.zipWith f v w).toList = List.zipWith f v.toList w.toList := by
  induction v with
  | nil =>
    cases w
    rfl
  | cons x u ih =>
    cases w with
    | cons y z =>
      simp [Vec.zipWith, Vec.toList, ih z]
