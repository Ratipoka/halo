/-
Length-indexed vectors of natural numbers.

`Vec n` is the type of vectors whose elements are natural numbers and whose length
is exactly `n`. The length is part of the type, so the operations can be typed to
respect it: `Vec.head` only accepts vectors of length `n + 1`, which means that
taking the head of an empty vector is rejected before the program runs, and
`Vec.append` produces a vector whose length is the sum of the lengths.

The operations are `head`, `tail`, `append`, `map`, and `zipWith`, together with
`toList`, which forgets the index. `zipWith` takes two vectors of the same length
`n` and returns a vector of length `n`; it plays the role of a zip that combines
the two elements of each position with a function. The theorems ask us to check
the computation rules of the operations, and that their list views behave as the
corresponding list operations and keep the expected lengths.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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

/-- The head of a vector of length `n + 1` is the first element of its list
view. -/
theorem head_eq (v : Vec (n + 1)) : v.head = v.toList.headD 0 := sorry

/-- Taking the head of a vector built with `cons` returns the element put in front. -/
theorem head_cons (x : Nat) (v : Vec n) : (Vec.cons x v).head = x := sorry

/-- Taking the tail of a vector built with `cons` returns the rest of it. -/
theorem tail_cons (x : Nat) (v : Vec n) : (Vec.cons x v).tail = v := sorry

/-- The list view of a vector of length `n` has length `n`. -/
theorem toList_length (v : Vec n) : v.toList.length = n := sorry

/-- The list view of an append is the append of the list views. -/
theorem toList_append (v : Vec n) (w : Vec m) :
    (v.append w).toList = v.toList ++ w.toList := sorry

/-- The list view of a mapped vector is the map of the list view. -/
theorem toList_map (f : Nat → Nat) (v : Vec n) : (v.map f).toList = v.toList.map f := sorry

/-- The list view of a zipped vector is the list zip of the list views. -/
theorem toList_zipWith (f : Nat → Nat → Nat) (v w : Vec n) :
    (Vec.zipWith f v w).toList = List.zipWith f v.toList w.toList := sorry
