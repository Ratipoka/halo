/-!
# Lists: fold left and fold right (proofs)

Complete proofs that folding with cons rebuilds the list, that left and right
folds agree for an associative operation with a neutral element, and that
summing from the left and from the right give the same result. Same definitions
and statements as the exercise file, with every theorem fully proved.
-/

/-- Left fold: combines the elements of a list from left to right, starting from the value `init`. -/
def myFoldl (f : Nat → Nat → Nat) (init : Nat) : List Nat → Nat
  | [] => init
  | x :: xs => myFoldl f (f init x) xs

/-- Right fold: combines the elements of a list from right to left, starting from the value `init` at the end of the list. -/
def myFoldr (f : Nat → Nat → Nat) (init : Nat) : List Nat → Nat
  | [] => init
  | x :: xs => f x (myFoldr f init xs)

/-- Right fold whose accumulator is a list, used to rebuild lists with cons. -/
def myFoldrList (f : Nat → List Nat → List Nat) (init : List Nat) : List Nat → List Nat
  | [] => init
  | x :: xs => f x (myFoldrList f init xs)

/-- Folding a list with cons and the empty list as initial value gives back the same list. -/
theorem myFoldrList_cons (xs : List Nat) :
    myFoldrList (fun x acc => x :: acc) [] xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [myFoldrList, ih]

/-- Helper: for an associative operation with right neutral element `e`, a left fold started from any value `a` is the operation applied to `a` and the right fold. -/
theorem myFoldl_eq_op (op : Nat → Nat → Nat) (e : Nat)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hright : ∀ a, op a e = a)
    (xs : List Nat) :
    ∀ a, myFoldl op a xs = op a (myFoldr op e xs) := by
  induction xs with
  | nil =>
    intro a
    simp [myFoldl, myFoldr, hright]
  | cons x xs ih =>
    intro a
    simp only [myFoldl, myFoldr]
    rw [ih, hassoc]

/-- For an associative operation with neutral element `e`, the left and the right fold give the same result. -/
theorem myFoldl_eq_myFoldr (op : Nat → Nat → Nat) (e : Nat)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a)
    (hright : ∀ a, op a e = a)
    (xs : List Nat) :
    myFoldl op e xs = myFoldr op e xs := by
  rw [myFoldl_eq_op op e hassoc hright xs e, hleft]

/-- Summing a list from the left and summing it from the right give the same result. -/
theorem sumFoldl_eq_sumFoldr (xs : List Nat) :
    myFoldl (fun acc x => acc + x) 0 xs = myFoldr (fun x acc => x + acc) 0 xs := by
  exact myFoldl_eq_myFoldr (fun a b => a + b) 0
    (by intro a b c; show a + b + c = a + (b + c); omega)
    (by intro a; show 0 + a = a; omega)
    (by intro a; show a + 0 = a; omega)
    xs
