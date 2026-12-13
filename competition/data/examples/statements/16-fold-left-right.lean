/-!
# Lists: fold left and fold right

Two ways of folding a list of natural numbers into a natural number:

- `myFoldl` combines the elements from the left, starting from `init`.
- `myFoldr` combines the elements from the right, starting from `init`.

Folding with cons needs a list as accumulator, so it uses a third fold,
`myFoldrList`, which is the right fold with a list accumulator.

The theorems at the end state that the two folds agree for an associative
operation with a neutral element (in particular for addition, which gives the
two ways of summing a list), and that folding with cons and the empty list
rebuilds the list. They are to be proved.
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
  sorry

/-- For an associative operation with neutral element `e`, the left and the right fold give the same result. -/
theorem myFoldl_eq_myFoldr (op : Nat → Nat → Nat) (e : Nat)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a)
    (hright : ∀ a, op a e = a)
    (xs : List Nat) :
    myFoldl op e xs = myFoldr op e xs := by
  sorry

/-- Summing a list from the left and summing it from the right give the same result. -/
theorem sumFoldl_eq_sumFoldr (xs : List Nat) :
    myFoldl (fun acc x => acc + x) 0 xs = myFoldr (fun x acc => x + acc) 0 xs := by
  sorry
