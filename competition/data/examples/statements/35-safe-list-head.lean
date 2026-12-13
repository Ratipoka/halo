/-!
Safe head of a list.

`safeHead xs` returns the first element of a list of naturals, wrapped in an
`Option`, so that the empty list is handled without an error or a default value.

The theorems say that the result is `none` exactly for the empty list, that the
head of a nonempty list is the first element, and that the returned element
really belongs to the list.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- First element of a list of naturals, or `none` for the empty list. -/
def safeHead : List Nat → Option Nat
  | [] => none
  | x :: _ => some x

/-- The safe head is missing exactly when the list is empty. -/
theorem safeHead_eq_none_iff (xs : List Nat) : safeHead xs = none ↔ xs = [] := sorry

/-- The safe head of a list that starts with `x` is `x`. -/
theorem safeHead_cons (x : Nat) (xs : List Nat) : safeHead (x :: xs) = some x := sorry

/-- Whatever element the safe head returns is an element of the list. -/
theorem safeHead_mem (xs : List Nat) (x : Nat) (h : safeHead xs = some x) : x ∈ xs := sorry
