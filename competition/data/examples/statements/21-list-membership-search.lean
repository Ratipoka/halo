/-
  Example 21: List Membership Search

  This file defines `indexOf`, a search over a list of natural numbers that
  returns the position of the first occurrence of a value, or `none` when the
  value does not appear.

  To be proven: whenever a position is returned, the list holds the searched
  value there and at no earlier position; and `none` is returned exactly when
  the value does not occur in the list.
-/

/-- Return the position of the first occurrence of `x` in the list, or `none` if `x` does not occur. -/
def indexOf (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if y = x then some 0 else (indexOf x ys).map (· + 1)

/-- A returned position holds the searched value, and no earlier position holds it. -/
theorem indexOf_some (x : Nat) (xs : List Nat) (i : Nat) (h : indexOf x xs = some i) :
    xs[i]? = some x ∧ ∀ j, j < i → xs[j]? ≠ some x := by
  sorry

/-- `indexOf` finds nothing exactly when the value does not occur in the list. -/
theorem indexOf_eq_none_iff (x : Nat) (xs : List Nat) : indexOf x xs = none ↔ x ∉ xs := by
  sorry
