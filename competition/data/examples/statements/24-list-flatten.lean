/-
  Example 24: List Flatten

  This file defines `flatten`, which concatenates a list of lists of natural
  numbers into one list, keeping the order of the inner lists and of their
  elements.

  To be proven: the length of the flattened list is the sum of the inner
  lengths; flattening distributes over appending two lists of lists; and an
  element belongs to the flattened list exactly when it belongs to one of the
  inner lists.
-/

/-- Concatenate a list of lists of natural numbers into a single list, preserving order. -/
def flatten : List (List Nat) → List Nat
  | [] => []
  | xs :: xss => xs ++ flatten xss

/-- The flattened list is as long as the sum of the lengths of the inner lists. -/
theorem length_flatten (xss : List (List Nat)) :
    (flatten xss).length = (xss.map List.length).sum := by
  sorry

/-- Flattening a concatenation of two lists of lists equals the concatenation of their flattenings. -/
theorem flatten_append (xss yss : List (List Nat)) :
    flatten (xss ++ yss) = flatten xss ++ flatten yss := by
  sorry

/-- An element occurs in the flattened list exactly when it occurs in one of the inner lists. -/
theorem mem_flatten (x : Nat) (xss : List (List Nat)) :
    x ∈ flatten xss ↔ ∃ ys, ys ∈ xss ∧ x ∈ ys := by
  sorry
