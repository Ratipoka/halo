/-
  Example 24: List Flatten (proofs)

  Same definition and statements as the statements file, with complete proofs.
-/

/-- Concatenate a list of lists of natural numbers into a single list, preserving order. -/
def flatten : List (List Nat) → List Nat
  | [] => []
  | xs :: xss => xs ++ flatten xss

/-- The flattened list is as long as the sum of the lengths of the inner lists. -/
theorem length_flatten (xss : List (List Nat)) :
    (flatten xss).length = (xss.map List.length).sum := by
  induction xss with
  | nil => simp [flatten]
  | cons xs xss ih =>
    simp [flatten, ih]

/-- Flattening a concatenation of two lists of lists equals the concatenation of their flattenings. -/
theorem flatten_append (xss yss : List (List Nat)) :
    flatten (xss ++ yss) = flatten xss ++ flatten yss := by
  induction xss with
  | nil => simp [flatten]
  | cons xs xss ih =>
    simp [flatten, ih, List.append_assoc]

/-- An element occurs in the flattened list exactly when it occurs in one of the inner lists. -/
theorem mem_flatten (x : Nat) (xss : List (List Nat)) :
    x ∈ flatten xss ↔ ∃ ys, ys ∈ xss ∧ x ∈ ys := by
  induction xss with
  | nil => simp [flatten]
  | cons xs xss ih =>
    simp [flatten, ih]
