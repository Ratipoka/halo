/-!
# Sorted permutations are unique

Two lists of natural numbers that are both sorted in non-decreasing order, and that
contain the same elements with the same multiplicities (they are permutations of
each other), must be equal. This is not an algorithm but a key fact behind
sorting: the sorted rearrangement of a list is unique, so the output of a correct
sorting function is completely determined by its input.

As a corollary, any two functions that are correct sorting functions, meaning that
they always return a sorted permutation of their input, return the same list on
every input.

The theorems at the end are to be proven.
-/

/-- Two sorted lists of natural numbers that are permutations of each other are
equal. -/
theorem sorted_perm_eq (xs ys : List Nat)
    (hxs : List.Pairwise (· ≤ ·) xs) (hys : List.Pairwise (· ≤ ·) ys)
    (hp : List.Perm xs ys) : xs = ys := by
  sorry

/-- Any two correct sorting functions on lists of natural numbers agree on every
input. A function is correct when it always returns a sorted permutation of its
input. -/
theorem sorting_functions_agree (f g : List Nat → List Nat)
    (hf : ∀ (xs : List Nat), List.Pairwise (· ≤ ·) (f xs) ∧ List.Perm (f xs) xs)
    (hg : ∀ (xs : List Nat), List.Pairwise (· ≤ ·) (g xs) ∧ List.Perm (g xs) xs)
    (xs : List Nat) : f xs = g xs := by
  sorry
