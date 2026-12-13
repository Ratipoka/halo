/-!
# Sorted permutations are unique (complete proofs)

Same definitions and theorem statements as the statements file, now proved.

The main lemma is proved by induction on the first list. Let `x` be the head of
the first list and `y` the head of the second. Both lists are sorted, so `x` is at
most every element of the first list and `y` is at most every element of the
second. Being permutations of each other, the two lists contain the same elements,
so `y` belongs to the first list (giving `x ≤ y`) and `x` belongs to the second
(giving `y ≤ x`). Hence `x = y`, the tails are permutations of each other, and the
induction hypothesis applies to them.
-/

/-- Auxiliary form of the uniqueness lemma, with the second list universally
quantified so that induction on the first list applies. -/
theorem sorted_perm_eq_aux (xs : List Nat) :
    ∀ (ys : List Nat), List.Pairwise (· ≤ ·) xs → List.Pairwise (· ≤ ·) ys →
      List.Perm xs ys → xs = ys := by
  induction xs with
  | nil =>
    intro ys _ _ hp
    exact (List.perm_nil.1 hp.symm).symm
  | cons x xs ih =>
    intro ys hxs hys hp
    cases ys with
    | nil => exact absurd (List.perm_nil.1 hp) (by simp)
    | cons y ys =>
      have hxy : x = y := by
        have hy : y ∈ x :: xs := hp.mem_iff.2 (by simp)
        have hx : x ∈ y :: ys := hp.mem_iff.1 (by simp)
        have h1 : x ≤ y := by
          rcases List.mem_cons.1 hy with h | h
          · omega
          · exact List.rel_of_pairwise_cons hxs h
        have h2 : y ≤ x := by
          rcases List.mem_cons.1 hx with h | h
          · omega
          · exact List.rel_of_pairwise_cons hys h
        omega
      subst hxy
      have hp' : List.Perm xs ys := List.Perm.cons_inv hp
      have htail := ih ys (List.pairwise_cons.1 hxs).2 (List.pairwise_cons.1 hys).2 hp'
      rw [htail]

/-- Two sorted lists of natural numbers that are permutations of each other are
equal. -/
theorem sorted_perm_eq (xs ys : List Nat)
    (hxs : List.Pairwise (· ≤ ·) xs) (hys : List.Pairwise (· ≤ ·) ys)
    (hp : List.Perm xs ys) : xs = ys :=
  sorted_perm_eq_aux xs ys hxs hys hp

/-- Any two correct sorting functions on lists of natural numbers agree on every
input. A function is correct when it always returns a sorted permutation of its
input. -/
theorem sorting_functions_agree (f g : List Nat → List Nat)
    (hf : ∀ (xs : List Nat), List.Pairwise (· ≤ ·) (f xs) ∧ List.Perm (f xs) xs)
    (hg : ∀ (xs : List Nat), List.Pairwise (· ≤ ·) (g xs) ∧ List.Perm (g xs) xs)
    (xs : List Nat) : f xs = g xs :=
  sorted_perm_eq (f xs) (g xs) (hf xs).1 (hg xs).1 ((hf xs).2.trans (hg xs).2.symm)
