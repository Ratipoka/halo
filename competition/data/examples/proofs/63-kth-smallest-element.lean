/-!
# k-th smallest element by quickselect (complete proofs)

Same definitions and theorem statements as the statements file, now proved.

The plan for `quickselect_eq_sorted`:

1. Insertion sort is correct: `isort xs` is sorted and is a permutation of `xs`.
2. Sorted permutations are equal (the uniqueness lemma of the sorting section),
   so `isort (p :: rest)` equals `isort (below p rest) ++ p :: isort (atLeast p rest)`:
   the smaller elements come first, then the pivot, then the rest, each part sorted.
3. By induction on the length of the list, the element found by quickselect is the
   element at the position `k` of that concatenation, in each of the three cases
   `k < |below|`, `k = |below|`, `k > |below|`.

`quickselect_count` follows from the first result: for a sorted list, at most `k`
elements are strictly smaller than the element at position `k`, and more than `k`
elements are at most it. Counts do not change under permutation.
-/

/-- Inserts `x` into a sorted list of natural numbers, just before the first element
that is at least `x`. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Insertion sort on lists of natural numbers. It is the reference for the sorted
order: its output is the sorted version of its input. -/
def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (isort xs)

/-- The elements of `rest` that are strictly smaller than the pivot `p`, in their
original order. -/
def below (p : Nat) (rest : List Nat) : List Nat :=
  rest.filter (fun x => decide (x < p))

/-- The elements of `rest` that are not smaller than the pivot `p`, in their original
order. -/
def atLeast (p : Nat) (rest : List Nat) : List Nat :=
  rest.filter (fun x => !decide (x < p))

/-- The list of smaller elements is strictly shorter than the list it is taken from,
once the pivot is put back in front. -/
theorem below_length_lt (p : Nat) (rest : List Nat) :
    (below p rest).length < (p :: rest).length :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The list of elements not smaller than the pivot is strictly shorter than the list
it is taken from, once the pivot is put back in front. -/
theorem atLeast_length_lt (p : Nat) (rest : List Nat) :
    (atLeast p rest).length < (p :: rest).length :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The smaller elements are no more numerous than the rest of the list. -/
theorem below_length_le (p : Nat) (rest : List Nat) :
    (below p rest).length ≤ rest.length :=
  List.length_filter_le _ _

/-- The elements not smaller than the pivot are no more numerous than the rest of the
list. -/
theorem atLeast_length_le (p : Nat) (rest : List Nat) :
    (atLeast p rest).length ≤ rest.length :=
  List.length_filter_le _ _

/-- Quickselect: returns the element at position `k` of the sorted version of `xs`,
counting from `0`. If the list is empty the result is `0`. The first element is the
pivot, and the search continues in the smaller elements, is answered by the pivot,
or continues in the elements not smaller than the pivot. -/
def quickselect (xs : List Nat) (k : Nat) : Nat :=
  match xs with
  | [] => 0
  | p :: rest =>
    if k < (below p rest).length then quickselect (below p rest) k
    else if k = (below p rest).length then p
    else quickselect (atLeast p rest) (k - (below p rest).length - 1)
termination_by xs.length
decreasing_by
  all_goals first
    | exact below_length_lt _ _
    | exact atLeast_length_lt _ _

/-- Inserting `x` into a sorted list gives a sorted list, which is a permutation of
`x` followed by the original list. -/
theorem insertSorted_sorted_perm (x : Nat) (S : List Nat) (hS : List.Pairwise (· ≤ ·) S) :
    List.Pairwise (· ≤ ·) (insertSorted x S) ∧ List.Perm (insertSorted x S) (x :: S) := by
  induction S with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hy : ∀ z ∈ ys, y ≤ z := (List.pairwise_cons.1 hS).1
    have hys : List.Pairwise (· ≤ ·) ys := (List.pairwise_cons.1 hS).2
    by_cases hxy : x ≤ y
    · simp only [insertSorted, hxy, ↓reduceIte]
      refine ⟨List.pairwise_cons.2 ⟨?_, hS⟩, List.Perm.refl _⟩
      intro z hz
      rcases List.mem_cons.1 hz with h | h
      · rw [h]
        exact hxy
      · exact Nat.le_trans hxy (hy z h)
    · simp only [insertSorted, hxy, ↓reduceIte]
      obtain ⟨ih1, ih2⟩ := ih hys
      refine ⟨List.pairwise_cons.2 ⟨?_, ih1⟩, ?_⟩
      · intro z hz
        rcases List.mem_cons.1 (ih2.mem_iff.1 hz) with h | h
        · rw [h]
          omega
        · exact hy z h
      · exact (List.Perm.cons y ih2).trans (List.Perm.swap x y ys)

/-- Insertion sort returns a sorted permutation of its input. -/
theorem isort_sorted_perm (xs : List Nat) :
    List.Pairwise (· ≤ ·) (isort xs) ∧ List.Perm (isort xs) xs := by
  induction xs with
  | nil => simp [isort]
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := insertSorted_sorted_perm x (isort xs) ih.1
    simp only [isort]
    exact ⟨h1, h2.trans (List.Perm.cons x ih.2)⟩

/-- Auxiliary form of the uniqueness of sorted permutations, with the second list
universally quantified so that induction on the first list applies. -/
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

/-- Sorted permutations are equal. -/
theorem sorted_perm_eq (xs ys : List Nat) (hxs : List.Pairwise (· ≤ ·) xs)
    (hys : List.Pairwise (· ≤ ·) ys) (hp : List.Perm xs ys) : xs = ys :=
  sorted_perm_eq_aux xs ys hxs hys hp

/-- Splitting a list at a pivot: the sorted version of the list is the sorted smaller
elements, then the pivot, then the sorted elements not smaller than the pivot. -/
theorem isort_cons (p : Nat) (rest : List Nat) :
    isort (p :: rest) = isort (below p rest) ++ p :: isort (atLeast p rest) := by
  have hsplit : List.Perm (below p rest ++ atLeast p rest) rest :=
    List.filter_append_perm _ rest
  have hL := isort_sorted_perm (below p rest)
  have hH := isort_sorted_perm (atLeast p rest)
  have hmemL : ∀ a ∈ below p rest, a < p := by
    intro a ha
    have h := (List.mem_filter.1 ha).2
    simpa using h
  have hmemH : ∀ a ∈ atLeast p rest, p ≤ a := by
    intro a ha
    have h := (List.mem_filter.1 ha).2
    simpa using h
  have hsorted : List.Pairwise (· ≤ ·)
      (isort (below p rest) ++ p :: isort (atLeast p rest)) := by
    rw [List.pairwise_append]
    refine ⟨hL.1, List.pairwise_cons.2 ⟨fun z hz => ?_, hH.1⟩, ?_⟩
    · exact hmemH z (hH.2.mem_iff.1 hz)
    · intro a ha b hb
      have ha' := hmemL a (hL.2.mem_iff.1 ha)
      rcases List.mem_cons.1 hb with h | h
      · rw [h]
        omega
      · have hb' := hmemH b (hH.2.mem_iff.1 h)
        omega
  have hperm : List.Perm (isort (below p rest) ++ p :: isort (atLeast p rest)) (p :: rest) := by
    refine ((List.Perm.append hL.2 (List.Perm.cons p hH.2)).trans List.perm_middle).trans ?_
    exact List.Perm.cons p hsplit
  exact sorted_perm_eq _ _ (isort_sorted_perm (p :: rest)).1 hsorted
    ((isort_sorted_perm (p :: rest)).2.trans hperm.symm)

/-- Bounded-length form of the main correctness statement, proved by induction on the
bound `n` for the length of the list. -/
theorem quickselect_spec (n : Nat) :
    ∀ (xs : List Nat) (k : Nat), xs.length ≤ n → k < xs.length →
      (isort xs)[k]? = some (quickselect xs k) := by
  induction n with
  | zero =>
    intro xs k hn hk
    exfalso
    omega
  | succ n ih =>
    intro xs k hn hk
    cases xs with
    | nil => simp at hk
    | cons p rest =>
      have hrest : rest.length ≤ n := by
        simp only [List.length_cons] at hn
        omega
      have hL : (below p rest).length ≤ n := by
        have := below_length_le p rest
        omega
      have hH : (atLeast p rest).length ≤ n := by
        have := atLeast_length_le p rest
        omega
      have hlen : (below p rest).length + (atLeast p rest).length = rest.length := by
        have h := (List.filter_append_perm (fun x => decide (x < p)) rest).length_eq
        simpa [List.length_append, below, atLeast] using h
      have hkrest : k < rest.length + 1 := by
        simpa using hk
      have hLiso : (isort (below p rest)).length = (below p rest).length :=
        (isort_sorted_perm (below p rest)).2.length_eq
      rw [isort_cons p rest]
      simp only [quickselect]
      split
      · rename_i h1
        rw [List.getElem?_append_left (by omega), ih (below p rest) k hL h1]
      · rename_i h1
        split
        · rename_i h2
          rw [List.getElem?_append_right (by omega),
            show k - (isort (below p rest)).length = 0 by omega, List.getElem?_cons_zero]
        · rename_i h2
          rw [List.getElem?_append_right (by omega),
            show k - (isort (below p rest)).length = (k - (below p rest).length - 1) + 1 by omega,
            List.getElem?_cons_succ]
          exact ih (atLeast p rest) (k - (below p rest).length - 1) hH (by omega)

/-- For an index `k` inside the list, quickselect returns the element at position `k`
of the sorted list. -/
theorem quickselect_eq_sorted (xs : List Nat) (k : Nat) (hk : k < xs.length) :
    (isort xs)[k]? = some (quickselect xs k) :=
  quickselect_spec xs.length xs k (Nat.le_refl _) hk

/-- In a sorted list, the element at position `k` (if it is `r`) has at most `k` strictly
smaller elements before it and more than `k` elements that are at most `r`. -/
theorem sorted_count (S : List Nat) :
    ∀ (k r : Nat), List.Pairwise (· ≤ ·) S → S[k]? = some r →
      (S.filter (fun x => decide (x < r))).length ≤ k ∧
        k < (S.filter (fun x => decide (x ≤ r))).length := by
  induction S with
  | nil =>
    intro k r _ h
    simp at h
  | cons a S ih =>
    intro k r hS h
    have hA : ∀ b ∈ S, a ≤ b := (List.pairwise_cons.1 hS).1
    have hS' : List.Pairwise (· ≤ ·) S := (List.pairwise_cons.1 hS).2
    cases k with
    | zero =>
      have har : a = r := by simpa using h
      subst har
      have hnone : (S.filter (fun x => decide (x < a))).length = 0 := by
        apply List.length_eq_zero_iff.2
        apply List.filter_eq_nil_iff.2
        intro b hb
        have := hA b hb
        simp only [decide_eq_true_eq]
        omega
      simp [hnone]
    | succ k =>
      have hk : S[k]? = some r := by simpa using h
      obtain ⟨ih1, ih2⟩ := ih k r hS' hk
      have hrS : a ≤ r := hA r (List.mem_of_getElem? hk)
      constructor
      · by_cases har : a < r
        · simp [har]
          omega
        · simp [har]
          omega
      · simp [hrS]
        omega

/-- For an index `k` inside the list, the result `r` of quickselect is characterized by
counting: at most `k` elements of the list are strictly smaller than `r`, and more
than `k` elements are at most `r`. This characterization is correct even when the
list contains duplicates. -/
theorem quickselect_count (xs : List Nat) (k : Nat) (hk : k < xs.length) :
    (xs.filter (fun x => decide (x < quickselect xs k))).length ≤ k ∧
      k < (xs.filter (fun x => decide (x ≤ quickselect xs k))).length := by
  have hiso := isort_sorted_perm xs
  have hc := sorted_count (isort xs) k (quickselect xs k) hiso.1 (quickselect_eq_sorted xs k hk)
  have hf1 := (hiso.2.filter (fun x => decide (x < quickselect xs k))).length_eq
  have hf2 := (hiso.2.filter (fun x => decide (x ≤ quickselect xs k))).length_eq
  rw [← hf1, ← hf2]
  exact hc
