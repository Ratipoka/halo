/-!
# Merge sort on `List Nat` (with a sort key)

Merge sort splits the input into two halves, sorts each half recursively and
merges the two sorted results.

To make stability meaningful on natural numbers, the sort is parameterized by a
key `key : Nat → Nat`: elements are ordered by their key, and elements with equal
keys must keep their original relative order. Choosing `key := id` gives the
ordinary sort on values.

To be proven:
* the output of `mergeSortBy` is sorted by key (`List.Pairwise`),
* the output is a permutation of the input (`List.Perm`),
* the function terminates: both halves are strictly shorter than the input, and
  this argument must be supplied (`decreasing_by`),
* `merge` of two sorted lists is sorted and is a permutation of their append,
* stability: for every key value `k`, the elements with key `k` appear in the
  output in the same relative order as in the input.
-/

/-- Merge two lists, each already sorted by `key`, into one list sorted by `key`.
When the keys of the two current heads are equal, the head of the first list is
taken first. -/
def merge (key : Nat → Nat) (xs ys : List Nat) : List Nat :=
  match xs, ys with
  | [], ys => ys
  | x :: xs', [] => x :: xs'
  | x :: xs', y :: ys' =>
    if key x ≤ key y then x :: merge key xs' (y :: ys')
    else y :: merge key (x :: xs') ys'
termination_by xs.length + ys.length
decreasing_by
  all_goals simp
  all_goals omega

/-- Sort a list by `key` using merge sort: split in two halves, sort each half,
and merge the results. -/
def mergeSortBy (key : Nat → Nat) (l : List Nat) : List Nat :=
  if h : l.length < 2 then l
  else merge key (mergeSortBy key (l.take (l.length / 2)))
    (mergeSortBy key (l.drop (l.length / 2)))
termination_by l.length
decreasing_by
  all_goals simp [List.length_take, List.length_drop]
  all_goals omega

/-- Merging two lists gives a rearrangement of their concatenation. -/
theorem merge_perm (key : Nat → Nat) (xs ys : List Nat) :
    List.Perm (merge key xs ys) (xs ++ ys) := by
  induction xs, ys using merge.induct key with
  | case1 ys => simp [merge]
  | case2 x xs' => simp [merge]
  | case3 x xs' y ys' hxy ih =>
    simp only [merge, hxy, ↓reduceIte]
    exact (List.Perm.cons x ih).trans (by simp)
  | case4 x xs' y ys' hxy ih =>
    simp only [merge, hxy, ↓reduceIte]
    exact (List.Perm.cons y ih).trans List.perm_middle.symm

/-- Merging two lists sorted by key gives a list sorted by key. -/
theorem merge_sorted (key : Nat → Nat) (xs ys : List Nat)
    (hx : List.Pairwise (fun a b => key a ≤ key b) xs)
    (hy : List.Pairwise (fun a b => key a ≤ key b) ys) :
    List.Pairwise (fun a b => key a ≤ key b) (merge key xs ys) := by
  revert hx hy
  induction xs, ys using merge.induct key with
  | case1 ys => intro _ hy; simpa [merge] using hy
  | case2 x xs' => intro hx _; simpa [merge] using hx
  | case3 x xs' y ys' hxy ih =>
    intro hx hy
    simp only [merge, hxy, ↓reduceIte]
    rw [List.pairwise_cons] at hx
    rw [List.pairwise_cons]
    refine ⟨?_, ih hx.2 hy⟩
    intro a ha
    have hmem := (merge_perm key xs' (y :: ys')).mem_iff.mp ha
    rcases List.mem_append.mp hmem with h1 | h1
    · exact hx.1 a h1
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hxy
      · have := (List.pairwise_cons.mp hy).1 a h2
        exact Nat.le_trans hxy this
  | case4 x xs' y ys' hxy ih =>
    intro hx hy
    simp only [merge, hxy, ↓reduceIte]
    rw [List.pairwise_cons] at hy
    rw [List.pairwise_cons]
    refine ⟨?_, ih hx hy.2⟩
    intro a ha
    have hmem := (merge_perm key (x :: xs') ys').mem_iff.mp ha
    rcases List.mem_append.mp hmem with h1 | h1
    · rcases List.mem_cons.mp h1 with rfl | h2
      · omega
      · have := (List.pairwise_cons.mp hx).1 a h2
        exact Nat.le_trans (by omega) this
    · exact hy.1 a h1

/-- Merging two lists sorted by key keeps, for each key value, the elements of
that key in their original order. -/
theorem merge_stable (key : Nat → Nat) (xs ys : List Nat) (k : Nat)
    (hx : List.Pairwise (fun a b => key a ≤ key b) xs)
    (hy : List.Pairwise (fun a b => key a ≤ key b) ys) :
    (merge key xs ys).filter (fun x => key x == k)
      = xs.filter (fun x => key x == k) ++ ys.filter (fun x => key x == k) := by
  revert hx hy
  induction xs, ys using merge.induct key with
  | case1 ys => intro _ _; simp [merge]
  | case2 x xs' => intro _ _; simp [merge]
  | case3 x xs' y ys' hxy ih =>
    intro hx hy
    simp only [merge, hxy, ↓reduceIte]
    rw [List.pairwise_cons] at hx
    rw [List.filter_cons, ih hx.2 hy, List.filter_cons]
    split <;> simp_all
  | case4 x xs' y ys' hxy ih =>
    intro hx hy
    simp only [merge, hxy, ↓reduceIte]
    rw [List.pairwise_cons] at hy
    rw [List.filter_cons, ih hx hy.2]
    by_cases hk : key y = k
    · have hnil : List.filter (fun a => key a == k) (x :: xs') = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simp only [beq_iff_eq]
        intro hak
        have h1 := (List.pairwise_cons.mp hx).1 a
        have hxa : key x ≤ key a := by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact Nat.le_refl _
          · exact h1 ha'
        omega
      subst hk
      rw [hnil]
      simp
    · simp [List.filter_cons, hk]

/-- A list of length below two is trivially sorted. -/
theorem short_sorted (key : Nat → Nat) (l : List Nat) (h : l.length < 2) :
    List.Pairwise (fun a b => key a ≤ key b) l := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · simp only [List.length_cons] at h
    omega

/-- The output of merge sort is sorted by key. -/
theorem mergeSortBy_sorted (key : Nat → Nat) (l : List Nat) :
    List.Pairwise (fun a b => key a ≤ key b) (mergeSortBy key l) := by
  induction l using mergeSortBy.induct with
  | case1 x h =>
    rw [mergeSortBy]
    simp only [h, ↓reduceDIte]
    exact short_sorted key x h
  | case2 x h ih1 ih2 =>
    rw [mergeSortBy]
    simp only [h, ↓reduceDIte]
    exact merge_sorted key _ _ ih1 ih2

/-- The ordinary sort on values: with the identity key the output is sorted. -/
theorem mergeSortBy_id_sorted (l : List Nat) :
    List.Pairwise (· ≤ ·) (mergeSortBy id l) :=
  mergeSortBy_sorted id l

/-- The output of merge sort is a rearrangement of the input. -/
theorem mergeSortBy_perm (key : Nat → Nat) (l : List Nat) :
    List.Perm (mergeSortBy key l) l := by
  induction l using mergeSortBy.induct with
  | case1 x h =>
    rw [mergeSortBy]
    simp only [h, ↓reduceDIte]
    exact List.Perm.refl _
  | case2 x h ih1 ih2 =>
    rw [mergeSortBy]
    simp only [h, ↓reduceDIte]
    refine (merge_perm key _ _).trans ((ih1.append ih2).trans ?_)
    rw [List.take_append_drop]

/-- Stability: for every key value `k`, the elements with key `k` keep their
original relative order. -/
theorem mergeSortBy_stable (key : Nat → Nat) (l : List Nat) (k : Nat) :
    (mergeSortBy key l).filter (fun x => key x == k) = l.filter (fun x => key x == k) := by
  induction l using mergeSortBy.induct with
  | case1 x h =>
    rw [mergeSortBy]
    simp only [h, ↓reduceDIte]
  | case2 x h ih1 ih2 =>
    rw [mergeSortBy]
    simp only [h, ↓reduceDIte]
    rw [merge_stable key _ _ k (mergeSortBy_sorted key _) (mergeSortBy_sorted key _)]
    rw [ih1, ih2, ← List.filter_append, List.take_append_drop]
