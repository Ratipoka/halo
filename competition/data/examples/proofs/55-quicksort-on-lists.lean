/-!
# Quicksort on `List Nat`

Quicksort takes the head of a non-empty list as the pivot, splits the tail into
the elements smaller than the pivot and the elements not smaller than it, sorts
both parts recursively, and places the pivot between the two sorted parts.

The insertion sort below is included only as a reference: quicksort must agree
with it on every input.

To be proven:
* the output of `quicksort` is sorted (`List.Pairwise (· ≤ ·)`),
* the output is a permutation of the input (`List.Perm`),
* the function terminates: each recursive call is on a list strictly shorter
  than the input, and this argument must be supplied (`decreasing_by`),
* quicksort and insertion sort return the same list on every input.
-/

/-- Insert `x` into the sorted list `ys` so that the result is still sorted. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Sort a list of natural numbers by inserting its elements one by one into the
sorted list built from the rest of the input. -/
def insertionSort : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (insertionSort xs)

/-- The elements of `xs` that are strictly smaller than the pivot `p`. -/
def smaller (p : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun x => decide (x < p))

/-- The elements of `xs` that are not strictly smaller than the pivot `p`. -/
def notSmaller (p : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun x => !decide (x < p))

/-- Quicksort: the head is the pivot, the tail is partitioned into elements below
the pivot and elements not below it, and the two parts are sorted recursively
around the pivot. -/
def quicksort (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | p :: xs => quicksort (smaller p xs) ++ (p :: quicksort (notSmaller p xs))
termination_by l.length
decreasing_by
  all_goals simp only [smaller, notSmaller, List.length_cons]
  · have := List.length_filter_le (fun x => decide (x < p)) xs
    omega
  · have := List.length_filter_le (fun x => !decide (x < p)) xs
    omega

/-- Membership in `smaller` means being in the tail and strictly below the pivot. -/
theorem mem_smaller (p b : Nat) (xs : List Nat) :
    b ∈ smaller p xs ↔ b ∈ xs ∧ b < p := by
  simp [smaller, List.mem_filter]

/-- Membership in `notSmaller` means being in the tail and not below the pivot. -/
theorem mem_notSmaller (p b : Nat) (xs : List Nat) :
    b ∈ notSmaller p xs ↔ b ∈ xs ∧ p ≤ b := by
  simp [notSmaller, List.mem_filter]

/-- Inserting `x` into `ys` only rearranges the elements of `x :: ys`. -/
theorem insertSorted_perm (x : Nat) (ys : List Nat) :
    List.Perm (insertSorted x ys) (x :: ys) := by
  induction ys with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

/-- Inserting an element into a sorted list gives a sorted list. -/
theorem insertSorted_sorted (x : Nat) (ys : List Nat)
    (h : List.Pairwise (· ≤ ·) ys) :
    List.Pairwise (· ≤ ·) (insertSorted x ys) := by
  induction ys with
  | nil => simp [insertSorted]
  | cons y ys ih2 =>
    have hy : List.Pairwise (· ≤ ·) (y :: ys) := h
    rw [List.pairwise_cons] at h
    simp only [insertSorted]
    split
    · rename_i hxy
      rw [List.pairwise_cons]
      refine ⟨?_, hy⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hxy
      · exact Nat.le_trans hxy (h.1 a ha)
    · rename_i hxy
      rw [List.pairwise_cons]
      refine ⟨?_, ih2 h.2⟩
      intro a ha
      have hmem := (insertSorted_perm x ys).mem_iff.mp ha
      rcases List.mem_cons.mp hmem with rfl | ha'
      · omega
      · exact h.1 a ha'

/-- The output of insertion sort is sorted in non-decreasing order. -/
theorem insertionSort_sorted (xs : List Nat) :
    List.Pairwise (· ≤ ·) (insertionSort xs) := by
  induction xs with
  | nil => simp [insertionSort]
  | cons x xs ih =>
    simp only [insertionSort]
    exact insertSorted_sorted x _ ih

/-- The output of insertion sort is a rearrangement of the input. -/
theorem insertionSort_perm (xs : List Nat) :
    List.Perm (insertionSort xs) xs := by
  induction xs with
  | nil => simp [insertionSort]
  | cons x xs ih =>
    simp only [insertionSort]
    exact (insertSorted_perm x _).trans (List.Perm.cons x ih)

/-- The output of quicksort is a rearrangement of the input. -/
theorem quicksort_perm (l : List Nat) :
    List.Perm (quicksort l) l := by
  induction l using quicksort.induct with
  | case1 => simp [quicksort]
  | case2 p xs ih1 ih2 =>
    rw [quicksort]
    refine (List.Perm.append ih1 (List.Perm.cons p ih2)).trans ?_
    refine List.perm_middle.trans ?_
    exact List.Perm.cons p (List.filter_append_perm (fun x => decide (x < p)) xs)

/-- The output of quicksort is sorted in non-decreasing order. -/
theorem quicksort_sorted (l : List Nat) :
    List.Pairwise (· ≤ ·) (quicksort l) := by
  induction l using quicksort.induct with
  | case1 => simp [quicksort]
  | case2 p xs ih1 ih2 =>
    rw [quicksort, List.pairwise_append]
    refine ⟨ih1, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, ih2⟩
      intro b hb
      exact (mem_notSmaller p b xs).mp ((quicksort_perm _).mem_iff.mp hb) |>.2
    · intro a ha b hb
      have haA := (mem_smaller p a xs).mp ((quicksort_perm _).mem_iff.mp ha)
      rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · have hbB := (mem_notSmaller p b xs).mp ((quicksort_perm _).mem_iff.mp hb')
        omega

/-- Two sorted lists that are permutations of each other are equal. -/
theorem sorted_perm_eq (xs : List Nat) :
    ∀ (ys : List Nat), List.Pairwise (· ≤ ·) xs → List.Pairwise (· ≤ ·) ys →
      List.Perm xs ys → xs = ys := by
  induction xs with
  | nil =>
    intro ys _ _ hp
    cases ys with
    | nil => rfl
    | cons y ys => simp at hp
  | cons x xs ih =>
    intro ys hx hy hp
    cases ys with
    | nil => simp at hp
    | cons y ys =>
      rw [List.pairwise_cons] at hx hy
      have h1 : x ≤ y := by
        rcases List.mem_cons.mp (hp.symm.mem_iff.mp (List.mem_cons_self)) with rfl | h
        · exact Nat.le_refl _
        · exact hx.1 y h
      have h2 : y ≤ x := by
        rcases List.mem_cons.mp (hp.mem_iff.mp (List.mem_cons_self)) with rfl | h
        · exact Nat.le_refl _
        · exact hy.1 x h
      have hxy : x = y := by omega
      subst hxy
      have hp' : List.Perm xs ys := (List.perm_cons x).mp hp
      rw [ih ys hx.2 hy.2 hp']

/-- Quicksort and insertion sort agree on every input. -/
theorem quicksort_eq_insertionSort (l : List Nat) :
    quicksort l = insertionSort l :=
  sorted_perm_eq _ _ (quicksort_sorted l) (insertionSort_sorted l)
    ((quicksort_perm l).trans (insertionSort_perm l).symm)
