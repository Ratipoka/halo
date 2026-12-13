/-!
# Selection sort on `List Nat`

Selection sort repeatedly extracts the smallest remaining element. Here
`minOf m l` computes the smallest element of `m :: l`, and `removeOne x l`
deletes the first occurrence of `x` from `l`. Then `selectionSort` outputs the
minimum of the current list and recurses on what is left.

To be proven:
* the output of `selectionSort` is sorted (`List.Pairwise (· ≤ ·)`),
* the output is a permutation of the input (`List.Perm`),
* the function terminates; the recursive call is on a strictly shorter list,
  and this termination argument must be supplied (`decreasing_by`),
* the extracted minimum is less than or equal to every element that remains.
-/

/-- Delete the first occurrence of `x` from the list, if there is one. -/
def removeOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: removeOne x ys

/-- The smallest element of `m :: l`, where `m` is a candidate minimum. -/
def minOf (m : Nat) : List Nat → Nat
  | [] => m
  | y :: ys => minOf (min m y) ys

/-- Removing an element that occurs in the list makes the list strictly shorter. -/
theorem removeOne_length_lt (x : Nat) (l : List Nat) (h : x ∈ l) :
    (removeOne x l).length < l.length := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [removeOne]
    split
    · simp
    · rename_i hne
      have hx : x ∈ ys := by
        rcases List.mem_cons.mp h with rfl | hys
        · exact absurd rfl hne
        · exact hys
      have := ih hx
      simp only [List.length_cons]
      omega

/-- The running minimum is always one of the candidate values. -/
theorem minOf_mem (m : Nat) (l : List Nat) : minOf m l ∈ m :: l := by
  induction l generalizing m with
  | nil => simp [minOf]
  | cons y ys ih =>
    simp only [minOf]
    rcases List.mem_cons.mp (ih (min m y)) with h1 | h1
    · rw [h1]
      rcases (show min m y = m ∨ min m y = y by omega) with e | e
      · rw [e]
        exact List.mem_cons_self
      · rw [e]
        exact List.mem_cons_of_mem m List.mem_cons_self
    · exact List.mem_cons_of_mem m (List.mem_cons_of_mem y h1)

/-- The running minimum never exceeds the initial candidate. -/
theorem minOf_le_self (m : Nat) (l : List Nat) : minOf m l ≤ m := by
  induction l generalizing m with
  | nil => simp [minOf]
  | cons y ys ih =>
    simp only [minOf]
    have := ih (min m y)
    omega

/-- The running minimum is at most every element of the list. -/
theorem minOf_le_mem (m : Nat) (l : List Nat) : ∀ a ∈ l, minOf m l ≤ a := by
  induction l generalizing m with
  | nil => simp
  | cons y ys ih =>
    intro a ha
    simp only [minOf]
    rcases List.mem_cons.mp ha with rfl | ha'
    · have := minOf_le_self (min m a) ys
      omega
    · exact ih (min m y) a ha'

/-- The minimum of `x :: xs` is at most every element of `x :: xs`. -/
theorem minOf_le_cons (x : Nat) (xs : List Nat) (a : Nat) (h : a ∈ x :: xs) :
    minOf x xs ≤ a := by
  rcases List.mem_cons.mp h with rfl | h'
  · exact minOf_le_self _ _
  · exact minOf_le_mem x xs a h'

/-- Every element of the result of `removeOne` already occurred in the list. -/
theorem removeOne_subset (x : Nat) (l : List Nat) (a : Nat) (h : a ∈ removeOne x l) :
    a ∈ l := by
  induction l with
  | nil => simp [removeOne] at h
  | cons y ys ih =>
    simp only [removeOne] at h
    split at h
    · exact List.mem_cons_of_mem y h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (ih h')

/-- Putting the first occurrence of `m` back in front of `removeOne m l`
gives a rearrangement of `l`. -/
theorem cons_removeOne_perm (m : Nat) (l : List Nat) (h : m ∈ l) :
    List.Perm (m :: removeOne m l) l := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [removeOne]
    split
    · rename_i hy
      subst hy
      exact List.Perm.refl _
    · rename_i hne
      have hm : m ∈ ys := by
        rcases List.mem_cons.mp h with rfl | hys
        · exact absurd rfl hne
        · exact hys
      exact (List.Perm.swap y m _).trans (List.Perm.cons y (ih hm))

/-- Selection sort: output the minimum of the list, then sort what remains
after removing that minimum. -/
def selectionSort (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | x :: xs => minOf x xs :: selectionSort (removeOne (minOf x xs) (x :: xs))
termination_by l.length
decreasing_by
  exact removeOne_length_lt _ _ (minOf_mem x xs)

/-- The output of selection sort is a rearrangement of the input. -/
theorem selectionSort_perm (l : List Nat) :
    List.Perm (selectionSort l) l := by
  induction l using selectionSort.induct with
  | case1 => simp [selectionSort]
  | case2 x xs ih =>
    rw [selectionSort]
    exact (List.Perm.cons _ ih).trans (cons_removeOne_perm _ _ (minOf_mem x xs))

/-- The output of selection sort is sorted in non-decreasing order. -/
theorem selectionSort_sorted (l : List Nat) :
    List.Pairwise (· ≤ ·) (selectionSort l) := by
  induction l using selectionSort.induct with
  | case1 => simp [selectionSort]
  | case2 x xs ih =>
    rw [selectionSort, List.pairwise_cons]
    constructor
    · intro a ha
      have hmem := (selectionSort_perm _).mem_iff.mp ha
      exact minOf_le_cons x xs a (removeOne_subset _ _ a hmem)
    · exact ih

/-- The minimum extracted in one step is at most every element that remains
in the list after its removal. -/
theorem minOf_le_remaining (x : Nat) (xs : List Nat) :
    ∀ a ∈ removeOne (minOf x xs) (x :: xs), minOf x xs ≤ a := by
  intro a ha
  exact minOf_le_cons x xs a (removeOne_subset _ _ a ha)
