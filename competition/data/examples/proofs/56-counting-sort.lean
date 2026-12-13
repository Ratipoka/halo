/-!
# Counting sort on `List Nat` with values bounded by `k`

Counting sort first counts how many times each value `v ∈ {0, …, k}` occurs in
the input, storing the counts in an array of size `k + 1`. It then writes the
values back in increasing order, each value repeated as many times as it was
counted.

Values greater than `k` are not counted, so the permutation guarantee is only
meaningful when every input element is at most `k`; that hypothesis is required
explicitly by the permutation theorem.

To be proven:
* the count array records, at index `v`, the number of occurrences of `v`,
* the output of `countingSort` is sorted (`List.Pairwise (· ≤ ·)`),
* when every input element is at most `k`, the output is a permutation of the
  input (`List.Perm`).

Termination is not an issue here: all recursion is structural on a list or on a
natural number.
-/

/-- Count the occurrences of every value of the list in an array of size `k + 1`,
where entry `v` of the result counts the value `v`. -/
def countArray (k : Nat) (l : List Nat) : Array Nat :=
  l.foldl (fun c v => c.set! v (c.getD v 0 + 1)) (Array.replicate (k + 1) 0)

/-- Write out the values `0, 1, …, n - 1` in increasing order, each repeated as
many times as its count in the array says. -/
def emitRange (counts : Array Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => emitRange counts n ++ List.replicate (counts.getD n 0) n

/-- Counting sort of a list of natural numbers, using a count array of size `k + 1`. -/
def countingSort (k : Nat) (l : List Nat) : List Nat :=
  emitRange (countArray k l) (k + 1)

/-- Incrementing entry `x` of an array changes the entry at `v` by one exactly
when `x = v`, provided `v` is inside the array. -/
theorem step_getD (c : Array Nat) (x v : Nat) (hv : v < c.size) :
    (c.set! x (c.getD x 0 + 1)).getD v 0 = c.getD v 0 + (if x = v then 1 else 0) := by
  by_cases h : x = v
  · subst h
    simp [Array.getD, hv]
  · simp [h]

/-- Folding the increment step over a list adds the count of `v` to the entry `v`. -/
theorem foldl_count (k : Nat) (l : List Nat) :
    ∀ (c : Array Nat), c.size = k + 1 → ∀ v, v ≤ k →
      (l.foldl (fun c v => c.set! v (c.getD v 0 + 1)) c).getD v 0
        = c.getD v 0 + l.count v := by
  induction l with
  | nil => intro c _ v _; simp
  | cons x xs ih =>
    intro c hc v hv
    simp only [List.foldl_cons]
    have hsize : (c.set! x (c.getD x 0 + 1)).size = k + 1 := by simp [hc]
    rw [ih _ hsize v hv, step_getD c x v (by omega), List.count_cons]
    by_cases h : x = v
    · subst h
      simp
      omega
    · simp [h]

/-- Entries of `emitRange` are all smaller than the bound `n`. -/
theorem emitRange_lt (counts : Array Nat) (n : Nat) :
    ∀ e ∈ emitRange counts n, e < n := by
  induction n with
  | zero => intro e he; simp [emitRange] at he
  | succ n ih =>
    intro e he
    simp only [emitRange, List.mem_append, List.mem_replicate] at he
    rcases he with h | ⟨_, rfl⟩
    · have := ih e h
      omega
    · omega

/-- The emitted list is sorted for every bound. -/
theorem emitRange_sorted (counts : Array Nat) (n : Nat) :
    List.Pairwise (· ≤ ·) (emitRange counts n) := by
  induction n with
  | zero => simp [emitRange]
  | succ n ih =>
    simp only [emitRange]
    rw [List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · rw [List.pairwise_replicate]
      exact Or.inr (Nat.le_refl _)
    · intro a ha b hb
      have ha' := emitRange_lt counts n a ha
      have hb' := (List.mem_replicate.mp hb).2
      omega

/-- The number of occurrences of `v` among the emitted values is the stored count. -/
theorem emitRange_count (counts : Array Nat) (n v : Nat) :
    (emitRange counts n).count v = if v < n then counts.getD v 0 else 0 := by
  induction n with
  | zero => simp [emitRange]
  | succ n ih =>
    simp only [emitRange]
    rw [List.count_append, ih, List.count_replicate]
    by_cases hvn : v < n
    · have h1 : (n == v) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        omega
      simp [hvn, h1]
      omega
    · by_cases hv : v = n
      · subst hv
        simp
      · have h1 : (n == v) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          omega
        simp [hvn, h1]
        omega

/-- The count array stores, at each index `v ≤ k`, the number of occurrences of `v`
in the input. -/
theorem countArray_spec (k : Nat) (l : List Nat) (v : Nat) (hv : v ≤ k) :
    (countArray k l).getD v 0 = l.count v := by
  unfold countArray
  rw [foldl_count k l (Array.replicate (k + 1) 0) (by simp) v hv]
  simp [Array.getD]

/-- The output of counting sort is sorted in non-decreasing order. -/
theorem countingSort_sorted (k : Nat) (l : List Nat) :
    List.Pairwise (· ≤ ·) (countingSort k l) :=
  emitRange_sorted (countArray k l) (k + 1)

/-- When every element is at most `k`, the output of counting sort is a
rearrangement of the input. -/
theorem countingSort_perm (k : Nat) (l : List Nat) (h : ∀ x ∈ l, x ≤ k) :
    List.Perm (countingSort k l) l := by
  unfold countingSort
  apply List.perm_iff_count.mpr
  intro a
  rw [emitRange_count]
  by_cases ha : a < k + 1
  · simp only [ha, ↓reduceIte]
    exact countArray_spec k l a (by omega)
  · simp only [ha, ↓reduceIte]
    exact (List.count_eq_zero.mpr (fun hmem => by have := h a hmem; omega)).symm
