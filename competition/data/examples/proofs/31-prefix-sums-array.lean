/-!
Prefix sums of an array: complete proofs.

This file has the same definitions and theorem statements as the statements
file. The loop keeps an invariant that ties the running total and the output
array to the prefix sums of the input: after `i` steps the output has `i + 1`
entries and its entry `k` is the sum of the first `k` input entries. The final
results follow from this invariant, using the fact that a prefix of length
`i + d` splits into a prefix of length `i` and a slice of length `d`.
-/

/-- Loop that extends the output of running totals. At index `i`, with `acc` the
total of the elements before `i`, it pushes `acc + a[i]` and moves to the next
index. It stops at the end of the array and returns the output. -/
def prefixLoop (a : Array Nat) (i acc : Nat) (out : Array Nat) : Array Nat :=
  if h : i < a.size then prefixLoop a (i + 1) (acc + a[i]) (out.push (acc + a[i])) else out
termination_by a.size - i
decreasing_by
  omega

/-- Prefix sums of an array of naturals. Entry `j` of the result is the sum of the
first `j` entries of the input, so the output starts with `0` and has one more
entry than the input. -/
def prefixSums (a : Array Nat) : Array Nat :=
  prefixLoop a 0 0 #[0]

/-- Loop invariant: at index `i` the running total is the sum of the first `i`
input entries, and the output holds the prefix sums `0, ..., i`. -/
def PInv (a : Array Nat) (i acc : Nat) (out : Array Nat) : Prop :=
  i ≤ a.size ∧ out.size = i + 1 ∧ acc = (a.toList.take i).sum ∧
    ∀ k, k ≤ i → out[k]? = some (a.toList.take k).sum

/-- Extending a prefix by one more input entry adds that entry to the sum. -/
theorem sum_take_succ (a : Array Nat) (i : Nat) (hi : i < a.size) :
    (a.toList.take (i + 1)).sum = (a.toList.take i).sum + a[i] := by
  have hlen : i < a.toList.length := by
    rw [Array.length_toList]
    exact hi
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, List.sum_append]
  simp [Array.getElem_toList]

/-- Correctness of the prefix loop: under the invariant, the loop returns an
array of size `a.size + 1` whose entry `k` is the sum of the first `k` input
entries. -/
theorem prefixLoop_correct (a : Array Nat) (i acc : Nat) (out : Array Nat)
    (hinv : PInv a i acc out) :
    (prefixLoop a i acc out).size = a.size + 1 ∧
    ∀ k, k ≤ a.size → (prefixLoop a i acc out)[k]? = some (a.toList.take k).sum := by
  obtain ⟨hle, hsz, hacc, hout⟩ := hinv
  rw [prefixLoop]
  split
  · rename_i h
    apply prefixLoop_correct a (i + 1) (acc + a[i]) (out.push (acc + a[i]))
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [Array.size_push, hsz]
    · rw [hacc, sum_take_succ a i h]
    · intro k hk
      rw [Array.getElem?_push]
      split
      · rename_i hc
        have hk1 : k = i + 1 := by omega
        subst hk1
        rw [sum_take_succ a i h, hacc]
      · rename_i hc
        exact hout k (by omega)
  · rename_i h
    have hi : i = a.size := by omega
    subst hi
    refine ⟨by omega, ?_⟩
    intro k hk
    exact hout k hk
termination_by a.size - i
decreasing_by
  omega

/-- The prefix sum array has one more entry than the input array, and its entry
`k` is the sum of the first `k` input entries. -/
theorem prefixSums_correct (a : Array Nat) :
    (prefixSums a).size = a.size + 1 ∧
    ∀ k, k ≤ a.size → (prefixSums a)[k]? = some (a.toList.take k).sum := by
  unfold prefixSums
  apply prefixLoop_correct
  refine ⟨Nat.zero_le _, rfl, rfl, ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp

/-- The prefix sum array has one more entry than the input array. -/
theorem prefixSums_size (a : Array Nat) : (prefixSums a).size = a.size + 1 :=
  (prefixSums_correct a).1

/-- The sum of the slice `a[i..j)` is the difference of two prefix sums. -/
theorem prefixSums_diff (a : Array Nat) (i j : Nat) (hij : i ≤ j)
    (hi : i < (prefixSums a).size) (hj : j < (prefixSums a).size) :
    (prefixSums a)[j] - (prefixSums a)[i] = ((a.toList.drop i).take (j - i)).sum := by
  have hc := (prefixSums_correct a).2
  have ej : (prefixSums a)[j] = (a.toList.take j).sum := by
    have h := hc j (by rw [prefixSums_size] at hj; omega)
    rw [Array.getElem?_eq_getElem hj] at h
    exact Option.some.inj h
  have ei : (prefixSums a)[i] = (a.toList.take i).sum := by
    have h := hc i (by rw [prefixSums_size] at hi; omega)
    rw [Array.getElem?_eq_getElem hi] at h
    exact Option.some.inj h
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  have hd : i + d - i = d := by omega
  rw [ej, ei, List.take_add, List.sum_append, hd]
  omega

/-- Prefix sums are monotone, because the entries of the input are natural numbers. -/
theorem prefixSums_monotone (a : Array Nat) (i j : Nat) (hij : i ≤ j)
    (hi : i < (prefixSums a).size) (hj : j < (prefixSums a).size) :
    (prefixSums a)[i] ≤ (prefixSums a)[j] := by
  have hc := (prefixSums_correct a).2
  have ej : (prefixSums a)[j] = (a.toList.take j).sum := by
    have h := hc j (by rw [prefixSums_size] at hj; omega)
    rw [Array.getElem?_eq_getElem hj] at h
    exact Option.some.inj h
  have ei : (prefixSums a)[i] = (a.toList.take i).sum := by
    have h := hc i (by rw [prefixSums_size] at hi; omega)
    rw [Array.getElem?_eq_getElem hi] at h
    exact Option.some.inj h
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  rw [ej, ei, List.take_add, List.sum_append]
  omega
