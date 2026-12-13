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

/-- The count array stores, at each index `v ≤ k`, the number of occurrences of `v`
in the input. -/
theorem countArray_spec (k : Nat) (l : List Nat) (v : Nat) (hv : v ≤ k) :
    (countArray k l).getD v 0 = l.count v := by sorry

/-- The output of counting sort is sorted in non-decreasing order. -/
theorem countingSort_sorted (k : Nat) (l : List Nat) :
    List.Pairwise (· ≤ ·) (countingSort k l) := by sorry

/-- When every element is at most `k`, the output of counting sort is a
rearrangement of the input. -/
theorem countingSort_perm (k : Nat) (l : List Nat) (h : ∀ x ∈ l, x ≤ k) :
    List.Perm (countingSort k l) l := by sorry
