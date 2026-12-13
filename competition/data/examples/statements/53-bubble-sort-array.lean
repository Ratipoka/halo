/-!
# Bubble sort on `Array Nat`

Bubble sort repeatedly swaps adjacent elements that are out of order. Here the
array is sorted in place by *passes*:

* `bubbleStep a i` compares the entries at positions `i` and `i + 1` and swaps
  them if they are out of order.
* `bubblePass a m` performs the compare-and-swap steps at positions
  `0, 1, …, m - 1` in this order. The effect is that the largest of the first
  `m + 1` entries moves to position `m`.
* `bubblePasses a top k` performs `k` passes with bounds `top, top - 1, …`.
* `bubbleSort a` performs `a.size - 1` passes with decreasing bounds, starting
  from `a.size - 1`. Every definition here recurses structurally, so each one
  terminates.

To be proven:
* the result of `bubbleSort` is sorted (`List.Pairwise (· ≤ ·)` on `toList`),
* the result is a permutation of the input,
* the size of the array is unchanged,
* after `k` passes, the last `k` entries are sorted and occupy the final
  positions, that is, every entry before them is at most each of them.
-/

/-- Compare the entries at positions `i` and `i + 1` of the array and swap them if
the entry at `i` is larger. Positions outside the array leave the array unchanged. -/
def bubbleStep (a : Array Nat) (i : Nat) : Array Nat :=
  if h : i + 1 < a.size then
    if a[i]'(by omega) > a[i + 1]'h then a.swap i (i + 1) (by omega) h else a
  else a

/-- One pass with bound `m`: compare-and-swap steps at positions `0, 1, …, m - 1`,
applied from left to right. -/
def bubblePass (a : Array Nat) : Nat → Array Nat
  | 0 => a
  | m + 1 => bubbleStep (bubblePass a m) m

/-- `k` passes with bounds `top`, `top - 1`, …, `top - k + 1`. -/
def bubblePasses (a : Array Nat) (top : Nat) : Nat → Array Nat
  | 0 => a
  | k + 1 => bubblePasses (bubblePass a top) (top - 1) k

/-- Bubble sort: `a.size - 1` passes with decreasing bounds, so that every pass
leaves the largest remaining entry in its final position. -/
def bubbleSort (a : Array Nat) : Array Nat :=
  bubblePasses a (a.size - 1) (a.size - 1)

/-- The output of bubble sort is sorted in non-decreasing order. -/
theorem bubbleSort_sorted (a : Array Nat) :
    List.Pairwise (· ≤ ·) (bubbleSort a).toList := by sorry

/-- The output of bubble sort is a rearrangement of the input. -/
theorem bubbleSort_perm (a : Array Nat) :
    List.Perm (bubbleSort a).toList a.toList := by sorry

/-- Bubble sort does not change the number of entries. -/
theorem bubbleSort_size (a : Array Nat) :
    (bubbleSort a).size = a.size := by sorry

/-- After `k` passes, the last `k` entries are sorted. -/
theorem bubblePasses_suffix_sorted (a : Array Nat) (k : Nat) (hk : k < a.size) :
    ∀ i j, a.size - k ≤ i → i < j → j < a.size →
      (bubblePasses a (a.size - 1) k).getD i 0 ≤ (bubblePasses a (a.size - 1) k).getD j 0 := by
  sorry

/-- After `k` passes, every entry before the last `k` entries is at most each of
those last `k` entries, so they hold the `k` largest values in their final
positions. -/
theorem bubblePasses_prefix_le (a : Array Nat) (k : Nat) (hk : k < a.size) :
    ∀ i j, i < a.size - k → a.size - k ≤ j → j < a.size →
      (bubblePasses a (a.size - 1) k).getD i 0 ≤ (bubblePasses a (a.size - 1) k).getD j 0 := by
  sorry
