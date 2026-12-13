/-!
# 0/1 knapsack by dynamic programming

We are given a list of items, each with a weight and a value, and a capacity `C`.
We must choose a subset of the items whose total weight does not exceed `C`,
and we want its total value to be as large as possible.

The code below solves this with a dynamic programming table indexed by the
capacity. The table is built one row per item, starting from the last item:
the row of an item gives, for each capacity `c`, the best value reachable with
the items from that item on. Each row is obtained from the row of the next
item by deciding, for every capacity, whether to take the current item.

The theorems state that the value returned by the table is achieved by an
actual subset of the items within the capacity, and that no subset within the
capacity has a larger value.

This file contains the same definitions and theorem statements as the statements
file, now fully proved. The proof compares the table with the recursive
description `knapNaive` (the same choice, skip or take, made without a table),
and then proves achievability and optimality for that description.
-/

/-- An item of the knapsack problem, with its weight and its value. -/
structure Item where
  /-- The weight of the item. -/
  weight : Nat
  /-- The value of the item. -/
  value : Nat

/-- The total weight of a list of items. -/
def totalWeight : List Item → Nat
  | [] => 0
  | it :: rest => it.weight + totalWeight rest

/-- The total value of a list of items. -/
def totalValue : List Item → Nat
  | [] => 0
  | it :: rest => it.value + totalValue rest

/-- Compute the row of the table for one item, from the row `prev` of the
items that follow it. Entry `c` of `prev` is the best value for capacity `c`. -/
def nextRow (it : Item) (prev : List Nat) : List Nat :=
  (List.range prev.length).map (fun c =>
    if it.weight ≤ c then max (prev.getD c 0) (it.value + prev.getD (c - it.weight) 0)
    else prev.getD c 0)

/-- The table of the items, built from the last item to the first, for the
capacities `0, 1, ..., C`. -/
def knapsackRow (items : List Item) (C : Nat) : List Nat :=
  items.foldr nextRow (List.replicate (C + 1) 0)

/-- The best total value of a subset of the items whose weight does not exceed
`C`, read from the table. -/
def knapsackDP (items : List Item) (C : Nat) : Nat :=
  (knapsackRow items C).getD C 0

/-- The best value for capacity `c` using the items of a list, computed directly
from the recursive description: skip the first item, or take it if it fits. -/
def knapNaive : List Item → Nat → Nat
  | [], _ => 0
  | it :: rest, c =>
    if it.weight ≤ c then max (knapNaive rest c) (it.value + knapNaive rest (c - it.weight))
    else knapNaive rest c

/-- The length of a row is the number of capacities. -/
theorem length_nextRow (it : Item) (prev : List Nat) :
    (nextRow it prev).length = prev.length := by
  simp [nextRow]

/-- Every row of the table has one entry per capacity `0, ..., C`. -/
theorem length_knapsackRow (items : List Item) (C : Nat) :
    (knapsackRow items C).length = C + 1 := by
  induction items with
  | nil => simp [knapsackRow]
  | cons it rest ih =>
    simp only [knapsackRow, List.foldr_cons] at ih ⊢
    rw [length_nextRow, ih]

/-- Entry `c` of a row built by `nextRow`. -/
theorem getD_nextRow (it : Item) (prev : List Nat) (c : Nat) (hc : c < prev.length) :
    (nextRow it prev).getD c 0 =
      if it.weight ≤ c then max (prev.getD c 0) (it.value + prev.getD (c - it.weight) 0)
      else prev.getD c 0 := by
  unfold nextRow
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
  simp

/-- The table entries are the values of the recursive description. -/
theorem table_eq_naive (items : List Item) (C : Nat) : ∀ c, c < C + 1 →
    (knapsackRow items C).getD c 0 = knapNaive items c := by
  induction items with
  | nil =>
    intro c hc
    rw [List.getD_eq_getElem?_getD]
    simp [knapsackRow, knapNaive, hc]
  | cons it rest ih =>
    intro c hc
    have hlen : c < (knapsackRow rest C).length := by
      rw [length_knapsackRow]
      exact hc
    have e : knapsackRow (it :: rest) C = nextRow it (knapsackRow rest C) := rfl
    rw [e, getD_nextRow it _ c hlen]
    unfold knapNaive
    have hcw : c - it.weight < C + 1 := by omega
    rw [ih c hc, ih (c - it.weight) hcw]

/-- The DP value equals the recursive value. -/
theorem knapsackDP_eq (items : List Item) (C : Nat) :
    knapsackDP items C = knapNaive items C :=
  table_eq_naive items C C (by omega)

/-- Achievability for the recursive description. -/
theorem naive_achievable (items : List Item) : ∀ c,
    ∃ s, List.Sublist s items ∧ totalWeight s ≤ c ∧ totalValue s = knapNaive items c := by
  induction items with
  | nil =>
    intro c
    exact ⟨[], List.Sublist.slnil, by simp [totalWeight], by simp [totalValue, knapNaive]⟩
  | cons it rest ih =>
    intro c
    by_cases hw : it.weight ≤ c
    · unfold knapNaive
      rw [ite_eq_left hw, Nat.max_def]
      split
      · -- taking the item is at least as good
        obtain ⟨s, hs, hsw, hsv⟩ := ih (c - it.weight)
        refine ⟨it :: s, List.Sublist.cons_cons it hs, ?_, ?_⟩
        · simp only [totalWeight]
          omega
        · simp only [totalValue]
          omega
      · -- skipping the item is strictly better
        obtain ⟨s, hs, hsw, hsv⟩ := ih c
        exact ⟨s, List.Sublist.cons it hs, hsw, hsv⟩
    · unfold knapNaive
      rw [ite_eq_right hw]
      obtain ⟨s, hs, hsw, hsv⟩ := ih c
      exact ⟨s, List.Sublist.cons it hs, hsw, hsv⟩

/-- Optimality for the recursive description. -/
theorem naive_optimal (l1 l2 : List Item) (h : List.Sublist l1 l2) : ∀ c,
    totalWeight l1 ≤ c → totalValue l1 ≤ knapNaive l2 c := by
  induction h with
  | slnil =>
    intro c _
    simp [totalValue]
  | cons it _ ih =>
    intro c hc
    unfold knapNaive
    by_cases hw : it.weight ≤ c
    · rw [ite_eq_left hw]
      exact Nat.le_trans (ih c hc) (Nat.le_max_left _ _)
    · rw [ite_eq_right hw]
      exact ih c hc
  | cons_cons it _ ih =>
    intro c hc
    simp only [totalWeight] at hc
    have hw : it.weight ≤ c := by omega
    have hr := ih (c - it.weight) (by omega)
    unfold knapNaive
    rw [ite_eq_left hw]
    simp only [totalValue]
    exact Nat.le_trans (Nat.add_le_add_left hr _) (Nat.le_max_right _ _)

/-- The value returned by the table is the value of a subset of the items whose
total weight is at most `C`. -/
theorem knapsack_achievable (items : List Item) (C : Nat) :
    ∃ s, List.Sublist s items ∧ totalWeight s ≤ C ∧ totalValue s = knapsackDP items C := by
  rw [knapsackDP_eq]
  exact naive_achievable items C

/-- No subset of the items with total weight at most `C` has a larger total value
than the value returned by the table. -/
theorem knapsack_optimal (items : List Item) (C : Nat) (s : List Item)
    (hs : List.Sublist s items) (hw : totalWeight s ≤ C) :
    totalValue s ≤ knapsackDP items C := by
  rw [knapsackDP_eq]
  exact naive_optimal s items hs C hw
