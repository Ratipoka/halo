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
capacity has a larger value. Every theorem is left as `sorry`; the complete
development is in the matching proofs file.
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

/-- The value returned by the table is the value of a subset of the items whose
total weight is at most `C`. -/
theorem knapsack_achievable (items : List Item) (C : Nat) :
    ∃ s, List.Sublist s items ∧ totalWeight s ≤ C ∧ totalValue s = knapsackDP items C :=
  by sorry

/-- No subset of the items with total weight at most `C` has a larger total value
than the value returned by the table. -/
theorem knapsack_optimal (items : List Item) (C : Nat) (s : List Item)
    (hs : List.Sublist s items) (hw : totalWeight s ≤ C) :
    totalValue s ≤ knapsackDP items C :=
  by sorry
