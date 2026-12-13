/-
  Example 20: Remove Duplicates

  This file defines `dedup`, which removes repeated natural numbers from a list
  while keeping the first occurrence of each value. The recursion is not
  structural: the tail is filtered of the value just kept, so termination
  relies on the length of the list going down.

  To be proven: the result has no repetitions, it contains exactly the values
  of the input, it is a sublist of the input, and applying `dedup` twice is the
  same as applying it once.
-/

/-- Remove repeated natural numbers from a list, keeping only the first occurrence of each value. -/
def dedup (xs : List Nat) : List Nat :=
  match xs with
  | [] => []
  | x :: rest => x :: dedup (rest.filter (fun y => y != x))
termination_by xs.length
decreasing_by all_goals sorry

/-- A value occurs in the result of `dedup` exactly when it occurs in the input. -/
theorem mem_dedup (x : Nat) (xs : List Nat) : x ∈ dedup xs ↔ x ∈ xs := by
  sorry

/-- The result of `dedup` contains no value twice. -/
theorem dedup_nodup (xs : List Nat) : (dedup xs).Nodup := by
  sorry

/-- The result of `dedup` is a sublist of the input list. -/
theorem dedup_sublist (xs : List Nat) : (dedup xs).Sublist xs := by
  sorry

/-- Removing repetitions a second time changes nothing. -/
theorem dedup_idempotent (xs : List Nat) : dedup (dedup xs) = dedup xs := by
  sorry
