/-
  Example 26: Interleave Two Lists

  This file defines `interleave`, which alternates the elements of two lists of
  natural numbers, starting with the first list. When one list runs out, the
  remaining elements of the other list are appended in order.

  The recursion swaps the two lists at each step, so it is not structural:
  termination relies on the total length of the two lists going down.

  To be proven: the length of the result is the sum of the input lengths; the
  result is a rearrangement of the concatenation of the two inputs; and when
  the inputs have equal lengths, the elements at even positions of the result
  are exactly the elements of the first list.
-/

/-- Alternate the elements of two lists, starting with the first; leftover elements of the longer list are appended. -/
def interleave (xs ys : List Nat) : List Nat :=
  match xs with
  | [] => ys
  | x :: xs' => x :: interleave ys xs'
termination_by xs.length + ys.length
decreasing_by all_goals sorry

/-- The interleaved list has as many elements as the two inputs together. -/
theorem interleave_length (xs ys : List Nat) :
    (interleave xs ys).length = xs.length + ys.length := by
  sorry

/-- The interleaved list uses exactly the elements of the two inputs, in some order. -/
theorem interleave_perm (xs ys : List Nat) :
    (interleave xs ys).Perm (xs ++ ys) := by
  sorry

/-- For inputs of equal length, the elements at even positions of the interleaving are the elements of the first list. -/
theorem interleave_even (xs ys : List Nat) (h : xs.length = ys.length) (i : Nat) :
    (interleave xs ys)[2 * i]? = xs[i]? := by
  sorry
