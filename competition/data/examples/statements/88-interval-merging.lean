/-!
# Merging closed intervals

An interval `[lo, hi]` of natural numbers is closed: it contains every number `x`
with `lo ≤ x ≤ hi`. Given a list of intervals, we want to merge overlapping or
touching intervals, so that the result is a list of disjoint intervals that cover
exactly the same points as the input.

The method has two steps:

* `sortByLo` sorts the intervals by their left end (insertion sort);
* `mergeSorted` walks through the sorted list, and whenever the next interval starts
  no later than one unit after the current merged interval ends, it extends the
  current interval instead of starting a new one.

The theorems state that the merged list covers exactly the same points as the
input, and that its intervals are sorted and separated by a gap of at least one
unit (so they are pairwise disjoint and not adjacent). Every theorem is left as
`sorry`; the complete development is in the matching proofs file.
-/

/-- A closed interval `[lo, hi]` of natural numbers. -/
structure Interval where
  /-- The smallest number in the interval. -/
  lo : Nat
  /-- The largest number in the interval. -/
  hi : Nat

/-- Insert an interval into a list that is sorted by left end, so that the result
is still sorted by left end. -/
def insertByLo (i : Interval) : List Interval → List Interval
  | [] => [i]
  | j :: js => if i.lo ≤ j.lo then i :: j :: js else j :: insertByLo i js

/-- Sort a list of intervals by left end, by insertion. -/
def sortByLo : List Interval → List Interval
  | [] => []
  | i :: is => insertByLo i (sortByLo is)

/-- Merge a list of intervals that is already sorted by left end. -/
def mergeSorted : List Interval → List Interval
  | [] => []
  | [i] => [i]
  | a :: b :: rest =>
    if b.lo ≤ a.hi + 1 then
      mergeSorted ({ lo := a.lo, hi := max a.hi b.hi } :: rest)
    else
      a :: mergeSorted (b :: rest)
termination_by l => l.length
decreasing_by
  all_goals sorry

/-- Merge a list of closed intervals: sort them by left end, then merge the
overlapping or touching ones. -/
def mergeIntervals (l : List Interval) : List Interval :=
  mergeSorted (sortByLo l)

/-- Merging does not change the set of covered points: a number lies in one of the
output intervals exactly when it lies in one of the input intervals. -/
theorem merge_covers (l : List Interval) (hl : ∀ i ∈ l, i.lo ≤ i.hi) (x : Nat) :
    (∃ i ∈ l, i.lo ≤ x ∧ x ≤ i.hi) ↔ (∃ i ∈ mergeIntervals l, i.lo ≤ x ∧ x ≤ i.hi) :=
  by sorry

/-- The output intervals are sorted by left end. -/
theorem merge_sorted (l : List Interval) :
    List.Pairwise (fun a b => a.lo ≤ b.lo) (mergeIntervals l) :=
  by sorry

/-- Any two output intervals are disjoint and not adjacent: the earlier one ends at
least two units before the later one starts. -/
theorem merge_gap (l : List Interval) :
    List.Pairwise (fun a b => a.hi + 1 < b.lo) (mergeIntervals l) :=
  by sorry
