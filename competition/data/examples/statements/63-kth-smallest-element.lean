/-!
# k-th smallest element by quickselect

Given a list `xs` of natural numbers and an index `k`, the k-th smallest element
(counting from `0`) is the element that would sit at position `k` if the list were
sorted. Quickselect finds it without sorting the whole list: it picks the first
element `p` as a pivot, splits the rest of the list into the elements strictly
smaller than `p` and the elements not smaller than `p`, and then recurses only
into the part that contains position `k`.

Two reference notions are used. `isort` is insertion sort, a simple sorting
function that serves as the specification of the sorted order. `quickselect`
returns `0` when the index is out of range (the empty list has no k-th element).

Termination is part of the exercise: each recursive call must work on a strictly
shorter list.

The theorems at the end are to be proven: quickselect returns the element at
position `k` of the sorted list, and this element is characterized by counting, in
a way that is correct even when the list contains duplicates.
-/

/-- Inserts `x` into a sorted list of natural numbers, just before the first element
that is at least `x`. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Insertion sort on lists of natural numbers. It is the reference for the sorted
order: its output is the sorted version of its input. -/
def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (isort xs)

/-- The elements of `rest` that are strictly smaller than the pivot `p`, in their
original order. -/
def below (p : Nat) (rest : List Nat) : List Nat :=
  rest.filter (fun x => decide (x < p))

/-- The elements of `rest` that are not smaller than the pivot `p`, in their original
order. -/
def atLeast (p : Nat) (rest : List Nat) : List Nat :=
  rest.filter (fun x => !decide (x < p))

/-- Quickselect: returns the element at position `k` of the sorted version of `xs`,
counting from `0`. If the list is empty the result is `0`. The first element is the
pivot, and the search continues in the smaller elements, is answered by the pivot,
or continues in the elements not smaller than the pivot. -/
def quickselect (xs : List Nat) (k : Nat) : Nat :=
  match xs with
  | [] => 0
  | p :: rest =>
    if k < (below p rest).length then quickselect (below p rest) k
    else if k = (below p rest).length then p
    else quickselect (atLeast p rest) (k - (below p rest).length - 1)
termination_by xs.length
decreasing_by all_goals sorry

/-- For an index `k` inside the list, quickselect returns the element at position `k`
of the sorted list. -/
theorem quickselect_eq_sorted (xs : List Nat) (k : Nat) (hk : k < xs.length) :
    (isort xs)[k]? = some (quickselect xs k) := by
  sorry

/-- For an index `k` inside the list, the result `r` of quickselect is characterized by
counting: at most `k` elements of the list are strictly smaller than `r`, and more
than `k` elements are at most `r`. This characterization is correct even when the
list contains duplicates. -/
theorem quickselect_count (xs : List Nat) (k : Nat) (hk : k < xs.length) :
    (xs.filter (fun x => decide (x < quickselect xs k))).length ≤ k ∧
      k < (xs.filter (fun x => decide (x ≤ quickselect xs k))).length := by
  sorry
