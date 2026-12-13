/-!
# Maximum subarray sum (Kadane's algorithm)

Given a list of integers, we want the largest sum of a non-empty contiguous block
of consecutive entries (a *subarray*). A direct method looks at all the blocks and
takes the best, which costs quadratic time. Kadane's algorithm does a single
left-to-right pass, keeping two numbers:

* `cur`: the best sum of a non-empty block that ends at the current element,
* `best`: the best sum of a non-empty block seen so far.

For each new element `x`, the best block ending there either starts at `x` or
extends the previous best block ending at the last element, so
`cur' = max x (cur + x)`, and then `best' = max best cur'`.

The theorem states that the result of Kadane's algorithm equals the maximum over
all contiguous non-empty sublists of the list, written in the quadratic form
(a list is a contiguous block of `l` when `l = pre ++ s ++ suf`). Every theorem is
left as `sorry`; the complete development is in the matching proofs file.
-/

/-- The sum of the entries of a list of integers. -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-- One pass of Kadane's algorithm over the remaining entries. `cur` is the best sum of
a block ending at the previous entry, `best` the best sum found so far. -/
def kadaneAux : Int → Int → List Int → Int
  | _, best, [] => best
  | cur, best, x :: xs =>
    let cur' := max x (cur + x)
    kadaneAux cur' (max best cur') xs

/-- The maximum subarray sum of a list, computed by Kadane's algorithm. It is `none`
for the empty list, which has no non-empty subarray. -/
def kadane : List Int → Option Int
  | [] => none
  | x :: xs => some (kadaneAux x x xs)

/-- When Kadane's algorithm returns `m`, the number `m` is the largest sum of a
non-empty contiguous block of the list: every such block has sum at most `m`, and
some such block has sum exactly `m`. -/
theorem kadane_correct (l : List Int) (m : Int) (hk : kadane l = some m) :
    (∀ pre s suf, l = pre ++ s ++ suf → s ≠ [] → sumInt s ≤ m) ∧
      (∃ pre s suf, l = pre ++ s ++ suf ∧ s ≠ [] ∧ sumInt s = m) :=
  by sorry
