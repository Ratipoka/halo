/-
  Example 25: List Rotation

  This file defines a left rotation of a list of natural numbers by `k`
  positions. A single rotation moves the first element to the end, and
  `rotate xs k` applies that single step `k` times, so the count is not
  reduced modulo the length of the list.

  `rotateLinear` computes the same rotation directly, in time linear in the
  length of the list.

  To be proven: a rotated list is a permutation of the original; rotating by
  the full length gives back the original list; rotating twice is the same
  as rotating once by the sum of the two amounts; and the linear-time rotation
  agrees with the rotation applied step by step.
-/

/-- Move the first element of a list of natural numbers to the end. -/
def rotateOnce : List Nat → List Nat
  | [] => []
  | x :: xs => xs ++ [x]

/-- Rotate a list of natural numbers left by `k` positions, by applying a single left rotation `k` times. -/
def rotate (xs : List Nat) : Nat → List Nat
  | 0 => xs
  | k + 1 => rotate (rotateOnce xs) k

/-- Rotate a list of natural numbers left by `k` positions, computed directly in time linear in the length of the list. -/
def rotateLinear (xs : List Nat) (k : Nat) : List Nat :=
  xs.drop (k % xs.length) ++ xs.take (k % xs.length)

/-- A rotated list contains exactly the same elements as the original, with the same multiplicities. -/
theorem rotate_perm (xs : List Nat) (k : Nat) : (rotate xs k).Perm xs := by
  sorry

/-- Rotating a list by its own length gives back the list. -/
theorem rotate_full (xs : List Nat) : rotate xs xs.length = xs := by
  sorry

/-- Rotating left by `a` and then by `b` is the same as rotating left by `a + b`. -/
theorem rotate_rotate (xs : List Nat) (a b : Nat) :
    rotate (rotate xs a) b = rotate xs (a + b) := by
  sorry

/-- The linear-time rotation returns the same list as applying the single rotation `k` times. -/
theorem rotateLinear_eq_rotate (xs : List Nat) (k : Nat) :
    rotateLinear xs k = rotate xs k := by
  sorry
