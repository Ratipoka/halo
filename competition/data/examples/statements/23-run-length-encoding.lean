/-
  Example 23: Run Length Encoding

  This file defines a run-length encoder and decoder for lists of natural
  numbers. `encode` splits a list into maximal blocks of equal consecutive
  values and records each block as a pair (value, number of repetitions).
  `decode` expands such a list of pairs back into a plain list.

  To be proven: decoding an encoded list gives back the original list; every
  run in an encoding has a positive length; and two neighbouring runs always
  carry different values, so the runs are maximal.
-/

/-- Group a list into runs of equal consecutive values, recording each run as (value, length). -/
def encode : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs =>
    match encode xs with
    | (y, n) :: rest => if x = y then (y, n + 1) :: rest else (x, 1) :: (y, n) :: rest
    | [] => [(x, 1)]

/-- Expand a list of (value, count) pairs into the plain list of values it stands for. -/
def decode : List (Nat × Nat) → List Nat
  | [] => []
  | (x, n) :: ps => List.replicate n x ++ decode ps

/-- Decoding the encoding of a list gives back the original list. -/
theorem decode_encode (xs : List Nat) : decode (encode xs) = xs := by
  sorry

/-- Every run produced by `encode` has a count of at least one. -/
theorem encode_counts_pos (xs : List Nat) : ∀ p ∈ encode xs, 0 < p.2 := by
  sorry

/-- Two neighbouring runs in an encoding always carry different values. -/
theorem encode_neighbours_differ (xs : List Nat) :
    ∀ (i : Nat) (p q : Nat × Nat), (encode xs)[i]? = some p → (encode xs)[i + 1]? = some q →
      p.1 ≠ q.1 := by
  sorry
