/-!
Safe head of a list: complete proofs.

This file has the same definition and theorem statements as the statements file.
Each claim is settled by a case analysis on the list, followed by simplification
with the defining equations of `safeHead`.
-/

/-- First element of a list of naturals, or `none` for the empty list. -/
def safeHead : List Nat → Option Nat
  | [] => none
  | x :: _ => some x

/-- The safe head of a list that starts with `x` is `x`. -/
theorem safeHead_cons (x : Nat) (xs : List Nat) : safeHead (x :: xs) = some x := rfl

/-- The safe head is missing exactly when the list is empty. -/
theorem safeHead_eq_none_iff (xs : List Nat) : safeHead xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [safeHead]
  | cons x rest => simp [safeHead]

/-- Whatever element the safe head returns is an element of the list. -/
theorem safeHead_mem (xs : List Nat) (x : Nat) (h : safeHead xs = some x) : x ∈ xs := by
  cases xs with
  | nil => simp [safeHead] at h
  | cons y rest =>
    simp only [safeHead, Option.some.injEq] at h
    subst h
    simp
