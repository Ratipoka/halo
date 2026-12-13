/-
Peano natural numbers: complete proofs.

This file contains the same definitions and theorem statements as the statements
file, now fully proved. The helper lemmas record the computation rules of
addition on the left (`add zero m = m` and `add (succ m) n = succ (add m n)`),
which are not definitional in this direction, and the basic facts about the
comparison used in the order theorems. Everything else is proved by induction
on the relevant Peano argument, with `simp` unfolding the definitions.
-/

/-- Natural numbers in the style of Peano: either `zero`, or the successor of
another natural number. -/
inductive Peano where
  /-- The number zero. -/
  | zero : Peano
  /-- The successor of a natural number. -/
  | succ : Peano → Peano

namespace Peano

/-- Converts a built-in natural number into its Peano representation. -/
def ofNat : Nat → Peano
  | 0 => zero
  | n + 1 => succ (ofNat n)

/-- Converts a Peano number into the built-in natural number it stands for. -/
def toNat : Peano → Nat
  | zero => 0
  | succ n => toNat n + 1

/-- Addition of Peano numbers, defined by recursion on the second summand. -/
def add : Peano → Peano → Peano
  | m, zero => m
  | m, succ n => succ (add m n)

/-- The comparison `le m n` is true when `m` is less than or equal to `n`. -/
def le : Peano → Peano → Bool
  | zero, _ => true
  | succ _, zero => false
  | succ m, succ n => le m n

/-- Converting a built-in natural number to Peano form and back gives it again. -/
theorem toNat_ofNat (n : Nat) : toNat (ofNat n) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ofNat, toNat, ih]

/-- Converting a Peano number to a built-in natural number and back gives it again. -/
theorem ofNat_toNat (m : Peano) : ofNat (toNat m) = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [ofNat, toNat, ih]

/-- Adding zero on the left leaves a Peano number unchanged. -/
theorem add_zero_left (m : Peano) : add zero m = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [add, ih]

/-- Adding a successor on the left is the successor of the sum. -/
theorem add_succ_left (m n : Peano) : add (succ m) n = succ (add m n) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [add, ih]

/-- The order of the summands does not matter. -/
theorem add_comm (a b : Peano) : add a b = add b a := by
  induction b with
  | zero => simp [add, add_zero_left]
  | succ k ih => simp [add, add_succ_left, ih]

/-- Grouping of summands does not matter. -/
theorem add_assoc (a b c : Peano) : add (add a b) c = add a (add b c) := by
  induction c with
  | zero => rfl
  | succ k ih => simp [add, ih]

/-- Every Peano number is less than or equal to itself. -/
theorem le_refl (m : Peano) : le m m = true := by
  induction m with
  | zero => rfl
  | succ k ih => simp [le, ih]

/-- The comparison is transitive. -/
theorem le_trans (a b c : Peano) (hab : le a b = true) (hbc : le b c = true) :
    le a c = true := by
  induction a generalizing b c with
  | zero => simp [le]
  | succ a ih =>
    cases b with
    | zero => simp [le] at hab
    | succ b =>
      cases c with
      | zero => simp [le] at hbc
      | succ c => exact ih b c (by simpa [le] using hab) (by simpa [le] using hbc)

/-- The comparison is antisymmetric: two numbers that are less than or equal to
each other are equal. -/
theorem le_antisymm (a b : Peano) (hab : le a b = true) (hba : le b a = true) :
    a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => simp [le] at hba
  | succ a ih =>
    cases b with
    | zero => simp [le] at hab
    | succ b =>
      have h : a = b := ih b (by simpa [le] using hab) (by simpa [le] using hba)
      rw [h]

/-- The comparison is total: for any two numbers, one is less than or equal to
the other. -/
theorem le_total (a b : Peano) : (le a b || le b a) = true := by
  induction a generalizing b with
  | zero => simp [le]
  | succ a ih =>
    cases b with
    | zero => simp [le]
    | succ b => simp [le, ih b]

end Peano
