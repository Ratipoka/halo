/-
Peano natural numbers: a custom inductive type of natural numbers.

Instead of using the built-in `Nat`, a natural number is here a value of the
type `Peano`, built from `zero` and `succ`, exactly as in Peano's
axioms. On top of this type we define the conversions to and from `Nat`, an
addition, and a comparison `le` returning a Boolean.

The theorems ask us to check that the conversions are mutually inverse (so
`Peano` represents the same numbers as `Nat`), that addition is commutative and
associative, and that the comparison is a total order: reflexive, transitive,
antisymmetric and total.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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
theorem toNat_ofNat (n : Nat) : toNat (ofNat n) = n := sorry

/-- Converting a Peano number to a built-in natural number and back gives it again. -/
theorem ofNat_toNat (m : Peano) : ofNat (toNat m) = m := sorry

/-- The order of the summands does not matter. -/
theorem add_comm (a b : Peano) : add a b = add b a := sorry

/-- Grouping of summands does not matter. -/
theorem add_assoc (a b c : Peano) : add (add a b) c = add a (add b c) := sorry

/-- Every Peano number is less than or equal to itself. -/
theorem le_refl (m : Peano) : le m m = true := sorry

/-- The comparison is transitive. -/
theorem le_trans (a b c : Peano) (hab : le a b = true) (hbc : le b c = true) :
    le a c = true := sorry

/-- The comparison is antisymmetric: two numbers that are less than or equal to
each other are equal. -/
theorem le_antisymm (a b : Peano) (hab : le a b = true) (hba : le b a = true) :
    a = b := sorry

/-- The comparison is total: for any two numbers, one is less than or equal to
the other. -/
theorem le_total (a b : Peano) : (le a b || le b a) = true := sorry

end Peano
