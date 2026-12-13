/-
Arithmetic expressions, their evaluation, and a simplifier: complete proofs.

This file contains the same definitions and theorem statements as the statements
file, now fully proved. Two helper facts describe the smart constructors `mkAdd`
and `mkMul`: they compute the same value as the operation they stand for, and they
add at most one node to the size. Both are proved by splitting on the cases of
the definition. The two main theorems then follow by structural induction on the
expression.
-/

/-- Arithmetic expressions over natural numbers, with variables. -/
inductive Expr where
  /-- A numeral. -/
  | const : Nat → Expr
  /-- A variable, identified by its index. -/
  | var : Nat → Expr
  /-- The sum of two expressions. -/
  | add : Expr → Expr → Expr
  /-- The product of two expressions. -/
  | mul : Expr → Expr → Expr

/-- The value of an expression in an environment, which gives the value of each
variable. -/
def eval (env : Nat → Nat) : Expr → Nat
  | .const n => n
  | .var x => env x
  | .add a b => eval env a + eval env b
  | .mul a b => eval env a * eval env b

/-- The number of nodes in the syntax tree of an expression. -/
def size : Expr → Nat
  | .const _ => 1
  | .var _ => 1
  | .add a b => size a + size b + 1
  | .mul a b => size a + size b + 1

/-- Builds the sum of two expressions, dropping a zero summand and folding two
numerals into one. -/
def mkAdd : Expr → Expr → Expr
  | .const m, .const n => .const (m + n)
  | .const 0, e => e
  | e, .const 0 => e
  | a, b => .add a b

/-- Builds the product of two expressions, dropping a unit factor and folding two
numerals into one. -/
def mkMul : Expr → Expr → Expr
  | .const m, .const n => .const (m * n)
  | .const 1, e => e
  | e, .const 1 => e
  | a, b => .mul a b

/-- Simplifies an expression by simplifying its operands first and then building
the operation again with `mkAdd` or `mkMul`. -/
def simplify : Expr → Expr
  | .const n => .const n
  | .var x => .var x
  | .add a b => mkAdd (simplify a) (simplify b)
  | .mul a b => mkMul (simplify a) (simplify b)

/-- The value of a sum built by `mkAdd` is the sum of the values. -/
theorem mkAdd_eval (env : Nat → Nat) (a b : Expr) :
    eval env (mkAdd a b) = eval env a + eval env b := by
  unfold mkAdd
  split <;> simp_all [eval]

/-- The value of a product built by `mkMul` is the product of the values. -/
theorem mkMul_eval (env : Nat → Nat) (a b : Expr) :
    eval env (mkMul a b) = eval env a * eval env b := by
  unfold mkMul
  split <;> simp_all [eval]

/-- Building a sum adds at most one node to the sizes of its operands. -/
theorem mkAdd_size (a b : Expr) : size (mkAdd a b) ≤ size a + size b + 1 := by
  unfold mkAdd
  split <;> simp_all [size] <;> omega

/-- Building a product adds at most one node to the sizes of its operands. -/
theorem mkMul_size (a b : Expr) : size (mkMul a b) ≤ size a + size b + 1 := by
  unfold mkMul
  split <;> simp_all [size] <;> omega

/-- Simplification preserves the value of an expression in every environment. -/
theorem simplify_eval (env : Nat → Nat) (e : Expr) : eval env (simplify e) = eval env e := by
  induction e with
  | const n => simp [simplify]
  | var x => simp [simplify]
  | add a b iha ihb =>
    simp only [simplify, mkAdd_eval, eval, iha, ihb]
  | mul a b iha ihb =>
    simp only [simplify, mkMul_eval, eval, iha, ihb]

/-- Simplification never increases the size of an expression. -/
theorem simplify_size (e : Expr) : size (simplify e) ≤ size e := by
  induction e with
  | const n => simp [simplify, size]
  | var x => simp [simplify, size]
  | add a b iha ihb =>
    have h := mkAdd_size (simplify a) (simplify b)
    simp only [simplify, size] at *
    omega
  | mul a b iha ihb =>
    have h := mkMul_size (simplify a) (simplify b)
    simp only [simplify, size] at *
    omega
