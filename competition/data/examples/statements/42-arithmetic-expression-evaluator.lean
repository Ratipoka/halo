/-
Arithmetic expressions, their evaluation, and a simplifier.

An expression is a tree built from numerals, variables, sums and products of
natural numbers. Variables are identified by a natural number index, and an
environment is a function giving the value of each variable. `eval` computes the
value of an expression in an environment. `simplify` rewrites an expression
into an equivalent and usually smaller one: it removes additions of zero and
multiplications by one, and it folds additions and multiplications of two
numerals into a single numeral.

The theorems ask us to check two properties of the simplifier: it does not
change the value of an expression in any environment, and it never makes an
expression bigger.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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

/-- Simplification preserves the value of an expression in every environment. -/
theorem simplify_eval (env : Nat → Nat) (e : Expr) : eval env (simplify e) = eval env e := sorry

/-- Simplification never increases the size of an expression. -/
theorem simplify_size (e : Expr) : size (simplify e) ≤ size e := sorry
