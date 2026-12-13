/-
Compiling arithmetic expressions to a stack machine, and proving the compiler
correct.

Expressions are trees built from numerals, variables, sums and products, as in
the evaluator example. A small stack machine runs lists of instructions: `push n`
puts a numeral on the stack, `load x` puts the value of variable `x` on the stack,
and `add` or `mul` pop the two top values and push their sum or product. The
machine is a partial function: an `add` or `mul` applied to a stack with fewer
than two values fails, and `run` returns `none`.

`compile` turns an expression into a list of instructions that evaluates it in
postfix order: the code for the left operand, then the code for the right
operand, then the operation. The theorems ask us to check that running the
compiled code computes exactly the value of the expression, that this also holds
when the code is followed by other instructions and when the stack already holds
values, and that compiled code never makes the machine fail.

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

/-- The instructions of the stack machine. -/
inductive Instr where
  /-- Pushes a numeral onto the stack. -/
  | push : Nat → Instr
  /-- Pushes the value of a variable onto the stack. -/
  | load : Nat → Instr
  /-- Pops two values and pushes their sum. -/
  | add : Instr
  /-- Pops two values and pushes their product. -/
  | mul : Instr

/-- Runs a list of instructions on a stack, whose top is the head of the list.
The result is the final stack, or `none` if an arithmetic instruction finds fewer
than two values on the stack. In a binary operation the top value is the right
operand. -/
def run (env : Nat → Nat) : List Instr → List Nat → Option (List Nat)
  | [], s => some s
  | .push n :: is, s => run env is (n :: s)
  | .load x :: is, s => run env is (env x :: s)
  | .add :: is, a :: b :: s => run env is ((b + a) :: s)
  | .add :: _, _ => none
  | .mul :: is, a :: b :: s => run env is ((b * a) :: s)
  | .mul :: _, _ => none

/-- Compiles an expression into postfix code: the code of the left operand, the
code of the right operand, and then the operation. -/
def compile : Expr → List Instr
  | .const n => [.push n]
  | .var x => [.load x]
  | .add a b => compile a ++ compile b ++ [.add]
  | .mul a b => compile a ++ compile b ++ [.mul]

/-- Running the compiled code on an empty stack leaves exactly the value of the
expression. -/
theorem compile_correct (env : Nat → Nat) (e : Expr) :
    run env (compile e) [] = some [eval env e] := sorry

/-- The compiled code of an expression, followed by any other code, behaves as
the other code applied to the value of the expression pushed on the stack. -/
theorem run_compile_append (env : Nat → Nat) (e : Expr) (rest : List Instr) (s : List Nat) :
    run env (compile e ++ rest) s = run env rest (eval env e :: s) := sorry

/-- Running the compiled code on any stack pushes the value of the expression
and changes nothing else. -/
theorem run_compile (env : Nat → Nat) (e : Expr) (s : List Nat) :
    run env (compile e) s = some (eval env e :: s) := sorry

/-- Compiled code never makes the machine fail, whatever the stack is. -/
theorem compile_no_underflow (env : Nat → Nat) (e : Expr) (s : List Nat) :
    run env (compile e) s ≠ none := sorry
