/-
Compiling arithmetic expressions to a stack machine: complete proofs.

This file contains the same definitions and theorem statements as the statements
file, now fully proved. The central lemma is `run_compile_append`, proved by
induction on the expression and generalizing the trailing code and the stack:
the code of the left operand, then the right operand, then the operation runs
exactly as the operation applied to the two values. The other theorems follow
from it by simple rewriting.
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

/-- The compiled code of an expression, followed by any other code, behaves as
the other code applied to the value of the expression pushed on the stack. -/
theorem run_compile_append (env : Nat → Nat) (e : Expr) (rest : List Instr) (s : List Nat) :
    run env (compile e ++ rest) s = run env rest (eval env e :: s) := by
  induction e generalizing rest s with
  | const n => simp [compile, run, eval]
  | var x => simp [compile, run, eval]
  | add a b iha ihb =>
    have e1 : compile (Expr.add a b) ++ rest = compile a ++ (compile b ++ (Instr.add :: rest)) := by
      simp [compile]
    rw [e1, iha, ihb]
    simp [run, eval]
  | mul a b iha ihb =>
    have e1 : compile (Expr.mul a b) ++ rest = compile a ++ (compile b ++ (Instr.mul :: rest)) := by
      simp [compile]
    rw [e1, iha, ihb]
    simp [run, eval]

/-- Running the compiled code on an empty stack leaves exactly the value of the
expression. -/
theorem compile_correct (env : Nat → Nat) (e : Expr) :
    run env (compile e) [] = some [eval env e] := by
  have h := run_compile_append env e [] []
  simpa [run] using h

/-- Running the compiled code on any stack pushes the value of the expression
and changes nothing else. -/
theorem run_compile (env : Nat → Nat) (e : Expr) (s : List Nat) :
    run env (compile e) s = some (eval env e :: s) := by
  have h := run_compile_append env e [] s
  simpa [run] using h

/-- Compiled code never makes the machine fail, whatever the stack is. -/
theorem compile_no_underflow (env : Nat → Nat) (e : Expr) (s : List Nat) :
    run env (compile e) s ≠ none := by
  rw [run_compile]
  simp
