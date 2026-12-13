/-
  Example 84: Stack with Minimum

  A stack of natural numbers that can report its minimum in constant time. Each
  stack entry stores its value together with the minimum of that value and all
  values below it, so the minimum is always available at the top without
  scanning the stack. Pushing and popping are the usual stack operations.

  The stack is updated by a sequence of commands (`push` and `pop`) that start
  from the empty stack.

  To be proven: push and pop act on the list of values like cons and tail, and
  for every sequence of commands the reported minimum is the minimum of the
  values currently on the stack.
-/

/-- A stack of natural numbers; each entry pairs a value with the minimum of the values from that entry down to the bottom. The top of the stack is the head of the list. -/
structure MinStack where
  entries : List (Nat × Nat)

/-- The empty stack. -/
def MinStack.empty : MinStack := ⟨[]⟩

/-- The values on the stack, from top to bottom. -/
def MinStack.toList (s : MinStack) : List Nat :=
  s.entries.map Prod.fst

/-- The minimum value on the stack, or none when the stack is empty. -/
def MinStack.getMin (s : MinStack) : Option Nat :=
  s.entries.head?.map Prod.snd

/-- Push a value onto the stack, recording the new minimum with it. -/
def MinStack.push (x : Nat) (s : MinStack) : MinStack :=
  let m := match s.entries with
    | [] => x
    | (_, m') :: _ => min x m'
  ⟨(x, m) :: s.entries⟩

/-- Remove the top value of the stack; popping an empty stack leaves it empty. -/
def MinStack.pop (s : MinStack) : MinStack :=
  ⟨s.entries.tail⟩

/-- A command applied to the stack: push a value, or pop the top value. -/
inductive StackOp where
  | push (x : Nat)
  | pop

/-- Apply one command to a stack. -/
def applyStackOp : StackOp → MinStack → MinStack
  | .push x, s => s.push x
  | .pop, s => s.pop

/-- Apply a sequence of commands to a stack, in order. -/
def runStackOps : List StackOp → MinStack → MinStack
  | [], s => s
  | op :: ops, s => runStackOps ops (applyStackOp op s)

/-- Pushing a value places it on top of the values already on the stack. -/
theorem toList_push (x : Nat) (s : MinStack) :
    (s.push x).toList = x :: s.toList := by
  sorry

/-- Popping removes the top value and leaves the rest of the stack unchanged. -/
theorem toList_pop (s : MinStack) :
    s.pop.toList = s.toList.tail := by
  sorry

/-- After any sequence of pushes and pops from the empty stack, the reported minimum is the minimum of the values on the stack. -/
theorem getMin_run (ops : List StackOp) :
    (runStackOps ops MinStack.empty).getMin =
      (runStackOps ops MinStack.empty).toList.min? := by
  sorry
