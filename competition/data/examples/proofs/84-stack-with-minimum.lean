/-
  Example 84: Stack with Minimum (proofs)

  Same definitions and statements as the statements file, with complete proofs.
  The key notion is the invariant `Good` on the entry list: the stored minimum
  of every entry equals the minimum of the values from that entry down. It holds
  for the empty stack, is kept by push, and is inherited by pop. The reported
  minimum is then the minimum of the stored values by induction over commands.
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

/-- The consistency condition on stored minima: each entry's minimum is the minimum of the values from that entry down to the bottom. -/
def Good : List (Nat × Nat) → Prop
  | [] => True
  | (v, m) :: rest => some m = (((v, m) :: rest).map Prod.fst).min? ∧ Good rest

/-- Pushing a value places it on top of the values already on the stack. -/
theorem toList_push (x : Nat) (s : MinStack) :
    (s.push x).toList = x :: s.toList := by
  simp [MinStack.push, MinStack.toList]

/-- Popping removes the top value and leaves the rest of the stack unchanged. -/
theorem toList_pop (s : MinStack) :
    s.pop.toList = s.toList.tail := by
  simp [MinStack.pop, MinStack.toList]

/-- A good stack stays good after a push. -/
theorem good_push (x : Nat) (es : List (Nat × Nat)) (h : Good es) :
    Good ((MinStack.push x ⟨es⟩).entries) := by
  cases es with
  | nil =>
    simp [MinStack.push, Good]
  | cons p rest =>
    obtain ⟨v, m⟩ := p
    show Good ((x, min x m) :: (v, m) :: rest)
    refine ⟨?_, h⟩
    have hm : some m = (v :: rest.map Prod.fst).min? := by
      simpa only [List.map_cons] using h.1
    simp only [List.map_cons]
    rw [List.min?_cons, ← hm]
    rfl

/-- A good stack stays good after a pop, since the remaining entries are a tail. -/
theorem good_pop (es : List (Nat × Nat)) (h : Good es) :
    Good (MinStack.pop ⟨es⟩).entries := by
  cases es with
  | nil => simp [MinStack.pop, Good]
  | cons p rest =>
    simp only [Good] at h
    simp only [MinStack.pop, List.tail_cons]
    exact h.2

/-- Every command keeps a good stack good. -/
theorem good_applyStackOp (op : StackOp) (s : MinStack) (h : Good s.entries) :
    Good (applyStackOp op s).entries := by
  cases op with
  | push x =>
    obtain ⟨es⟩ := s
    exact good_push x es h
  | pop =>
    obtain ⟨es⟩ := s
    exact good_pop es h

/-- Every sequence of commands applied to a good stack yields a good stack. -/
theorem good_runStackOps (ops : List StackOp) (s : MinStack) (h : Good s.entries) :
    Good (runStackOps ops s).entries := by
  induction ops generalizing s with
  | nil => exact h
  | cons op rest ih => exact ih (applyStackOp op s) (good_applyStackOp op s h)

/-- For a good stack, the reported minimum is the minimum of the values on it. -/
theorem getMin_of_good (s : MinStack) (h : Good s.entries) :
    s.getMin = s.toList.min? := by
  obtain ⟨es⟩ := s
  cases es with
  | nil => simp [MinStack.getMin, MinStack.toList]
  | cons p rest =>
    obtain ⟨v, m⟩ := p
    simp only [Good] at h
    simp only [MinStack.getMin, MinStack.toList, List.head?_cons, Option.map_some,
      List.map_cons]
    exact h.1

/-- After any sequence of pushes and pops from the empty stack, the reported minimum is the minimum of the values on the stack. -/
theorem getMin_run (ops : List StackOp) :
    (runStackOps ops MinStack.empty).getMin =
      (runStackOps ops MinStack.empty).toList.min? :=
  getMin_of_good _ (good_runStackOps ops MinStack.empty (by simp [MinStack.empty, Good]))
