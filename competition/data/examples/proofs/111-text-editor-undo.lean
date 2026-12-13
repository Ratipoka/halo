/-
  Example 111: Text Editor Undo (proofs)

  Same definitions and theorem statements as the statements file, now with
  complete proofs. The invariant `EdInv` says that the cursor lies between 0 and
  the length of the text, and that every saved snapshot in the undo and redo
  stacks is a valid text-and-cursor pair. It is preserved by every operation,
  hence by every sequence of operations.
-/

/-- The editor: the text as a list of characters, the cursor position (the number of
characters before it), the undo stack and the redo stack. Each stack holds saved
(text, cursor) snapshots, the most recent first. -/
structure Editor where
  text : List Char
  cursor : Nat
  undoStack : List (List Char × Nat)
  redoStack : List (List Char × Nat)

/-- Editing commands: insert a character at the cursor, delete the character before
the cursor, move the cursor, undo the last edit and redo the last undone edit. -/
inductive Op where
  | insert (c : Char)
  | deleteBefore
  | moveLeft
  | moveRight
  | undo
  | redo

/-- The empty buffer with the cursor at the start and no history. -/
def emptyEditor : Editor :=
  { text := [], cursor := 0, undoStack := [], redoStack := [] }

/-- Apply one command. The result is `none` when the command cannot be carried out
(for instance deleting at the start of the text, or undoing with no history). Every
edit saves the current text and cursor for undo and clears the redo history. -/
def step (e : Editor) : Op → Option Editor
  | .insert c =>
    some { text := e.text.take e.cursor ++ [c] ++ e.text.drop e.cursor,
           cursor := e.cursor + 1,
           undoStack := (e.text, e.cursor) :: e.undoStack,
           redoStack := [] }
  | .deleteBefore =>
    if 0 < e.cursor then
      some { text := e.text.take (e.cursor - 1) ++ e.text.drop e.cursor,
             cursor := e.cursor - 1,
             undoStack := (e.text, e.cursor) :: e.undoStack,
             redoStack := [] }
    else none
  | .moveLeft =>
    if 0 < e.cursor then some { e with cursor := e.cursor - 1 } else none
  | .moveRight =>
    if e.cursor < e.text.length then some { e with cursor := e.cursor + 1 } else none
  | .undo =>
    match e.undoStack with
    | [] => none
    | (t, c) :: rest =>
      some { text := t, cursor := c, undoStack := rest,
             redoStack := (e.text, e.cursor) :: e.redoStack }
  | .redo =>
    match e.redoStack with
    | [] => none
    | (t, c) :: rest =>
      some { text := t, cursor := c,
             undoStack := (e.text, e.cursor) :: e.undoStack,
             redoStack := rest }

/-- Apply one command, leaving the editor unchanged when it is rejected. -/
def applyOp (e : Editor) (op : Op) : Editor :=
  (step e op).getD e

/-- The editor reached from the empty buffer by applying the commands in order. -/
def runOps (ops : List Op) : Editor :=
  ops.foldl applyOp emptyEditor

/-- Invariant: the cursor is never past the end of the text, and every saved snapshot
is a valid text-and-cursor pair. -/
def EdInv (e : Editor) : Prop :=
  e.cursor ≤ e.text.length ∧
  ∀ p ∈ e.undoStack ++ e.redoStack, p.2 ≤ p.1.length

/-- The empty editor satisfies the invariant. -/
theorem edInv_empty : EdInv emptyEditor := by
  simp [EdInv, emptyEditor]

/-- An accepted command preserves the invariant. -/
theorem edInv_step (e e' : Editor) (op : Op) (hI : EdInv e) (hs : step e op = some e') :
    EdInv e' := by
  obtain ⟨hc, hsnap⟩ := hI
  cases op with
  | insert ch =>
    simp only [step] at hs
    cases hs
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]
      omega
    · intro p hp
      simp only [List.append_nil, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hc
      · exact hsnap p (List.mem_append_left _ hp)
  | deleteBefore =>
    simp only [step] at hs
    split at hs
    · rename_i hlt
      cases hs
      refine ⟨?_, ?_⟩
      · simp only [List.length_append, List.length_take, List.length_drop]
        omega
      · intro p hp
        simp only [List.append_nil, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hc
        · exact hsnap p (List.mem_append_left _ hp)
    · cases hs
  | moveLeft =>
    simp only [step] at hs
    split at hs
    · rename_i hlt
      cases hs
      exact ⟨by simp only; omega, hsnap⟩
    · cases hs
  | moveRight =>
    simp only [step] at hs
    split at hs
    · rename_i hlt
      cases hs
      exact ⟨by simp only; omega, hsnap⟩
    · cases hs
  | undo =>
    simp only [step] at hs
    cases hu : e.undoStack with
    | nil => simp [hu] at hs
    | cons p rest =>
      obtain ⟨t, n⟩ := p
      simp only [hu] at hs
      cases hs
      have hmem : (t, n) ∈ e.undoStack := by simp [hu]
      have hpn : n ≤ t.length := hsnap (t, n) (List.mem_append_left _ hmem)
      refine ⟨hpn, ?_⟩
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hsnap q (List.mem_append_left _ (by simp [hu, hq]))
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact hc
        · exact hsnap q (List.mem_append_right _ hq)
  | redo =>
    simp only [step] at hs
    cases hr : e.redoStack with
    | nil => simp [hr] at hs
    | cons p rest =>
      obtain ⟨t, n⟩ := p
      simp only [hr] at hs
      cases hs
      have hmem : (t, n) ∈ e.redoStack := by simp [hr]
      have hpn : n ≤ t.length := hsnap (t, n) (List.mem_append_right _ hmem)
      refine ⟨hpn, ?_⟩
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact hc
        · exact hsnap q (List.mem_append_left _ hq)
      · exact hsnap q (List.mem_append_right _ (by simp [hr, hq]))

/-- Applying one command preserves the invariant, whether or not it is accepted. -/
theorem edInv_applyOp (e : Editor) (op : Op) (hI : EdInv e) : EdInv (applyOp e op) := by
  unfold applyOp
  cases hs : step e op with
  | none => simpa using hI
  | some e' =>
    simp only [Option.getD_some]
    exact edInv_step e e' op hI hs

/-- Any sequence of commands, started from a state satisfying the invariant, ends in a
state satisfying the invariant. -/
theorem edInv_foldl (ops : List Op) (e : Editor) (hI : EdInv e) :
    EdInv (ops.foldl applyOp e) := by
  induction ops generalizing e with
  | nil => exact hI
  | cons op ops ih => exact ih _ (edInv_applyOp e op hI)

/-- The cursor of the editor reached by any sequence of commands lies between 0 and the
length of the text. -/
theorem cursor_in_bounds (ops : List Op) :
    (runOps ops).cursor ≤ (runOps ops).text.length :=
  (edInv_foldl ops emptyEditor edInv_empty).1

/-- Undoing an insertion gives back the text and the cursor from before it. -/
theorem undo_after_insert (s s1 s2 : Editor) (c : Char)
    (h1 : step s (.insert c) = some s1) (h2 : step s1 .undo = some s2) :
    s2.text = s.text ∧ s2.cursor = s.cursor := by
  simp only [step] at h1
  cases h1
  simp only [step] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-- Undoing a deletion gives back the text and the cursor from before it. -/
theorem undo_after_delete (s s1 s2 : Editor)
    (h1 : step s .deleteBefore = some s1) (h2 : step s1 .undo = some s2) :
    s2.text = s.text ∧ s2.cursor = s.cursor := by
  simp only [step] at h1
  split at h1
  · rename_i hlt
    cases h1
    simp only [step] at h2
    cases h2
    exact ⟨rfl, rfl⟩
  · cases h1

/-- Redoing after an undo gives back the text and the cursor from before the undo. -/
theorem redo_after_undo (s s1 s2 : Editor)
    (h1 : step s .undo = some s1) (h2 : step s1 .redo = some s2) :
    s2.text = s.text ∧ s2.cursor = s.cursor := by
  simp only [step] at h1
  cases hu : s.undoStack with
  | nil => simp [hu] at h1
  | cons p rest =>
    obtain ⟨t, n⟩ := p
    simp only [hu] at h1
    cases h1
    simp only [step] at h2
    cases h2
    exact ⟨rfl, rfl⟩

/-- An accepted insertion clears the redo history. -/
theorem insert_clears_redo (s s' : Editor) (c : Char)
    (h : step s (.insert c) = some s') : s'.redoStack = [] := by
  simp only [step] at h
  cases h
  rfl

/-- An accepted deletion clears the redo history. -/
theorem delete_clears_redo (s s' : Editor)
    (h : step s .deleteBefore = some s') : s'.redoStack = [] := by
  simp only [step] at h
  split at h
  · cases h
    rfl
  · cases h
