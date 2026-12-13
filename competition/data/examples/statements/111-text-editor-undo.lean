/-!
# Example 111: Text Editor Undo

A text buffer (a list of characters) with a cursor, the number of characters
before it. Commands: `insert c` (at the cursor), `deleteBefore` (the character
before the cursor), `moveLeft`, `moveRight`, `undo` and `redo`. Every edit saves
the current text and cursor on the undo stack and clears the redo stack; undo
and redo move snapshots between the two stacks. A command that cannot be carried
out (for example deleting at the start of the text, or undoing with nothing to
undo) returns `none`, and `runOps` keeps the editor unchanged in that case.

To be proven: the cursor always lies between 0 and the length of the text; undo
after an insertion or after a deletion gives back the text and cursor from
before the edit; redo after an undo gives back the text and cursor from before
the undo; and an accepted insertion or deletion clears the redo history.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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

/-- The cursor of the editor reached by any sequence of commands lies between 0 and the
length of the text. -/
theorem cursor_in_bounds (ops : List Op) :
    (runOps ops).cursor ≤ (runOps ops).text.length := by
  sorry

/-- Undoing an insertion gives back the text and the cursor from before it. -/
theorem undo_after_insert (s s1 s2 : Editor) (c : Char)
    (h1 : step s (.insert c) = some s1) (h2 : step s1 .undo = some s2) :
    s2.text = s.text ∧ s2.cursor = s.cursor := by
  sorry

/-- Undoing a deletion gives back the text and the cursor from before it. -/
theorem undo_after_delete (s s1 s2 : Editor)
    (h1 : step s .deleteBefore = some s1) (h2 : step s1 .undo = some s2) :
    s2.text = s.text ∧ s2.cursor = s.cursor := by
  sorry

/-- Redoing after an undo gives back the text and the cursor from before the undo. -/
theorem redo_after_undo (s s1 s2 : Editor)
    (h1 : step s .undo = some s1) (h2 : step s1 .redo = some s2) :
    s2.text = s.text ∧ s2.cursor = s.cursor := by
  sorry

/-- An accepted insertion clears the redo history. -/
theorem insert_clears_redo (s s' : Editor) (c : Char)
    (h : step s (.insert c) = some s') : s'.redoStack = [] := by
  sorry

/-- An accepted deletion clears the redo history. -/
theorem delete_clears_redo (s s' : Editor)
    (h : step s .deleteBefore = some s') : s'.redoStack = [] := by
  sorry
