/-!
# Example 108: File System Tree

A simplified file system whose tree of directories and files is stored as a
list of entries, each identified by its full path from the root (the last
component is its name). Operations: `mkdir` and `createFile` (under an existing
directory, the name must be free), `delete` (only an entry with nothing below
it), `move` (an entry and everything below it go under another directory, the
destination must not lie inside the moved entry) and `rename`. A rejected
operation returns `none`; `runOps` folds the operations over the empty file
system, keeping the state when an operation is rejected.

To be proven: in any file system reached by a sequence of operations, names are
unique inside each directory; the parent of every entry is the root or a
directory; moving a directory inside itself is rejected; deleting a directory
that still has entries below it is rejected; and every path returned by listing
a directory is an entry whose parent is the root or a directory.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- A file or a directory. -/
inductive Kind where
  | dir
  | file
  deriving DecidableEq

/-- An entry of the file system, identified by its full path from the root (the last component is its name). -/
structure Entry where
  path : List String
  kind : Kind

/-- The file system: the list of all its entries, the root directory being implicit. -/
structure FS where
  entries : List Entry

/-- Decide whether the first list is a prefix of the second one. -/
def isPrefix : List String → List String → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefix as bs

/-- Re-root an entry: when the entry lies at or below `src`, its path is moved so that
`src` becomes `dst`, and the rest of the path is kept. -/
def relocate (src dst : List String) (e : Entry) : Entry :=
  if isPrefix src e.path then { e with path := dst ++ e.path.drop src.length } else e

/-- Operations on the file system: create a directory or a file in a parent
directory, delete an entry, move an entry under another directory with a name,
and rename an entry. -/
inductive Op where
  | mkdir (parent : List String) (name : String)
  | createFile (parent : List String) (name : String)
  | delete (path : List String)
  | move (src : List String) (name : String) (dst : List String)
  | rename (src : List String) (newName : String)

/-- Move the entry at `src` into the directory `dst`, under the name `name`, carrying
along everything below it. The move is rejected if there is no entry at `src`, if
`dst` is neither the root nor a directory, if `dst` lies inside `src` (a directory
cannot be moved inside itself), or if the name is already taken in `dst`. -/
def moveTo (fs : FS) (src dst : List String) (name : String) : Option FS :=
  if (∃ e ∈ fs.entries, e.path = src) ∧
      (dst = [] ∨ ∃ e ∈ fs.entries, e.kind = Kind.dir ∧ e.path = dst) ∧
      isPrefix src dst = false ∧
      ¬ ∃ e ∈ fs.entries, e.path = dst ++ [name] then
    some { fs with entries := fs.entries.map (relocate src (dst ++ [name])) }
  else none

/-- Apply one operation. The result is `none` when the operation is rejected. -/
def step (fs : FS) : Op → Option FS
  | .mkdir parent name =>
    if (parent = [] ∨ ∃ e ∈ fs.entries, e.kind = Kind.dir ∧ e.path = parent) ∧
        ¬ ∃ e ∈ fs.entries, e.path = parent ++ [name] then
      some { fs with entries := ⟨parent ++ [name], Kind.dir⟩ :: fs.entries }
    else none
  | .createFile parent name =>
    if (parent = [] ∨ ∃ e ∈ fs.entries, e.kind = Kind.dir ∧ e.path = parent) ∧
        ¬ ∃ e ∈ fs.entries, e.path = parent ++ [name] then
      some { fs with entries := ⟨parent ++ [name], Kind.file⟩ :: fs.entries }
    else none
  | .delete path =>
    if (∃ e ∈ fs.entries, e.path = path) ∧
        ¬ ∃ e ∈ fs.entries, isPrefix path e.path = true ∧ e.path ≠ path then
      some { fs with entries := fs.entries.filter (fun e => e.path != path) }
    else none
  | .move src name dst => moveTo fs src dst name
  | .rename src newName => moveTo fs src src.dropLast newName

/-- Apply one operation, leaving the file system unchanged when it is rejected. -/
def applyOp (fs : FS) (op : Op) : FS :=
  (step fs op).getD fs

/-- The file system reached from the empty one by applying the operations in order. -/
def runOps (ops : List Op) : FS :=
  ops.foldl applyOp { entries := [] }

/-- The full paths of the entries lying directly inside the directory at path `dir`. -/
def listDir (fs : FS) (dir : List String) : List (List String) :=
  (fs.entries.filter (fun e => e.path.dropLast == dir)).map Entry.path

/-- Two entries with the same parent directory and the same name are the same entry
in every reachable file system. -/
theorem names_unique_per_directory (ops : List Op) :
    ∀ e ∈ (runOps ops).entries, ∀ f ∈ (runOps ops).entries,
      e.path.dropLast = f.path.dropLast → e.path.getLast? = f.path.getLast? → e = f := by
  sorry

/-- In every reachable file system, the parent directory of each entry is the root
or an existing directory. -/
theorem parents_are_directories (ops : List Op) :
    ∀ e ∈ (runOps ops).entries, e.path.dropLast = [] ∨
      ∃ d ∈ (runOps ops).entries, d.kind = Kind.dir ∧ d.path = e.path.dropLast := by
  sorry

/-- Moving an entry into a directory lying inside it is rejected. -/
theorem move_into_itself_rejected (fs : FS) (src dst : List String) (name : String)
    (h : isPrefix src dst = true) : step fs (.move src name dst) = none := by
  sorry

/-- Deleting a directory that still has entries below it is rejected. -/
theorem delete_nonempty_rejected (fs : FS) (path : List String)
    (h : ∃ e ∈ fs.entries, isPrefix path e.path = true ∧ e.path ≠ path) :
    step fs (.delete path) = none := by
  sorry

/-- Every path returned by a listing names an existing entry whose parent is the
root or an existing directory. -/
theorem listing_resolves (ops : List Op) (dir : List String) :
    ∀ p ∈ listDir (runOps ops) dir,
      (∃ e ∈ (runOps ops).entries, e.path = p) ∧
      (p.dropLast = [] ∨ ∃ d ∈ (runOps ops).entries, d.kind = Kind.dir ∧ d.path = p.dropLast) := by
  sorry
