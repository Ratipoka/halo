/-!
  Example 119: Version Control Commits

  A simplified git. Commits are identified by natural numbers 0, 1, 2, ...
  in creation order. Each commit records the list of its parent commits,
  so the commits form a graph. Branches are identified by names and each one
  points to a commit (its tip). HEAD either points to a branch or is detached
  and points directly to a commit.

  Operations: commit (a new commit on top of the current one), create a branch
  at the current commit, check out a branch, check out a commit directly, and
  merge a branch into the current branch (a commit with two parents). Operations
  that are not allowed are rejected and leave the repository unchanged.

  The repository starts with one root commit, commit 0, and a branch 0 pointing
  to it, with HEAD on that branch.

  To be proven:
  * the commit graph is acyclic: each parent of a commit is an earlier commit;
  * every branch points to an existing commit;
  * HEAD always points to an existing branch or an existing commit;
  * commits are never removed: running any operations on any repository keeps
    the existing commits and their parents.
-/

/-- Where HEAD points: to a branch by name, or directly to a commit. -/
inductive Head where
  /-- HEAD points to the branch with this name. -/
  | branch (name : Nat)
  /-- HEAD is detached and points directly to this commit. -/
  | detached (commit : Nat)
  deriving Repr

/-- The state of a repository. -/
structure Repo where
  /-- The number of commits; the commits are 0, 1, ..., size - 1. -/
  size : Nat
  /-- The parent commits of each commit. -/
  parents : Nat → List Nat
  /-- The names of the branches that exist. -/
  branches : List Nat
  /-- The commit that each branch points to. -/
  tip : Nat → Nat
  /-- Where HEAD points. -/
  head : Head

/-- The operations that can be applied to a repository. -/
inductive RepoOp where
  /-- Create a new commit on top of the current commit and move HEAD to it. -/
  | commit
  /-- Create a branch with the given name at the current commit. -/
  | createBranch (name : Nat)
  /-- Make HEAD point to the branch with the given name. -/
  | checkoutBranch (name : Nat)
  /-- Detach HEAD and make it point to the commit with the given identifier. -/
  | checkoutCommit (commit : Nat)
  /-- Create a merge commit with the current commit and the tip of the given branch as parents. -/
  | merge (name : Nat)
  deriving Repr

/-- The repository at the start: one root commit, a branch 0 pointing to it, and HEAD on branch 0. -/
def initRepo : Repo :=
  { size := 1, parents := fun _ => [], branches := [0], tip := fun _ => 0, head := .branch 0 }

/-- The commit that HEAD currently points to. -/
def curCommit (r : Repo) : Nat :=
  match r.head with
  | .branch n => r.tip n
  | .detached c => c

/-- Move the current position (the tip of the current branch, or HEAD itself when detached) to the commit `c`. -/
def moveHead (r : Repo) (c : Nat) : Repo :=
  match r.head with
  | .branch n => { r with tip := fun m => if m = n then c else r.tip m }
  | .detached _ => { r with head := .detached c }

/-- Add a new commit with the given parents on top of the current position, and move the current position to it. -/
def addCommit (r : Repo) (ps : List Nat) : Repo :=
  moveHead
    { r with size := r.size + 1, parents := fun i => if i = r.size then ps else r.parents i }
    r.size

/-- Apply one operation to a repository. Rejected operations leave the repository unchanged. -/
def applyOp (r : Repo) : RepoOp → Repo
  | .commit => addCommit r [curCommit r]
  | .createBranch n =>
    if n ∈ r.branches then r
    else { r with branches := n :: r.branches,
                  tip := fun m => if m = n then curCommit r else r.tip m }
  | .checkoutBranch n =>
    if n ∈ r.branches then { r with head := .branch n } else r
  | .checkoutCommit c =>
    if c < r.size then { r with head := .detached c } else r
  | .merge n =>
    match r.head with
    | .branch _ => if n ∈ r.branches then addCommit r [curCommit r, r.tip n] else r
    | .detached _ => r

/-- Run a list of operations, in order, starting from the initial repository. -/
def runRepo (ops : List RepoOp) : Repo := ops.foldl applyOp initRepo

/-- After any sequence of operations, every parent of every commit is an earlier commit, so the commit graph has no cycle. -/
theorem commit_graph_acyclic (ops : List RepoOp) (i p : Nat)
    (h : p ∈ (runRepo ops).parents i) : p < i := by
  sorry

/-- After any sequence of operations, every branch points to an existing commit. -/
theorem branch_tips_exist (ops : List RepoOp) (n : Nat) (h : n ∈ (runRepo ops).branches) :
    (runRepo ops).tip n < (runRepo ops).size := by
  sorry

/-- After any sequence of operations, HEAD points to a branch that exists, or to a commit that exists. -/
theorem head_points_to_existing (ops : List RepoOp) :
    match (runRepo ops).head with
    | .branch n => n ∈ (runRepo ops).branches
    | .detached c => c < (runRepo ops).size := by
  sorry

/-- Running any operations on any repository never removes a commit or changes the parents of an existing commit. -/
theorem history_is_append_only (s : Repo) (ops : List RepoOp) :
    s.size ≤ (ops.foldl applyOp s).size
      ∧ ∀ i, i < s.size → (ops.foldl applyOp s).parents i = s.parents i := by
  sorry
