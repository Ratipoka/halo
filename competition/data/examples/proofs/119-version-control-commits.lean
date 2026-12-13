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

/-- Helper invariant: branch tips are existing commits, HEAD points to an existing branch or commit, and every parent of a commit is an earlier commit. -/
def RepoInv (r : Repo) : Prop :=
  (∀ n, n ∈ r.branches → r.tip n < r.size) ∧
  (∀ n, r.head = .branch n → n ∈ r.branches) ∧
  (∀ c, r.head = .detached c → c < r.size) ∧
  (∀ i p, p ∈ r.parents i → p < i)

/-- Helper: the initial repository satisfies the invariant. -/
theorem init_inv : RepoInv initRepo := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    simp [initRepo] at hn
    subst hn
    simp [initRepo]
  · intro n hn
    have e : (0 : Nat) = n := Head.branch.inj hn
    subst e
    simp [initRepo]
  · intro c hc
    simp [initRepo] at hc
  · intro i p hp
    simp [initRepo] at hp

/-- Helper: the commit that HEAD points to exists. -/
theorem cur_lt (r : Repo) (h : RepoInv r) : curCommit r < r.size := by
  obtain ⟨b1, b2, b3, _⟩ := h
  unfold curCommit
  cases hh : r.head with
  | branch n => exact b1 n (b2 n hh)
  | detached c => exact b3 c hh

/-- Helper: moving the current position keeps the parents. -/
theorem moveHead_parents (r : Repo) (c : Nat) : (moveHead r c).parents = r.parents := by
  unfold moveHead
  split <;> rfl

/-- Helper: moving the current position keeps the number of commits. -/
theorem moveHead_size (r : Repo) (c : Nat) : (moveHead r c).size = r.size := by
  unfold moveHead
  split <;> rfl

/-- Helper: moving the current position to an existing commit keeps the invariant. -/
theorem moveHead_inv (r : Repo) (c : Nat) (hc : c < r.size) (h : RepoInv r) :
    RepoInv (moveHead r c) := by
  obtain ⟨b1, b2, b3, b4⟩ := h
  unfold moveHead
  split
  · rename_i n hh
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm
      show (if m = n then c else r.tip m) < r.size
      split
      · exact hc
      · exact b1 m hm
    · intro m hm
      exact b2 m hm
    · intro c' hc'
      have e : Head.branch n = Head.detached c' := by
        rw [← hh]
        exact hc'
      cases e
    · intro i p hp
      exact b4 i p hp
  · rename_i d hh
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm
      exact b1 m hm
    · intro m hm
      have e : Head.detached c = Head.branch m := hm
      cases e
    · intro c' hc'
      have e : c = c' := Head.detached.inj hc'
      rw [← e]
      exact hc
    · intro i p hp
      exact b4 i p hp

/-- Helper: the number of commits grows by one when a commit is added. -/
theorem addCommit_size (r : Repo) (ps : List Nat) : (addCommit r ps).size = r.size + 1 := by
  unfold addCommit
  rw [moveHead_size]

/-- Helper: adding a commit keeps the parents of all earlier commits. -/
theorem addCommit_parents (r : Repo) (ps : List Nat) (i : Nat) (h : i < r.size) :
    (addCommit r ps).parents i = r.parents i := by
  unfold addCommit
  rw [moveHead_parents]
  have hne : i ≠ r.size := by omega
  simp [hne]

/-- Helper: adding a commit with existing parents keeps the invariant. -/
theorem addCommit_inv (r : Repo) (ps : List Nat) (hps : ∀ p, p ∈ ps → p < r.size)
    (h : RepoInv r) : RepoInv (addCommit r ps) := by
  obtain ⟨b1, b2, b3, b4⟩ := h
  have h1 : RepoInv { r with size := r.size + 1,
                             parents := fun i => if i = r.size then ps else r.parents i } := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn
      have := b1 n hn
      show r.tip n < r.size + 1
      omega
    · intro n hn
      exact b2 n hn
    · intro c hc
      have := b3 c hc
      show c < r.size + 1
      omega
    · intro i p hp
      have hp' : p ∈ (if i = r.size then ps else r.parents i) := hp
      split at hp'
      · rename_i hi
        have := hps p hp'
        omega
      · have := b4 i p hp'
        exact this
  unfold addCommit
  exact moveHead_inv _ _ (by show r.size < r.size + 1; omega) h1

/-- Helper: one operation keeps the invariant. -/
theorem applyOp_inv (r : Repo) (op : RepoOp) (h : RepoInv r) : RepoInv (applyOp r op) := by
  obtain ⟨b1, b2, b3, b4⟩ := h
  cases op with
  | commit =>
    simp only [applyOp]
    exact addCommit_inv r [curCommit r] (fun p hp => by
      rw [List.mem_singleton] at hp
      rw [hp]
      exact cur_lt r ⟨b1, b2, b3, b4⟩) ⟨b1, b2, b3, b4⟩
  | createBranch n =>
    simp only [applyOp]
    split
    · exact ⟨b1, b2, b3, b4⟩
    · rename_i hn
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m hm
        have hm2 : m = n ∨ m ∈ r.branches := List.mem_cons.mp hm
        show (if m = n then curCommit r else r.tip m) < r.size
        rcases hm2 with hm2 | hm2
        · simp only [hm2, ↓reduceIte]
          exact cur_lt r ⟨b1, b2, b3, b4⟩
        · have hne : m ≠ n := fun e => hn (e ▸ hm2)
          simp only [hne, ↓reduceIte]
          exact b1 m hm2
      · intro m hm
        exact List.mem_cons_of_mem _ (b2 m hm)
      · intro c hc
        exact b3 c hc
      · intro i p hp
        exact b4 i p hp
  | checkoutBranch n =>
    simp only [applyOp]
    split
    · rename_i hn
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m hm
        exact b1 m hm
      · intro m hm
        have e : n = m := Head.branch.inj hm
        rw [← e]
        exact hn
      · intro c hc
        have e : Head.branch n = Head.detached c := hc
        cases e
      · intro i p hp
        exact b4 i p hp
    · exact ⟨b1, b2, b3, b4⟩
  | checkoutCommit c =>
    simp only [applyOp]
    split
    · rename_i hc
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m hm
        exact b1 m hm
      · intro m hm
        have e : Head.detached c = Head.branch m := hm
        cases e
      · intro c' hc'
        have e : c = c' := Head.detached.inj hc'
        rw [← e]
        exact hc
      · intro i p hp
        exact b4 i p hp
    · exact ⟨b1, b2, b3, b4⟩
  | merge n =>
    simp only [applyOp]
    split
    · split
      · rename_i _ hmem
        apply addCommit_inv r [curCommit r, r.tip n]
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact cur_lt r ⟨b1, b2, b3, b4⟩
          · exact b1 n hmem
        · exact ⟨b1, b2, b3, b4⟩
      · exact ⟨b1, b2, b3, b4⟩
    · exact ⟨b1, b2, b3, b4⟩

/-- Helper: a run keeps the invariant. -/
theorem foldl_inv (ops : List RepoOp) (r : Repo) (h : RepoInv r) :
    RepoInv (ops.foldl applyOp r) := by
  induction ops generalizing r with
  | nil => exact h
  | cons op ops ih => exact ih _ (applyOp_inv r op h)

/-- Helper: one operation never removes commits. -/
theorem applyOp_size (r : Repo) (op : RepoOp) : r.size ≤ (applyOp r op).size := by
  cases op with
  | commit =>
    simp only [applyOp, addCommit_size]
    omega
  | createBranch n =>
    simp only [applyOp]
    split
    · exact Nat.le_refl _
    · exact Nat.le_refl _
  | checkoutBranch n =>
    simp only [applyOp]
    split <;> exact Nat.le_refl _
  | checkoutCommit c =>
    simp only [applyOp]
    split <;> exact Nat.le_refl _
  | merge n =>
    simp only [applyOp]
    split
    · split
      · simp only [addCommit_size]
        omega
      · exact Nat.le_refl _
    · exact Nat.le_refl _

/-- Helper: one operation keeps the parents of all existing commits. -/
theorem applyOp_parents (r : Repo) (op : RepoOp) (i : Nat) (h : i < r.size) :
    (applyOp r op).parents i = r.parents i := by
  cases op with
  | commit =>
    simp only [applyOp]
    exact addCommit_parents r _ i h
  | createBranch n =>
    simp only [applyOp]
    split <;> rfl
  | checkoutBranch n =>
    simp only [applyOp]
    split <;> rfl
  | checkoutCommit c =>
    simp only [applyOp]
    split <;> rfl
  | merge n =>
    simp only [applyOp]
    split
    · split
      · exact addCommit_parents r _ i h
      · rfl
    · rfl

/-- Helper: a run never removes commits. -/
theorem foldl_size (ops : List RepoOp) (s : Repo) : s.size ≤ (ops.foldl applyOp s).size := by
  induction ops generalizing s with
  | nil => exact Nat.le_refl _
  | cons op ops ih => exact Nat.le_trans (applyOp_size s op) (ih _)

/-- Helper: a run keeps the parents of all existing commits. -/
theorem foldl_parents (ops : List RepoOp) (s : Repo) (i : Nat) (h : i < s.size) :
    (ops.foldl applyOp s).parents i = s.parents i := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldl]
    rw [ih (applyOp s op) (Nat.lt_of_lt_of_le h (applyOp_size s op)), applyOp_parents s op i h]

/-- After any sequence of operations, every parent of every commit is an earlier commit, so the commit graph has no cycle. -/
theorem commit_graph_acyclic (ops : List RepoOp) (i p : Nat)
    (h : p ∈ (runRepo ops).parents i) : p < i := by
  have hinv : RepoInv (runRepo ops) := foldl_inv ops initRepo init_inv
  exact hinv.2.2.2 i p h

/-- After any sequence of operations, every branch points to an existing commit. -/
theorem branch_tips_exist (ops : List RepoOp) (n : Nat) (h : n ∈ (runRepo ops).branches) :
    (runRepo ops).tip n < (runRepo ops).size := by
  exact (foldl_inv ops initRepo init_inv).1 n h

/-- After any sequence of operations, HEAD points to a branch that exists, or to a commit that exists. -/
theorem head_points_to_existing (ops : List RepoOp) :
    match (runRepo ops).head with
    | .branch n => n ∈ (runRepo ops).branches
    | .detached c => c < (runRepo ops).size := by
  have hinv : RepoInv (runRepo ops) := foldl_inv ops initRepo init_inv
  unfold runRepo at *
  cases hh : (ops.foldl applyOp initRepo).head with
  | branch n => exact hinv.2.1 n hh
  | detached c => exact hinv.2.2.1 c hh

/-- Running any operations on any repository never removes a commit or changes the parents of an existing commit. -/
theorem history_is_append_only (s : Repo) (ops : List RepoOp) :
    s.size ≤ (ops.foldl applyOp s).size
      ∧ ∀ i, i < s.size → (ops.foldl applyOp s).parents i = s.parents i := by
  exact ⟨foldl_size ops s, fun i hi => foldl_parents ops s i hi⟩
