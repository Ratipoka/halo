/-
  Example 116: Online Voting System (proofs)

  Same definitions and theorem statements as the statements file, now with
  complete proofs. The invariant `VInv` says that every voter who voted is
  registered, that nobody appears twice among the voters, that the tally equals
  the number of voters who voted, and that a result exists only once the election
  has been counted. Each operation preserves it, hence so does every sequence.
-/

/-- The phases of an election: accepting registrations and votes, closed, or counted. -/
inductive Phase where
  | opened
  | closed
  | counted
  deriving DecidableEq

/-- The election: its phase, the registered voter ids, the voter ids that have voted, the
number of votes cast, and the result once it has been counted. -/
structure Election where
  phase : Phase
  registered : List Nat
  voted : List Nat
  tally : Nat
  result : Option Nat

/-- Operations: register a voter, record a vote of a voter, close the election, and count
the votes. -/
inductive Op where
  | register (voter : Nat)
  | vote (voter : Nat)
  | close
  | count

/-- The election before any registration, in the open phase. -/
def emptyElection : Election :=
  { phase := .opened, registered := [], voted := [], tally := 0, result := none }

/-- Apply one operation. Registration and voting need the election to be open; a vote needs
a registered voter who has not voted yet. Closing needs an open election; counting needs a
closed one, and then records the tally as the result. -/
def step (e : Election) : Op → Option Election
  | .register v =>
    if e.phase = Phase.opened ∧ v ∉ e.registered then
      some { e with registered := v :: e.registered }
    else none
  | .vote v =>
    if e.phase = Phase.opened ∧ v ∈ e.registered ∧ v ∉ e.voted then
      some { e with voted := v :: e.voted, tally := e.tally + 1 }
    else none
  | .close =>
    if e.phase = Phase.opened then some { e with phase := Phase.closed } else none
  | .count =>
    if e.phase = Phase.closed then
      some { e with phase := Phase.counted, result := some e.tally }
    else none

/-- Apply one operation, leaving the election unchanged when it is rejected. -/
def applyOp (e : Election) (op : Op) : Election :=
  (step e op).getD e

/-- The election reached from the empty one by applying the operations in order. -/
def runOps (ops : List Op) : Election :=
  ops.foldl applyOp emptyElection

/-- Invariant of reachable elections: every voter who voted is registered, nobody votes
twice, the tally is the number of voters who voted, and a result exists only after counting. -/
def VInv (e : Election) : Prop :=
  (∀ v ∈ e.voted, v ∈ e.registered) ∧
  e.voted.Nodup ∧
  e.tally = e.voted.length ∧
  (∀ n, e.result = some n → e.phase = Phase.counted)

/-- The initial election satisfies the invariant. -/
theorem vInv_empty : VInv emptyElection := by
  simp [VInv, emptyElection]

/-- An accepted operation preserves the invariant. -/
theorem vInv_step (e e' : Election) (op : Op) (hI : VInv e) (hs : step e op = some e') :
    VInv e' := by
  obtain ⟨hreg, hnd, htal, hres⟩ := hI
  cases op with
  | register v =>
    simp only [step] at hs
    split at hs
    · cases hs
      refine ⟨fun w hw => List.mem_cons_of_mem _ (hreg w hw), hnd, htal, hres⟩
    · cases hs
  | vote v =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      obtain ⟨hopen, hmem, hnot⟩ := hc
      cases hs
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hmem
        · exact hreg w hw
      · exact List.nodup_cons.2 ⟨hnot, hnd⟩
      · show e.tally + 1 = (v :: e.voted).length
        rw [List.length_cons, htal]
      · intro n hn
        exfalso
        have h1 := hres n hn
        rw [hopen] at h1
        exact Phase.noConfusion h1
    · cases hs
  | close =>
    simp only [step] at hs
    split at hs
    · rename_i hopen
      cases hs
      refine ⟨hreg, hnd, htal, ?_⟩
      intro n hn
      exfalso
      have hn' : e.result = some n := hn
      have h1 := hres n hn'
      rw [hopen] at h1
      exact Phase.noConfusion h1
    · cases hs
  | count =>
    simp only [step] at hs
    split at hs
    · cases hs
      refine ⟨hreg, hnd, htal, ?_⟩
      intro n _
      rfl
    · cases hs

/-- Applying one operation preserves the invariant, whether or not it is accepted. -/
theorem vInv_applyOp (e : Election) (op : Op) (hI : VInv e) : VInv (applyOp e op) := by
  unfold applyOp
  cases hs : step e op with
  | none => simpa using hI
  | some e' =>
    simp only [Option.getD_some]
    exact vInv_step e e' op hI hs

/-- Any sequence of operations ends in an election satisfying the invariant. -/
theorem vInv_foldl (ops : List Op) (e : Election) (hI : VInv e) :
    VInv (ops.foldl applyOp e) := by
  induction ops generalizing e with
  | nil => exact hI
  | cons op ops ih => exact ih _ (vInv_applyOp e op hI)

/-- No voter appears twice among the voters who voted, in any reachable election. -/
theorem each_voter_votes_once (ops : List Op) : (runOps ops).voted.Nodup :=
  (vInv_foldl ops emptyElection vInv_empty).2.1

/-- Every voter who voted is registered, in any reachable election. -/
theorem only_registered_voters_vote (ops : List Op) :
    ∀ v ∈ (runOps ops).voted, v ∈ (runOps ops).registered :=
  (vInv_foldl ops emptyElection vInv_empty).1

/-- A vote is accepted only in an open election, and only for a registered voter. -/
theorem vote_needs_open_and_registered (e e' : Election) (v : Nat)
    (hs : step e (.vote v) = some e') : e.phase = Phase.opened ∧ v ∈ e.registered := by
  simp only [step] at hs
  split at hs
  · rename_i hc
    exact ⟨hc.1, hc.2.1⟩
  · cases hs

/-- The total number of votes equals the number of voters who voted, in any reachable election. -/
theorem tally_counts_voters (ops : List Op) :
    (runOps ops).tally = (runOps ops).voted.length :=
  (vInv_foldl ops emptyElection vInv_empty).2.2.1

/-- A result exists only once the election has been counted, in any reachable election. -/
theorem result_only_after_counting (ops : List Op) (n : Nat)
    (h : (runOps ops).result = some n) : (runOps ops).phase = Phase.counted :=
  (vInv_foldl ops emptyElection vInv_empty).2.2.2 n h

/-- Counting is accepted only for a closed election. -/
theorem count_needs_closed (e e' : Election) (hs : step e .count = some e') :
    e.phase = Phase.closed := by
  simp only [step] at hs
  split at hs
  · rename_i hc
    exact hc
  · cases hs
