/-!
  Example 123: Two-Phase Commit Protocol

  A coordinator and a fixed set of participants agree on committing or aborting
  one distributed transaction. Participants are identified by 0, 1, 2, ... and
  vote yes or no. A participant that votes yes is prepared; a participant that
  votes no aborts on its own. The coordinator decides to commit only when every
  participant has voted yes, and decides to abort when some participant has
  voted no or when it times out. Decisions are then delivered to participants,
  which commit a prepared participant or abort a participant that has not
  committed yet. Each vote and each delivery is one event (message) of the
  protocol. Events that are not allowed are rejected and leave the state unchanged.

  To be proven:
  * agreement: no participant commits while another participant aborts;
  * validity: the coordinator commits only if every participant voted yes;
  * a participant decision (committed or aborted) never changes once taken;
  * the coordinator decision never changes once taken.
-/

/-- The number of participants; they are identified by 0, 1, ..., numParticipants - 1. -/
def numParticipants : Nat := 3

/-- The local state of a participant. -/
inductive PState where
  /-- The participant has not voted yet. -/
  | working
  /-- The participant voted yes and waits for the decision. -/
  | prepared
  /-- The transaction was committed at this participant. -/
  | committed
  /-- The transaction was aborted at this participant. -/
  | aborted
  deriving DecidableEq, Repr

/-- The decision state of the coordinator. -/
inductive CState where
  /-- The coordinator is still collecting votes. -/
  | running
  /-- The coordinator decided to commit. -/
  | decidedCommit
  /-- The coordinator decided to abort. -/
  | decidedAbort
  deriving DecidableEq, Repr

/-- The events of the protocol: a participant votes yes or no, the coordinator decides, the coordinator times out, or a decision is delivered to a participant. -/
inductive TpcOp where
  /-- Participant `p` votes yes. -/
  | voteYes (p : Nat)
  /-- Participant `p` votes no and aborts. -/
  | voteNo (p : Nat)
  /-- The coordinator looks at the votes it has received and decides if it can. -/
  | coordDecide
  /-- The coordinator gives up waiting and aborts. -/
  | coordTimeout
  /-- The coordinator's decision is delivered to participant `p`. -/
  | deliver (p : Nat)
  deriving Repr

/-- The state of the protocol: the coordinator decision, the votes the coordinator has received, and the local state of each participant. -/
structure Tpc where
  /-- The decision state of the coordinator. -/
  coord : CState
  /-- The vote received from each participant, if any (true for yes, false for no). -/
  votes : Nat → Option Bool
  /-- The local state of each participant. -/
  pstate : Nat → PState

/-- The protocol before any event: the coordinator is running, no votes, all participants working. -/
def initTpc : Tpc :=
  { coord := .running, votes := fun _ => none, pstate := fun _ => .working }

/-- Replace the value of a function at position `p`. -/
def setPState (f : Nat → PState) (p : Nat) (v : PState) : Nat → PState :=
  fun i => if i = p then v else f i

/-- Replace the vote recorded for participant `p`. -/
def setVote (f : Nat → Option Bool) (p : Nat) (v : Option Bool) : Nat → Option Bool :=
  fun i => if i = p then v else f i

/-- Whether the coordinator has received a yes vote from every participant. -/
def allVotedYes (s : Tpc) : Bool :=
  (List.range numParticipants).all fun p => decide (s.votes p = some true)

/-- Whether the coordinator has received a no vote from some participant. -/
def anyVotedNo (s : Tpc) : Bool :=
  (List.range numParticipants).any fun p => decide (s.votes p = some false)

/-- Apply one event to the protocol state. Events that are not allowed are rejected and leave the state unchanged. -/
def applyOp (s : Tpc) : TpcOp → Tpc
  | .voteYes p =>
    if p < numParticipants ∧ s.coord = .running ∧ s.pstate p = .working then
      { s with pstate := setPState s.pstate p .prepared, votes := setVote s.votes p (some true) }
    else s
  | .voteNo p =>
    if p < numParticipants ∧ s.coord = .running ∧ s.pstate p = .working then
      { s with pstate := setPState s.pstate p .aborted, votes := setVote s.votes p (some false) }
    else s
  | .coordDecide =>
    if s.coord = .running then
      if allVotedYes s = true then { s with coord := .decidedCommit }
      else if anyVotedNo s = true then { s with coord := .decidedAbort }
      else s
    else s
  | .coordTimeout =>
    if s.coord = .running then { s with coord := .decidedAbort } else s
  | .deliver p =>
    if p < numParticipants ∧ s.coord = .decidedCommit ∧ s.pstate p = .prepared then
      { s with pstate := setPState s.pstate p .committed }
    else if p < numParticipants ∧ s.coord = .decidedAbort ∧
        (s.pstate p = .working ∨ s.pstate p = .prepared) then
      { s with pstate := setPState s.pstate p .aborted }
    else s

/-- Run a list of events, in order, starting from the initial protocol state. -/
def runTpc (ops : List TpcOp) : Tpc := ops.foldl applyOp initTpc

/-- Helper: replacing the value at `p` leaves the value at any other position unchanged. -/
theorem setPState_self (f : Nat → PState) (p : Nat) (v : PState) : setPState f p v p = v := by
  simp [setPState]

/-- Helper: replacing the value at `p` leaves the value at any other position unchanged. -/
theorem setPState_ne (f : Nat → PState) (p : Nat) (v : PState) (i : Nat) (h : i ≠ p) :
    setPState f p v i = f i := by
  simp [setPState, h]

/-- Helper: replacing the vote of `p` sets it. -/
theorem setVote_self (f : Nat → Option Bool) (p : Nat) (v : Option Bool) : setVote f p v p = v := by
  simp [setVote]

/-- Helper: replacing the vote of `p` leaves the other votes unchanged. -/
theorem setVote_ne (f : Nat → Option Bool) (p : Nat) (v : Option Bool) (i : Nat) (h : i ≠ p) :
    setVote f p v i = f i := by
  simp [setVote, h]

/-- Helper: if every vote is yes, then the vote of each participant is yes. -/
theorem allVotedYes_spec (s : Tpc) (h : allVotedYes s = true) (p : Nat) (hp : p < numParticipants) :
    s.votes p = some true := by
  unfold allVotedYes at h
  have hm := List.all_eq_true.mp h p (List.mem_range.mpr hp)
  exact of_decide_eq_true hm

/-- Helper: a participant that is in a state other than working or prepared keeps it when another participant changes. -/
theorem setPState_keeps_terminal (f : Nat → PState) (q : Nat) (v : PState) (p : Nat)
    (hp : f p = .committed ∨ f p = .aborted) (hq : f q = .working ∨ f q = .prepared) :
    setPState f q v p = f p := by
  by_cases e : p = q
  · rw [e] at hp
    rcases hp with h | h <;> rw [h] at hq <;> rcases hq with h' | h' <;> cases h'
  · exact setPState_ne f q v p e

/-- Helper invariant: a committed participant implies a coordinator commit; a coordinator commit implies every vote is yes; an aborted participant has voted no or the coordinator aborted. -/
def TpcInv (s : Tpc) : Prop :=
  (∀ p, s.pstate p = .committed → s.coord = .decidedCommit) ∧
  (s.coord = .decidedCommit → ∀ p, p < numParticipants → s.votes p = some true) ∧
  (∀ p, s.pstate p = .aborted → s.votes p = some false ∨ s.coord = .decidedAbort)

/-- Helper: the initial state satisfies the invariant. -/
theorem init_inv : TpcInv initTpc := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp [initTpc] at hp
  · intro hc
    simp [initTpc] at hc
  · intro p hp
    simp [initTpc] at hp

/-- Helper: while the coordinator is running, committing a single participant is impossible. -/
theorem no_commit_while_running (s : Tpc) (hI : TpcInv s) (hr : s.coord = .running) (p : Nat) :
    s.pstate p ≠ .committed := by
  intro h
  have h1 := hI.1 p h
  rw [hr] at h1
  cases h1

/-- Helper: the coordinator decides to abort while running; the invariant is kept. -/
theorem coord_abort_inv (s : Tpc) (hI : TpcInv s) (hr : s.coord = .running) :
    TpcInv { s with coord := .decidedAbort } := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    exact absurd hq (no_commit_while_running s hI hr q)
  · intro hc
    have h1 : CState.decidedAbort = .decidedCommit := hc
    cases h1
  · intro q hq
    exact Or.inr rfl

/-- Helper: the coordinator decides to commit while running with all yes votes; the invariant is kept. -/
theorem coord_commit_inv (s : Tpc) (hI : TpcInv s) (hr : s.coord = .running)
    (hall : allVotedYes s = true) : TpcInv { s with coord := .decidedCommit } := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    exact absurd hq (no_commit_while_running s hI hr q)
  · intro _ q hq
    exact allVotedYes_spec s hall q hq
  · intro q hq
    have h2 : s.pstate q = .aborted := hq
    rcases hI.2.2 q h2 with h | h
    · exact Or.inl h
    · rw [hr] at h
      cases h

/-- Helper: a participant that is prepared or working commits when the coordinator has committed. -/
theorem commit_participant_inv (s : Tpc) (hI : TpcInv s) (hc : s.coord = .decidedCommit)
    (p : Nat) : TpcInv { s with pstate := setPState s.pstate p .committed } := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _
    exact hc
  · intro _ q hq
    exact hI.2.1 hc q hq
  · intro q hq
    have hq2 : setPState s.pstate p .committed q = .aborted := hq
    by_cases e : q = p
    · rw [e, setPState_self] at hq2
      cases hq2
    · rw [setPState_ne _ _ _ _ e] at hq2
      rcases hI.2.2 q hq2 with h | h
      · exact Or.inl h
      · rw [hc] at h
        cases h

/-- Helper: a participant aborts when the coordinator has aborted. -/
theorem abort_participant_inv (s : Tpc) (hI : TpcInv s) (hc : s.coord = .decidedAbort)
    (p : Nat) : TpcInv { s with pstate := setPState s.pstate p .aborted } := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have hq2 : setPState s.pstate p .aborted q = .committed := hq
    by_cases e : q = p
    · rw [e, setPState_self] at hq2
      cases hq2
    · rw [setPState_ne _ _ _ _ e] at hq2
      have h1 := hI.1 q hq2
      rw [hc] at h1
      cases h1
  · intro h
    have h1 : s.coord = .decidedCommit := h
    rw [hc] at h1
    cases h1
  · intro q hq
    exact Or.inr hc

/-- Helper: one event preserves the invariant. -/
theorem applyOp_inv (s : Tpc) (op : TpcOp) (hI : TpcInv s) : TpcInv (applyOp s op) := by
  cases op with
  | voteYes p =>
    simp only [applyOp]
    split
    · rename_i hg
      obtain ⟨_, hr, _⟩ := hg
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        have hq2 : setPState s.pstate p .prepared q = .committed := hq
        by_cases e : q = p
        · rw [e, setPState_self] at hq2
          cases hq2
        · rw [setPState_ne _ _ _ _ e] at hq2
          exact absurd hq2 (no_commit_while_running s hI hr q)
      · intro hc
        have h1 : s.coord = .decidedCommit := hc
        rw [hr] at h1
        cases h1
      · intro q hq
        have hq2 : setPState s.pstate p .prepared q = .aborted := hq
        by_cases e : q = p
        · rw [e, setPState_self] at hq2
          cases hq2
        · rw [setPState_ne _ _ _ _ e] at hq2
          rcases hI.2.2 q hq2 with h | h
          · exact Or.inl (by
              show setVote s.votes p (some true) q = some false
              rw [setVote_ne _ _ _ _ e]
              exact h)
          · rw [hr] at h
            cases h
    · exact hI
  | voteNo p =>
    simp only [applyOp]
    split
    · rename_i hg
      obtain ⟨_, hr, _⟩ := hg
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        have hq2 : setPState s.pstate p .aborted q = .committed := hq
        by_cases e : q = p
        · rw [e, setPState_self] at hq2
          cases hq2
        · rw [setPState_ne _ _ _ _ e] at hq2
          exact absurd hq2 (no_commit_while_running s hI hr q)
      · intro hc
        have h1 : s.coord = .decidedCommit := hc
        rw [hr] at h1
        cases h1
      · intro q hq
        have hq2 : setPState s.pstate p .aborted q = .aborted := hq
        by_cases e : q = p
        · left
          show setVote s.votes p (some false) q = some false
          rw [e, setVote_self]
        · rw [setPState_ne _ _ _ _ e] at hq2
          rcases hI.2.2 q hq2 with h | h
          · left
            show setVote s.votes p (some false) q = some false
            rw [setVote_ne _ _ _ _ e]
            exact h
          · rw [hr] at h
            cases h
    · exact hI
  | coordDecide =>
    simp only [applyOp]
    split
    · rename_i hr
      split
      · rename_i hall
        exact coord_commit_inv s hI hr hall
      · split
        · exact coord_abort_inv s hI hr
        · exact hI
    · exact hI
  | coordTimeout =>
    simp only [applyOp]
    split
    · rename_i hr
      exact coord_abort_inv s hI hr
    · exact hI
  | deliver p =>
    simp only [applyOp]
    split
    · rename_i hg
      exact commit_participant_inv s hI hg.2.1 p
    · split
      · rename_i hg
        exact abort_participant_inv s hI hg.2.1 p
      · exact hI

/-- Helper: every run keeps the invariant. -/
theorem foldl_inv (ops : List TpcOp) (s : Tpc) (hI : TpcInv s) :
    TpcInv (ops.foldl applyOp s) := by
  induction ops generalizing s with
  | nil => exact hI
  | cons op ops ih => exact ih _ (applyOp_inv s op hI)

/-- Helper: a participant that has committed or aborted keeps its state after one event. -/
theorem applyOp_terminal (s : Tpc) (op : TpcOp) (p : Nat)
    (h : s.pstate p = .committed ∨ s.pstate p = .aborted) :
    (applyOp s op).pstate p = s.pstate p := by
  cases op with
  | voteYes q =>
    simp only [applyOp]
    split
    · rename_i hg
      exact setPState_keeps_terminal _ q _ p h (Or.inl hg.2.2)
    · rfl
  | voteNo q =>
    simp only [applyOp]
    split
    · rename_i hg
      exact setPState_keeps_terminal _ q _ p h (Or.inl hg.2.2)
    · rfl
  | coordDecide =>
    simp only [applyOp]
    split <;> (try split) <;> (try split) <;> rfl
  | coordTimeout =>
    simp only [applyOp]
    split <;> rfl
  | deliver q =>
    simp only [applyOp]
    split
    · rename_i hg
      exact setPState_keeps_terminal _ q _ p h (Or.inr hg.2.2)
    · split
      · rename_i hg
        exact setPState_keeps_terminal _ q _ p h hg.2.2
      · rfl

/-- Helper: a run never changes a participant that has committed or aborted. -/
theorem foldl_terminal (ops : List TpcOp) (s : Tpc) (p : Nat)
    (h : s.pstate p = .committed ∨ s.pstate p = .aborted) :
    (ops.foldl applyOp s).pstate p = s.pstate p := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldl]
    have h' : (applyOp s op).pstate p = .committed ∨ (applyOp s op).pstate p = .aborted := by
      rw [applyOp_terminal s op p h]
      exact h
    rw [ih (applyOp s op) h', applyOp_terminal s op p h]

/-- Helper: one event never changes a coordinator decision. -/
theorem applyOp_coord_final (s : Tpc) (op : TpcOp) (h : s.coord ≠ .running) :
    (applyOp s op).coord = s.coord := by
  cases op with
  | voteYes q =>
    simp only [applyOp]
    split <;> rfl
  | voteNo q =>
    simp only [applyOp]
    split <;> rfl
  | coordDecide =>
    simp only [applyOp]
    split
    · rename_i hr
      exact absurd hr h
    · rfl
  | coordTimeout =>
    simp only [applyOp]
    split
    · rename_i hr
      exact absurd hr h
    · rfl
  | deliver q =>
    simp only [applyOp]
    split <;> (try split) <;> rfl

/-- Helper: a run never changes a coordinator decision. -/
theorem foldl_coord_final (ops : List TpcOp) (s : Tpc) (h : s.coord ≠ .running) :
    (ops.foldl applyOp s).coord = s.coord := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldl]
    have h' : (applyOp s op).coord ≠ .running := by
      rw [applyOp_coord_final s op h]
      exact h
    rw [ih (applyOp s op) h', applyOp_coord_final s op h]

/-- After any sequence of events, no participant has committed while another participant has aborted. -/
theorem agreement (ops : List TpcOp) (p q : Nat)
    (hq : q < numParticipants) (h : (runTpc ops).pstate p = .committed) :
    (runTpc ops).pstate q ≠ .aborted := by
  have hI : TpcInv (runTpc ops) := foldl_inv ops initTpc init_inv
  intro hab
  have hc := hI.1 p h
  have hv := hI.2.1 hc q hq
  rcases hI.2.2 q hab with h3 | h3
  · rw [hv] at h3
    cases h3
  · rw [hc] at h3
    cases h3

/-- After any sequence of events, if the coordinator decided to commit then every participant had voted yes. -/
theorem commit_only_if_all_yes (ops : List TpcOp) :
    (runTpc ops).coord = .decidedCommit →
      ∀ p, p < numParticipants → (runTpc ops).votes p = some true := by
  exact (foldl_inv ops initTpc init_inv).2.1

/-- Once a participant has committed, no later sequence of events changes that. -/
theorem committed_is_final (s : Tpc) (ops : List TpcOp) (p : Nat)
    (h : s.pstate p = .committed) :
    (ops.foldl applyOp s).pstate p = .committed := by
  exact foldl_terminal ops s p (Or.inl h) ▸ h

/-- Once a participant has aborted, no later sequence of events changes that. -/
theorem aborted_is_final (s : Tpc) (ops : List TpcOp) (p : Nat)
    (h : s.pstate p = .aborted) :
    (ops.foldl applyOp s).pstate p = .aborted := by
  exact foldl_terminal ops s p (Or.inr h) ▸ h

/-- Once the coordinator has decided, no later sequence of events changes its decision. -/
theorem coordinator_decision_is_final (s : Tpc) (ops : List TpcOp)
    (h : s.coord ≠ .running) :
    (ops.foldl applyOp s).coord = s.coord := by
  exact foldl_coord_final ops s h
