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

/-- After any sequence of events, no participant has committed while another participant has aborted. -/
theorem agreement (ops : List TpcOp) (p q : Nat)
    (hq : q < numParticipants) (h : (runTpc ops).pstate p = .committed) :
    (runTpc ops).pstate q ≠ .aborted := by
  sorry

/-- After any sequence of events, if the coordinator decided to commit then every participant had voted yes. -/
theorem commit_only_if_all_yes (ops : List TpcOp) :
    (runTpc ops).coord = .decidedCommit →
      ∀ p, p < numParticipants → (runTpc ops).votes p = some true := by
  sorry

/-- Once a participant has committed, no later sequence of events changes that. -/
theorem committed_is_final (s : Tpc) (ops : List TpcOp) (p : Nat)
    (h : s.pstate p = .committed) :
    (ops.foldl applyOp s).pstate p = .committed := by
  sorry

/-- Once a participant has aborted, no later sequence of events changes that. -/
theorem aborted_is_final (s : Tpc) (ops : List TpcOp) (p : Nat)
    (h : s.pstate p = .aborted) :
    (ops.foldl applyOp s).pstate p = .aborted := by
  sorry

/-- Once the coordinator has decided, no later sequence of events changes its decision. -/
theorem coordinator_decision_is_final (s : Tpc) (ops : List TpcOp)
    (h : s.coord ≠ .running) :
    (ops.foldl applyOp s).coord = s.coord := by
  sorry
