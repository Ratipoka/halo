/-!
# Example 116: Online Voting System

An election goes through three phases: `opened` (voters can be registered and
can vote), `closed` (no more registrations or votes) and `counted` (the result
has been computed). The election keeps the registered voter ids, the ids of the
voters who have voted, the number of votes cast (the tally), and the result.
Operations: `register v`, `vote v` (a registered voter who has not voted yet, in
an open election), `close` (open to closed) and `count` (closed to counted, which
records the tally as the result). A rejected operation returns `none`, and
`runOps` keeps the election unchanged in that case.

To be proven: each voter votes at most once; only registered voters can vote,
and only while the election is open; the total number of votes equals the
number of voters who voted; a result is only computed after the election has
been closed and counted; and counting is accepted only for a closed election.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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

/-- No voter appears twice among the voters who voted, in any reachable election. -/
theorem each_voter_votes_once (ops : List Op) : (runOps ops).voted.Nodup := by
  sorry

/-- Every voter who voted is registered, in any reachable election. -/
theorem only_registered_voters_vote (ops : List Op) :
    ∀ v ∈ (runOps ops).voted, v ∈ (runOps ops).registered := by
  sorry

/-- A vote is accepted only in an open election, and only for a registered voter. -/
theorem vote_needs_open_and_registered (e e' : Election) (v : Nat)
    (hs : step e (.vote v) = some e') : e.phase = Phase.opened ∧ v ∈ e.registered := by
  sorry

/-- The total number of votes equals the number of voters who voted, in any reachable election. -/
theorem tally_counts_voters (ops : List Op) :
    (runOps ops).tally = (runOps ops).voted.length := by
  sorry

/-- A result exists only once the election has been counted, in any reachable election. -/
theorem result_only_after_counting (ops : List Op) (n : Nat)
    (h : (runOps ops).result = some n) : (runOps ops).phase = Phase.counted := by
  sorry

/-- Counting is accepted only for a closed election. -/
theorem count_needs_closed (e e' : Election) (hs : step e .count = some e') :
    e.phase = Phase.closed := by
  sorry
