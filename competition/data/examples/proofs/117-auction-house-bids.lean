/-!
  Example 117: Auction House Bids

  An auction for a single item with a reserve price. Bidders place bids, and a
  bid is accepted only if it is strictly higher than the current highest bid.
  Once the auction is closed, no bid is accepted. Closing the auction assigns the
  item to the highest bidder, but only when the highest bid reaches the reserve
  price; otherwise there is no winner. Rejected operations leave the auction
  unchanged.

  To be proven:
  * a single operation never lowers the highest bid, and neither does any
    sequence of operations;
  * a bid that is not higher than the current highest bid is rejected;
  * once the auction is closed, no further bid is accepted;
  * the winner, if there is one, has bid at least the reserve price.
-/

/-- The operations on an auction: a user places a bid, or the seller closes the auction. -/
inductive AuctionOp where
  /-- A user places a bid of the given amount. -/
  | bid (user : Nat) (amount : Nat)
  /-- The seller closes the auction. -/
  | close
  deriving Repr

/-- The state of an auction for one item. -/
structure Auction where
  /-- The minimum price at which the item may be sold. -/
  reserve : Nat
  /-- The amount of the highest bid so far, 0 if nobody has bid. -/
  highestBid : Nat
  /-- The user who placed the highest bid, if any. -/
  highestBidder : Option Nat
  /-- Whether the auction has been closed. -/
  ended : Bool
  /-- The user the item is assigned to when the auction closed, if any. -/
  winner : Option Nat
  deriving Repr

/-- The auction before any bid, with the given reserve price. -/
def initAuction (reserve : Nat) : Auction :=
  { reserve := reserve, highestBid := 0, highestBidder := none, ended := false, winner := none }

/-- Apply one operation to an auction. Rejected operations leave the auction unchanged. -/
def applyOp (a : Auction) : AuctionOp → Auction
  | .bid user amount =>
    if a.ended = true ∨ amount ≤ a.highestBid then a
    else { a with highestBid := amount, highestBidder := some user }
  | .close =>
    if a.ended = true then a
    else
      { a with ended := true,
                winner := if a.reserve ≤ a.highestBid then a.highestBidder else none }

/-- Run a list of operations, in order, on an auction with the given reserve price. -/
def runAuction (reserve : Nat) (ops : List AuctionOp) : Auction :=
  ops.foldl applyOp (initAuction reserve)

/-- Helper: one operation never lowers the highest bid. -/
theorem applyOp_highest_mono (a : Auction) (op : AuctionOp) :
    a.highestBid ≤ (applyOp a op).highestBid := by
  cases op with
  | bid user amount =>
    simp only [applyOp]
    split
    · exact Nat.le_refl _
    · rename_i hc
      simp only [not_or] at hc
      show a.highestBid ≤ amount
      omega
  | close =>
    simp only [applyOp]
    split <;> exact Nat.le_refl _

/-- Helper: a run never lowers the highest bid. -/
theorem foldl_highest_mono (ops : List AuctionOp) (a : Auction) :
    a.highestBid ≤ (ops.foldl applyOp a).highestBid := by
  induction ops generalizing a with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
    simp only [List.foldl]
    exact Nat.le_trans (applyOp_highest_mono a op) (ih _)

/-- Helper: the reserve price never changes. -/
theorem applyOp_reserve (a : Auction) (op : AuctionOp) : (applyOp a op).reserve = a.reserve := by
  cases op with
  | bid user amount =>
    simp only [applyOp]
    split <;> rfl
  | close =>
    simp only [applyOp]
    split <;> rfl

/-- Helper: a run keeps the reserve price. -/
theorem foldl_reserve (ops : List AuctionOp) (a : Auction) :
    (ops.foldl applyOp a).reserve = a.reserve := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih => rw [List.foldl_cons, ih, applyOp_reserve]

/-- Helper invariant: either no winner is assigned, or the reserve price is met by the highest bid. -/
def WinnerInv (a : Auction) : Prop :=
  a.winner = none ∨ a.reserve ≤ a.highestBid

/-- Helper: one operation preserves the winner invariant. -/
theorem applyOp_winner_inv (a : Auction) (op : AuctionOp) (h : WinnerInv a) :
    WinnerInv (applyOp a op) := by
  unfold WinnerInv at *
  cases op with
  | bid user amount =>
    simp only [applyOp]
    split
    · exact h
    · rename_i hc
      simp only [not_or] at hc
      rcases h with h1 | h2
      · exact Or.inl h1
      · obtain ⟨_, hc2⟩ := hc
        right
        show a.reserve ≤ amount
        omega
  | close =>
    simp only [applyOp]
    split
    · exact h
    · split
      · rename_i hr
        exact Or.inr hr
      · exact Or.inl rfl

/-- Helper: a run preserves the winner invariant. -/
theorem foldl_winner_inv (ops : List AuctionOp) (a : Auction) (h : WinnerInv a) :
    WinnerInv (ops.foldl applyOp a) := by
  induction ops generalizing a with
  | nil => exact h
  | cons op ops ih => exact ih _ (applyOp_winner_inv a op h)

/-- A single operation never lowers the highest bid. -/
theorem highest_bid_monotone (a : Auction) (op : AuctionOp) :
    a.highestBid ≤ (applyOp a op).highestBid := by
  exact applyOp_highest_mono a op

/-- A bid that is not higher than the current highest bid leaves the auction unchanged. -/
theorem low_bid_rejected (a : Auction) (user amount : Nat) (h : amount ≤ a.highestBid) :
    applyOp a (.bid user amount) = a := by
  simp [applyOp, h]

/-- Once the auction has ended, appending a bid to any sequence of operations changes nothing. -/
theorem no_bid_after_end (reserve : Nat) (ops : List AuctionOp) (user amount : Nat)
    (h : (runAuction reserve ops).ended = true) :
    runAuction reserve (ops ++ [.bid user amount]) = runAuction reserve ops := by
  unfold runAuction at *
  rw [List.foldl_append]
  simp [List.foldl, applyOp, h]

/-- Extending a sequence of operations with more operations never lowers the highest bid. -/
theorem highest_bid_never_decreases (reserve : Nat) (pre post : List AuctionOp) :
    (runAuction reserve pre).highestBid ≤ (runAuction reserve (pre ++ post)).highestBid := by
  unfold runAuction
  rw [List.foldl_append]
  exact foldl_highest_mono post _

/-- After any sequence of operations, either nobody won, or the highest bid reaches the reserve price. -/
theorem winner_bid_meets_reserve (reserve : Nat) (ops : List AuctionOp) :
    (runAuction reserve ops).winner = none
      ∨ reserve ≤ (runAuction reserve ops).highestBid := by
  have hw := foldl_winner_inv ops (initAuction reserve) (Or.inl rfl)
  unfold WinnerInv at hw
  rw [foldl_reserve] at hw
  unfold runAuction
  exact hw
