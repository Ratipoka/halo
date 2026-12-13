/-!
# Vending machine controller

A vending machine sells three products. Its state records:
* the stock of each product (an integer count of units left);
* the credit typed in by the customer and not yet spent or refunded;
* the cash box, which collects the price of every delivered product;
* two running totals for the accounting: all coins ever inserted and all credit
  ever refunded;
* the number of units delivered for each product.

Operations: insert a coin, select a product, cancel the transaction (refund the
credit) and restock a product. An operation that is not allowed in the current
state leaves the machine unchanged.

To prove, for every sequence of operations applied to the initial machine:
* the stock of every product is never negative;
* selecting a product whose stock is zero never delivers it;
* selecting a product without enough credit never delivers anything;
* money is conserved: cash box + credit + refunds = all inserted coins.
-/

/-- The products sold by the machine. -/
inductive Product where
  | cola
  | chips
  | candy
  deriving DecidableEq

/-- Price of a product, in cents. -/
def price : Product → Nat
  | .cola => 150
  | .chips => 100
  | .candy => 65

/-- Operations on the vending machine: coins going in, a product choice, a
cancellation, and a restock by the operator. -/
inductive Op where
  | insert (value : Nat)
  | select (p : Product)
  | cancel
  | restock (p : Product) (amount : Nat)

/-- Complete state of the vending machine. -/
structure State where
  stock : Product → Int
  credit : Nat
  cashBox : Nat
  inserted : Nat
  refunded : Nat
  delivered : Product → Nat

/-- The machine as it is before any operation: five units of each product, no credit,
empty cash box, no coins inserted and no delivery yet. -/
def initial : State where
  stock := fun _ => 5
  credit := 0
  cashBox := 0
  inserted := 0
  refunded := 0
  delivered := fun _ => 0

/-- Effect of one operation. A selection succeeds only when the credit covers the price
and the product is in stock; otherwise the machine is left unchanged. -/
def step (s : State) : Op → State
  | .insert v =>
    { s with credit := s.credit + v, inserted := s.inserted + v }
  | .select p =>
    if price p ≤ s.credit ∧ 0 < s.stock p then
      { s with
        credit := s.credit - price p
        cashBox := s.cashBox + price p
        stock := fun q => if q = p then s.stock q - 1 else s.stock q
        delivered := fun q => if q = p then s.delivered q + 1 else s.delivered q }
    else
      s
  | .cancel =>
    { s with credit := 0, refunded := s.refunded + s.credit }
  | .restock p n =>
    { s with stock := fun q => if q = p then s.stock q + (n : Int) else s.stock q }

/-- The state reached from `s` after applying the operations in order. -/
def run (s : State) : List Op → State
  | [] => s
  | o :: os => run (step s o) os

/-- Invariant of the machine: no stock is negative, and the cash box, the credit and
the refunds together account for every coin inserted. -/
def Good (s : State) : Prop :=
  (∀ q, 0 ≤ s.stock q) ∧ s.cashBox + s.credit + s.refunded = s.inserted

/-- The initial machine satisfies the invariant. -/
theorem good_initial : Good initial := by
  unfold Good
  constructor
  · intro q
    cases q <;> decide
  · rfl

/-- Every single operation preserves the invariant. -/
theorem good_step (s : State) (o : Op) (h : Good s) : Good (step s o) := by
  obtain ⟨hstock, hmoney⟩ := h
  unfold Good
  cases o with
  | insert v =>
    simp only [step]
    exact ⟨hstock, by omega⟩
  | select p =>
    by_cases hc : price p ≤ s.credit ∧ 0 < s.stock p
    · simp only [step, hc, and_self, ↓reduceIte]
      refine ⟨fun q => ?_, ?_⟩
      · split
        · subst_vars
          have := hc.2
          omega
        · exact hstock q
      · omega
    · simp only [step, hc, ↓reduceIte]
      exact ⟨hstock, hmoney⟩
  | cancel =>
    simp only [step]
    exact ⟨hstock, by omega⟩
  | restock p n =>
    simp only [step]
    refine ⟨fun q => ?_, hmoney⟩
    have := hstock q
    split <;> omega

/-- The invariant holds after any sequence of operations. -/
theorem run_good (ops : List Op) : ∀ s : State, Good s → Good (run s ops) := by
  induction ops with
  | nil =>
    intro s h
    exact h
  | cons o os ih =>
    intro s h
    exact ih (step s o) (good_step s o h)

/-- The stock of every product is never negative, for any sequence of operations
applied to the initial machine. -/
theorem stock_nonneg (ops : List Op) (q : Product) :
    0 ≤ (run initial ops).stock q := by
  exact (run_good ops initial good_initial).1 q

/-- Selecting a product whose stock is zero does not deliver it: the delivery counts
are unchanged. -/
theorem no_delivery_when_sold_out (s : State) (p : Product) (h : s.stock p = 0) :
    (step s (.select p)).delivered = s.delivered := by
  have hno : ¬ (price p ≤ s.credit ∧ 0 < s.stock p) := by
    intro hc
    have := hc.2
    omega
  simp [step, hno]

/-- Selecting a product without enough credit to pay for it delivers nothing. -/
theorem no_delivery_without_credit (s : State) (p : Product) (h : s.credit < price p) :
    (step s (.select p)).delivered = s.delivered := by
  have hno : ¬ (price p ≤ s.credit ∧ 0 < s.stock p) := by
    intro hc
    have := hc.1
    omega
  simp [step, hno]

/-- Money is conserved: the cash box plus the credit still held plus the credit that
was refunded equals the total of all coins inserted. -/
theorem money_conservation (ops : List Op) :
    (run initial ops).cashBox + (run initial ops).credit + (run initial ops).refunded
      = (run initial ops).inserted := by
  exact (run_good ops initial good_initial).2
