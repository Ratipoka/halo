/-!
# Inventory and orders

A warehouse holds stock of products (identified by numbers). Customers place orders for
a quantity of one product. Each order goes through a life cycle with four statuses:
`created`, `paid`, `shipped` and `cancelled`.

The warehouse keeps, for every product:
* the physical stock on hand (a signed count, so that a negative value would be visible);
* the reserved stock: the units promised to paid orders that have not shipped yet.

Orders are numbered `0, 1, 2, ...` in the order they are placed. Order `i` has a
product, a quantity and a status. Unnumbered orders (`i` not yet placed) have status
`created`.

Operations:
* `place p q`: a new order for `q` units of product `p` is created.
* `pay i`: order `i` is paid. This reserves its units, provided the stock not already
  reserved covers them.
* `ship i`: a paid order `i` is shipped. Its reserved units leave the warehouse.
* `cancel i`: an order that is created or paid is cancelled. A paid order releases its
  reserved units.
* `restock p n`: `n` units of product `p` arrive.

Any operation that is not allowed leaves the state unchanged.

To prove, for every sequence of operations applied to the initial warehouse:
* the stock of every product never becomes negative;
* every order status changes only along the allowed transitions
  (`created` to `paid`, `paid` to `shipped`, `created` or `paid` to `cancelled`);
* the reserved stock of each product equals the sum of the quantities of its paid,
  not yet shipped orders.
-/

/-- The statuses of an order. -/
inductive Status where
  | created
  | paid
  | shipped
  | cancelled
  deriving DecidableEq

/-- Whether an order may move from one status to another. An order that stays in its
status is not a move and is not covered by this relation. -/
def allowedMove : Status → Status → Bool
  | .created, .paid => true
  | .paid, .shipped => true
  | .created, .cancelled => true
  | .paid, .cancelled => true
  | _, _ => false

/-- Operations on the warehouse and its orders. -/
inductive Op where
  | place (p q : Nat)
  | pay (i : Nat)
  | ship (i : Nat)
  | cancel (i : Nat)
  | restock (p n : Nat)

/-- The state of the warehouse: stock and reserved stock per product, the number of
orders placed so far, and for each order its status, product and quantity. -/
structure State where
  stock : Nat → Int
  reserved : Nat → Nat
  nextId : Nat
  status : Nat → Status
  product : Nat → Nat
  qty : Nat → Nat

/-- The warehouse before any operation: ten units of every product, nothing reserved,
no orders. -/
def initial : State where
  stock := fun _ => 10
  reserved := fun _ => 0
  nextId := 0
  status := fun _ => .created
  product := fun _ => 0
  qty := fun _ => 0

/-- The total quantity of product `p` in the paid orders among the first `n` orders. -/
def paidQuantity (s : State) (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if s.status n = .paid ∧ s.product n = p then s.qty n else 0)
      + paidQuantity s p n

/-- Effect of one operation on the warehouse. -/
def step (s : State) : Op → State
  | .place p q =>
    { s with
      status := fun k => if k = s.nextId then .created else s.status k
      product := fun k => if k = s.nextId then p else s.product k
      qty := fun k => if k = s.nextId then q else s.qty k
      nextId := s.nextId + 1 }
  | .pay i =>
    if i < s.nextId ∧ s.status i = .created
        ∧ ((s.reserved (s.product i) + s.qty i : Nat) : Int) ≤ s.stock (s.product i) then
      { s with
        status := fun k => if k = i then .paid else s.status k
        reserved := fun k => if k = s.product i then s.reserved k + s.qty i else s.reserved k }
    else
      s
  | .ship i =>
    if i < s.nextId ∧ s.status i = .paid ∧ s.qty i ≤ s.reserved (s.product i) then
      { s with
        status := fun k => if k = i then .shipped else s.status k
        reserved := fun k => if k = s.product i then s.reserved k - s.qty i else s.reserved k
        stock := fun k => if k = s.product i then s.stock k - s.qty i else s.stock k }
    else
      s
  | .cancel i =>
    if i < s.nextId ∧ (s.status i = .created ∨ s.status i = .paid) then
      { s with
        status := fun k => if k = i then .cancelled else s.status k
        reserved := fun k =>
          if k = s.product i ∧ s.status i = .paid then s.reserved k - s.qty i else s.reserved k }
    else
      s
  | .restock p n =>
    { s with stock := fun k => if k = p then s.stock k + (n : Int) else s.stock k }

/-- The state reached from `s` after applying the operations in order. -/
def run (s : State) : List Op → State
  | [] => s
  | o :: os => run (step s o) os

/-- The stock of every product is never negative, for any sequence of operations applied
to the initial warehouse. -/
theorem stock_never_negative (ops : List Op) (p : Nat) :
    0 ≤ (run initial ops).stock p := by
  sorry

/-- Every order status changes only along the allowed transitions: after any operation
applied to the reachable warehouse, order `i` either keeps its status or moves along an
allowed transition. -/
theorem transitions_allowed (ops : List Op) (o : Op) (i : Nat) :
    (step (run initial ops) o).status i = (run initial ops).status i
      ∨ allowedMove ((run initial ops).status i) ((step (run initial ops) o).status i) = true := by
  sorry

/-- The reserved stock of each product equals the total quantity of its paid orders that
have not shipped, after any sequence of operations applied to the initial warehouse. -/
theorem reserved_equals_paid_orders (ops : List Op) (p : Nat) :
    (run initial ops).reserved p = paidQuantity (run initial ops) p (run initial ops).nextId := by
  sorry
