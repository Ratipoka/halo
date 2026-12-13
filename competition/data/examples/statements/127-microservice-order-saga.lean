/-!
  Example 127: Microservice Order Saga

  An order is processed by three services: a payment service (charging the
  customer), an inventory service (reserving stock) and a shipping service.
  An orchestrating saga asks the payment and inventory services to charge and
  reserve. When both succeed, it ships the order. When one of them fails, it
  compensates: it refunds the charge if the payment was taken, and it releases
  the reserved stock if stock was reserved.

  The replies of the payment and inventory services are messages that may arrive
  in any order, possibly after the saga has already decided to compensate. A
  reply that has already been processed (a duplicate) is ignored. A compensation
  is applied only when there is something to undo, and never twice.

  Services are modelled as separate structures: `PaymentService`,
  `InventoryService` and `ShippingService`, all owned by the saga `Saga`.
  Shipping is performed by the saga itself as soon as both replies have
  succeeded, so it has no reply message of its own.

  To be proven:
  * whatever the order of the two replies, the final state is either "paid,
    reserved and shipped", or "refunded and released" (money returned, stock
    released, nothing shipped);
  * the customer's money is never held at the end without the stock being
    reserved;
  * each compensating action is applied at most once, for any sequence of
    messages, including duplicates;
  * an order is shipped only when it is paid and its stock is reserved.
-/

/-- The payment service: whether the customer's money is currently held, and how many refunds it has issued. -/
structure PaymentService where
  /-- Whether the customer's money is currently held. -/
  charged : Bool
  /-- The number of refunds issued so far. -/
  refunds : Nat

/-- The inventory service: whether stock is currently reserved for the order, and how many releases it has performed. -/
structure InventoryService where
  /-- Whether stock is currently reserved for the order. -/
  reserved : Bool
  /-- The number of stock releases performed so far. -/
  releases : Nat

/-- The shipping service: whether the order has been shipped. -/
structure ShippingService where
  /-- Whether the order has been shipped. -/
  shipped : Bool

/-- The saga that orchestrates the order, with its view of the three services. -/
structure Saga where
  /-- The payment service. -/
  payment : PaymentService
  /-- The inventory service. -/
  inventory : InventoryService
  /-- The shipping service. -/
  shipping : ShippingService
  /-- Whether the reply of the payment service has been received. -/
  chargeAnswered : Bool
  /-- Whether the reply of the inventory service has been received. -/
  reserveAnswered : Bool
  /-- Whether a step has failed, so the order must be compensated. -/
  failed : Bool

/-- The messages the saga receives from the services. -/
inductive SagaMsg where
  /-- The reply of the payment service: success (true) or failure (false). -/
  | chargeReply (ok : Bool)
  /-- The reply of the inventory service: success (true) or failure (false). -/
  | reserveReply (ok : Bool)
  deriving Repr

/-- The saga at the start: nothing charged, reserved or shipped, no reply received, no failure. -/
def initSaga : Saga :=
  { payment := { charged := false, refunds := 0 },
    inventory := { reserved := false, releases := 0 },
    shipping := { shipped := false },
    chargeAnswered := false,
    reserveAnswered := false,
    failed := false }

/-- Refund the charge when the order has failed and the money is held. -/
def compensatePayment (s : Saga) : Saga :=
  if s.failed = true ∧ s.payment.charged = true then
    { s with payment := { charged := false, refunds := s.payment.refunds + 1 } }
  else s

/-- Release the reserved stock when the order has failed and stock is reserved. -/
def compensateInventory (s : Saga) : Saga :=
  if s.failed = true ∧ s.inventory.reserved = true then
    { s with inventory := { reserved := false, releases := s.inventory.releases + 1 } }
  else s

/-- Ship the order as soon as it is paid and its stock is reserved, if no step has failed. -/
def shipIfReady (s : Saga) : Saga :=
  if s.failed = false ∧ s.payment.charged = true ∧ s.inventory.reserved = true ∧
      s.shipping.shipped = false then
    { s with shipping := { shipped := true } }
  else s

/-- The saga's reaction after any message: compensate what must be undone, then ship if the order is ready. -/
def settle (s : Saga) : Saga :=
  shipIfReady (compensateInventory (compensatePayment s))

/-- Process one message. A reply that has already been processed is ignored. -/
def handle (s : Saga) : SagaMsg → Saga
  | .chargeReply ok =>
    if s.chargeAnswered = true then s
    else if ok = true then
      settle { s with chargeAnswered := true, payment := { s.payment with charged := true } }
    else
      settle { s with chargeAnswered := true, failed := true }
  | .reserveReply ok =>
    if s.reserveAnswered = true then s
    else if ok = true then
      settle { s with reserveAnswered := true, inventory := { s.inventory with reserved := true } }
    else
      settle { s with reserveAnswered := true, failed := true }

/-- Process a list of messages, in order, starting from the initial saga. -/
def runSaga (msgs : List SagaMsg) : Saga := msgs.foldl handle initSaga

/-- Whatever the order of the two replies, the order ends either paid, reserved and shipped, or refunded and released with nothing shipped. -/
theorem saga_outcome (a b : Bool) (msgs : List SagaMsg)
    (hp : msgs.Perm [.chargeReply a, .reserveReply b]) :
    ((runSaga msgs).payment.charged = true ∧ (runSaga msgs).inventory.reserved = true ∧
        (runSaga msgs).shipping.shipped = true)
      ∨ ((runSaga msgs).payment.charged = false ∧ (runSaga msgs).inventory.reserved = false ∧
          (runSaga msgs).shipping.shipped = false ∧
          (runSaga msgs).payment.refunds = (if a = true then 1 else 0) ∧
          (runSaga msgs).inventory.releases = (if b = true then 1 else 0)) := by
  sorry

/-- The customer's money is never held at the end of the saga unless the stock is reserved. -/
theorem charged_implies_reserved (a b : Bool) (msgs : List SagaMsg)
    (hp : msgs.Perm [.chargeReply a, .reserveReply b]) :
    (runSaga msgs).payment.charged = true → (runSaga msgs).inventory.reserved = true := by
  sorry

/-- For any sequence of messages, including duplicates, each compensating action is applied at most once. -/
theorem compensation_at_most_once (msgs : List SagaMsg) :
    (runSaga msgs).payment.refunds ≤ 1 ∧ (runSaga msgs).inventory.releases ≤ 1 := by
  sorry

/-- For any sequence of messages, an order is shipped only when it is paid and its stock is reserved. -/
theorem shipped_only_when_paid_and_reserved (msgs : List SagaMsg) :
    (runSaga msgs).shipping.shipped = true →
      (runSaga msgs).payment.charged = true ∧ (runSaga msgs).inventory.reserved = true := by
  sorry
