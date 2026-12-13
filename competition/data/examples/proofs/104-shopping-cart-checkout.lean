/-!
# Shopping cart checkout

A shopping cart holds quantities of three products, identified by the numbers `0`, `1`
and `2`. Each product has a fixed price in cents. The cart can carry one discount code,
which reduces the amount due by a percentage of the subtotal at the moment the code is
applied. Once the customer checks out, the cart is frozen.

The state of the cart records the quantity of each product, the discount amount in
cents, whether a discount code has been applied, and whether the cart has been checked
out.

Operations:
* `addItem p n`: add `n` units of product `p`;
* `removeItem p n`: remove `n` units of product `p`; the removal is refused if the
  quantity is insufficient or if it would make the discount larger than the subtotal;
* `applyCode pct`: apply a discount code worth `pct` percent of the subtotal (`pct` at
  most `100`); a code can be applied only once;
* `checkout`: freeze the cart.

Any operation that is not allowed leaves the cart unchanged. Adding, removing and
applying codes are refused once the cart is checked out.

The amount due is the subtotal (the sum of price times quantity over the products)
minus the discount.

To prove, for every sequence of operations applied to the empty cart:
* the amount due is never negative;
* the amount due is exactly the sum of price times quantity minus the discount;
* a discount code is applied at most once;
* after checkout, adding items, removing items and applying a code are all rejected.
-/

/-- Unit price of a product, in cents. Products `0`, `1` and `2` are sold; the price of
any other number is never used. -/
def price : Nat → Nat
  | 0 => 500
  | 1 => 250
  | _ => 1200

/-- Operations on the cart. -/
inductive Op where
  | addItem (p n : Nat)
  | removeItem (p n : Nat)
  | applyCode (pct : Nat)
  | checkout

/-- State of the cart: the quantity of each product, the discount in cents, whether a
discount code has been used, and whether the cart has been checked out. -/
structure State where
  qty : Nat → Nat
  discount : Nat
  discountApplied : Bool
  checkedOut : Bool

/-- The empty cart, before any operation. -/
def initial : State where
  qty := fun _ => 0
  discount := 0
  discountApplied := false
  checkedOut := false

/-- The subtotal of a cart: the sum of price times quantity over the three products, in
cents. -/
def subtotal (s : State) : Nat :=
  price 0 * s.qty 0 + price 1 * s.qty 1 + price 2 * s.qty 2

/-- The amount due, in cents, which may be read as an integer: the subtotal minus the
discount. -/
def amountDue (s : State) : Int :=
  (subtotal s : Int) - (s.discount : Int)

/-- The cart with the quantity of product `p` set to `q`; everything else is unchanged. -/
def withQty (s : State) (p q : Nat) : State :=
  { s with qty := fun j => if j = p then q else s.qty j }

/-- Effect of one operation on the cart. -/
def step (s : State) : Op → State
  | .addItem p n =>
    if p < 3 ∧ s.checkedOut = false then
      withQty s p (s.qty p + n)
    else
      s
  | .removeItem p n =>
    if p < 3 ∧ s.checkedOut = false ∧ n ≤ s.qty p
        ∧ s.discount ≤ subtotal (withQty s p (s.qty p - n)) then
      withQty s p (s.qty p - n)
    else
      s
  | .applyCode pct =>
    if s.checkedOut = false ∧ s.discountApplied = false ∧ pct ≤ 100 then
      { s with discount := subtotal s * pct / 100, discountApplied := true }
    else
      s
  | .checkout =>
    if s.checkedOut = false then
      { s with checkedOut := true }
    else
      s

/-- The state reached from `s` after applying the operations in order. -/
def run (s : State) : List Op → State
  | [] => s
  | o :: os => run (step s o) os

/-- Changing the quantity of product `p` (below `3`) to `q` changes the subtotal in
proportion to the price of the product. -/
theorem subtotal_set (s : State) (p q : Nat) (hp : p < 3) :
    subtotal (withQty s p q) + price p * s.qty p = subtotal s + price p * q := by
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with h | h | h
  · subst h
    simp [subtotal, withQty, price]
    omega
  · subst h
    simp [subtotal, withQty, price]
    omega
  · subst h
    simp [subtotal, withQty, price]
    omega

/-- Invariant of the cart: the discount never exceeds the subtotal. -/
def Good (s : State) : Prop :=
  s.discount ≤ subtotal s

/-- The empty cart satisfies the invariant. -/
theorem good_initial : Good initial := by
  simp [Good, initial, subtotal, price]

/-- Every single operation preserves the invariant. -/
theorem good_step (s : State) (o : Op) (h : Good s) : Good (step s o) := by
  unfold Good at h ⊢
  cases o with
  | addItem p n =>
    by_cases hc : p < 3 ∧ s.checkedOut = false
    · have hs : step s (.addItem p n) = withQty s p (s.qty p + n) := by
        simp only [step]
        rw [ite_eq_left hc]
      rw [hs]
      show s.discount ≤ subtotal (withQty s p (s.qty p + n))
      have key := subtotal_set s p (s.qty p + n) hc.1
      have hmono : price p * s.qty p ≤ price p * (s.qty p + n) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · have hs : step s (.addItem p n) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
      exact h
  | removeItem p n =>
    by_cases hc : p < 3 ∧ s.checkedOut = false ∧ n ≤ s.qty p
        ∧ s.discount ≤ subtotal (withQty s p (s.qty p - n))
    · have hs : step s (.removeItem p n) = withQty s p (s.qty p - n) := by
        simp only [step]
        rw [ite_eq_left hc]
      rw [hs]
      exact hc.2.2.2
    · have hs : step s (.removeItem p n) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
      exact h
  | applyCode pct =>
    by_cases hc : s.checkedOut = false ∧ s.discountApplied = false ∧ pct ≤ 100
    · have hs : step s (.applyCode pct)
          = { s with discount := subtotal s * pct / 100, discountApplied := true } := by
        simp only [step]
        rw [ite_eq_left hc]
      rw [hs]
      show subtotal s * pct / 100 ≤ subtotal s
      apply Nat.div_le_of_le_mul
      have h1 := Nat.mul_le_mul_left (subtotal s) hc.2.2
      rw [Nat.mul_comm 100 (subtotal s)]
      exact h1
    · have hs : step s (.applyCode pct) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
      exact h
  | checkout =>
    by_cases hc : s.checkedOut = false
    · have hs : step s .checkout = { s with checkedOut := true } := by
        simp only [step]
        rw [ite_eq_left hc]
      rw [hs]
      exact h
    · have hs : step s .checkout = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
      exact h

/-- The invariant holds after any sequence of operations, starting from a cart that
satisfies it. -/
theorem good_run (ops : List Op) : ∀ s : State, Good s → Good (run s ops) := by
  induction ops with
  | nil =>
    intro s h
    exact h
  | cons o os ih =>
    intro s h
    exact ih (step s o) (good_step s o h)

/-- The amount due is never negative, for any sequence of operations applied to the empty
cart. -/
theorem total_nonnegative (ops : List Op) : 0 ≤ amountDue (run initial ops) := by
  have h := good_run ops initial good_initial
  unfold Good at h
  unfold amountDue
  omega

/-- The amount due is exactly the sum of price times quantity over the products, minus
the discount, for any sequence of operations applied to the empty cart. -/
theorem total_is_items_minus_discount (ops : List Op) :
    amountDue (run initial ops)
      = ((price 0 * (run initial ops).qty 0 + price 1 * (run initial ops).qty 1
          + price 2 * (run initial ops).qty 2 : Nat) : Int)
        - ((run initial ops).discount : Int) := by
  rfl

/-- A discount code that has already been applied cannot change the discount again. -/
theorem discount_applied_at_most_once (s : State) (pct : Nat) (h : s.discountApplied = true) :
    (step s (.applyCode pct)).discount = s.discount := by
  simp [step, h]

/-- After checkout, adding items is rejected: the cart is unchanged. -/
theorem no_add_after_checkout (s : State) (p n : Nat) (h : s.checkedOut = true) :
    step s (.addItem p n) = s := by
  simp [step, h]

/-- After checkout, removing items is rejected: the cart is unchanged. -/
theorem no_remove_after_checkout (s : State) (p n : Nat) (h : s.checkedOut = true) :
    step s (.removeItem p n) = s := by
  simp [step, h]

/-- After checkout, applying a discount code is rejected: the cart is unchanged. -/
theorem no_discount_after_checkout (s : State) (pct : Nat) (h : s.checkedOut = true) :
    step s (.applyCode pct) = s := by
  simp [step, h]
