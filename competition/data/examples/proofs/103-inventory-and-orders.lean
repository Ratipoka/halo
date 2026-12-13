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

/-- Two states that agree on the status, product and quantity of every order below `n`
have the same total of paid quantity for product `p` among the first `n` orders. -/
theorem paidQuantity_congr (s s' : State) (p : Nat) : ∀ n,
    (∀ k, k < n → s.status k = s'.status k ∧ s.product k = s'.product k ∧ s.qty k = s'.qty k) →
    paidQuantity s p n = paidQuantity s' p n := by
  intro n
  induction n with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    have hn := h n (Nat.lt_succ_self n)
    have hrest := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    simp only [paidQuantity, hn.1, hn.2.1, hn.2.2, hrest]

/-- Changing the status of order `i` to `v` in `s'` changes the paid quantity of product
`p` among the first `n` orders by exactly the contribution of order `i`. -/
theorem paidQuantity_status_update (s s' : State) (i : Nat) (v : Status) (p : Nat)
    (hstat : s'.status i = v) (hother : ∀ k, k ≠ i → s'.status k = s.status k)
    (hprod : s'.product = s.product) (hqty : s'.qty = s.qty) : ∀ n,
    paidQuantity s' p n + (if s.status i = .paid ∧ s.product i = p ∧ i < n then s.qty i else 0)
      = paidQuantity s p n + (if v = .paid ∧ s.product i = p ∧ i < n then s.qty i else 0) := by
  intro n
  have hcongLt : ∀ m, m ≤ i → paidQuantity s' p m = paidQuantity s p m := by
    intro m hm
    apply paidQuantity_congr s' s p m
    intro k hk
    refine ⟨?_, ?_, ?_⟩
    · exact hother k (by omega)
    · rw [hprod]
    · rw [hqty]
  induction n with
  | zero => simp [paidQuantity]
  | succ n ih =>
    rcases Nat.lt_trichotomy i n with hlt | heq | hgt
    · have hne : n ≠ i := by omega
      have hl : i < n + 1 := Nat.lt_succ_of_lt hlt
      have e1 : (if s.status i = .paid ∧ s.product i = p ∧ i < n + 1 then s.qty i else 0)
          = (if s.status i = .paid ∧ s.product i = p ∧ i < n then s.qty i else 0) := by
        simp [hlt, hl]
      have e2 : (if v = .paid ∧ s.product i = p ∧ i < n + 1 then s.qty i else 0)
          = (if v = .paid ∧ s.product i = p ∧ i < n then s.qty i else 0) := by
        simp [hlt, hl]
      have e3 : (if s'.status n = .paid ∧ s'.product n = p then s'.qty n else 0)
          = (if s.status n = .paid ∧ s.product n = p then s.qty n else 0) := by
        simp [hother n hne, hprod, hqty]
      show (if s'.status n = .paid ∧ s'.product n = p then s'.qty n else 0)
          + paidQuantity s' p n + _ = (if s.status n = .paid ∧ s.product n = p then s.qty n else 0)
          + paidQuantity s p n + _
      rw [e1, e2, e3]
      omega
    · subst heq
      have hc : paidQuantity s' p i = paidQuantity s p i := hcongLt i (Nat.le_refl i)
      show (if s'.status i = .paid ∧ s'.product i = p then s'.qty i else 0)
          + paidQuantity s' p i + _ = (if s.status i = .paid ∧ s.product i = p then s.qty i else 0)
          + paidQuantity s p i + _
      rw [hc, hstat, hprod, hqty]
      simp only [Nat.lt_succ_self, and_true]
      omega
    · have hne : n ≠ i := by omega
      have hn1 : ¬ i < n := by omega
      have hn2 : ¬ i < n + 1 := by omega
      have e1 : (if s.status i = .paid ∧ s.product i = p ∧ i < n + 1 then s.qty i else 0) = 0 := by
        simp [hn2]
      have e2 : (if v = .paid ∧ s.product i = p ∧ i < n + 1 then s.qty i else 0) = 0 := by
        simp [hn2]
      have e3 : (if s'.status n = .paid ∧ s'.product n = p then s'.qty n else 0)
          = (if s.status n = .paid ∧ s.product n = p then s.qty n else 0) := by
        simp [hother n hne, hprod, hqty]
      have hc : paidQuantity s' p n = paidQuantity s p n := hcongLt n (Nat.le_of_lt hgt)
      show (if s'.status n = .paid ∧ s'.product n = p then s'.qty n else 0)
          + paidQuantity s' p n + _ = (if s.status n = .paid ∧ s.product n = p then s.qty n else 0)
          + paidQuantity s p n + _
      rw [e1, e2, e3, hc]

/-- If order `n` of `s'` is not paid, then the paid quantity over the first `n + 1`
orders equals the paid quantity over the first `n` orders of `s`, provided the first `n`
orders agree. -/
theorem paidQuantity_succ_unpaid (s s' : State) (x n : Nat) (hst : s'.status n ≠ .paid)
    (hcong : ∀ k, k < n → s'.status k = s.status k ∧ s'.product k = s.product k ∧ s'.qty k = s.qty k) :
    paidQuantity s' x (n + 1) = paidQuantity s x n := by
  show (if s'.status n = .paid ∧ s'.product n = x then s'.qty n else 0) + paidQuantity s' x n
    = paidQuantity s x n
  rw [ite_eq_right (fun h => hst h.1), Nat.zero_add]
  exact paidQuantity_congr s' s x n (fun k hk => (hcong k hk))

/-- The invariant of the warehouse: the reserved stock of each product equals the paid
quantity of its orders, reserved stock never exceeds the stock, and orders not yet placed
have status created. -/
def Good (s : State) : Prop :=
  (∀ p, s.reserved p = paidQuantity s p s.nextId) ∧
  (∀ p, (s.reserved p : Int) ≤ s.stock p) ∧
  (∀ i, s.nextId ≤ i → s.status i = .created)

/-- The initial warehouse satisfies the invariant. -/
theorem good_initial : Good initial := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simp [initial, paidQuantity]
  · intro p
    simp [initial]
  · intro i _
    simp [initial]

/-- Every single operation preserves the invariant. -/
theorem good_step (s : State) (o : Op) (h : Good s) : Good (step s o) := by
  obtain ⟨cA, cB, cC⟩ := h
  cases o with
  | place p q =>
    have hnid : (step s (.place p q)).nextId = s.nextId + 1 := rfl
    have hst : (step s (.place p q)).status s.nextId ≠ .paid := by
      simp [step]
    have hcong : ∀ k, k < s.nextId → (step s (.place p q)).status k = s.status k
        ∧ (step s (.place p q)).product k = s.product k
        ∧ (step s (.place p q)).qty k = s.qty k := by
      intro k hk
      have hne : k ≠ s.nextId := Nat.ne_of_lt hk
      simp [step, hne]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [hnid]
      exact (cA x).trans (paidQuantity_succ_unpaid s (step s (.place p q)) x s.nextId hst hcong).symm
    · intro x
      exact cB x
    · intro k hk
      have hk' : s.nextId + 1 ≤ k := hk
      have hne : k ≠ s.nextId := by omega
      simp [step, hne]
      exact cC k (by omega)
  | pay i =>
    by_cases hc : i < s.nextId ∧ s.status i = .created
        ∧ ((s.reserved (s.product i) + s.qty i : Nat) : Int) ≤ s.stock (s.product i)
    · obtain ⟨hi, hst, hfit⟩ := hc
      have hs : step s (.pay i) = { s with
          status := fun k => if k = i then .paid else s.status k
          reserved := fun k => if k = s.product i then s.reserved k + s.qty i else s.reserved k } := by
        simp only [step]
        rw [ite_eq_left ⟨hi, hst, hfit⟩]
      have hstat : (step s (.pay i)).status = fun k => if k = i then .paid else s.status k := by
        rw [hs]
      have hres : (step s (.pay i)).reserved
          = fun k => if k = s.product i then s.reserved k + s.qty i else s.reserved k := by
        rw [hs]
      have hprod : (step s (.pay i)).product = s.product := by rw [hs]
      have hqty : (step s (.pay i)).qty = s.qty := by rw [hs]
      have hnid : (step s (.pay i)).nextId = s.nextId := by rw [hs]
      have hstk : (step s (.pay i)).stock = s.stock := by rw [hs]
      have hother : ∀ k, k ≠ i → (step s (.pay i)).status k = s.status k := by
        intro k hk
        rw [hstat]
        simp [hk]
      have hstati : (step s (.pay i)).status i = .paid := by
        rw [hstat]
        simp
      refine ⟨?_, ?_, ?_⟩
      · intro x
        rw [hnid, hres]
        have hA := cA x
        have L := paidQuantity_status_update s (step s (.pay i)) i .paid x hstati hother hprod hqty s.nextId
        simp [hst, hi] at L
        by_cases hx : s.product i = x
        · subst hx
          simp at L ⊢
          omega
        · simp [hx, Ne.symm hx] at L ⊢
          omega
      · intro x
        rw [hres, hstk]
        by_cases hx : x = s.product i
        · subst hx
          simpa using hfit
        · simp [hx]
          exact cB x
      · intro k hk
        have hk' : s.nextId ≤ k := by rw [← hnid]; exact hk
        have hne : k ≠ i := by omega
        rw [hstat]
        simp [hne]
        exact cC k hk'
    · have hs : step s (.pay i) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
      exact ⟨cA, cB, cC⟩
  | ship i =>
    by_cases hc : i < s.nextId ∧ s.status i = .paid ∧ s.qty i ≤ s.reserved (s.product i)
    · obtain ⟨hi, hst, hres0⟩ := hc
      have hs : step s (.ship i) = { s with
          status := fun k => if k = i then .shipped else s.status k
          reserved := fun k => if k = s.product i then s.reserved k - s.qty i else s.reserved k
          stock := fun k => if k = s.product i then s.stock k - s.qty i else s.stock k } := by
        simp only [step]
        rw [ite_eq_left ⟨hi, hst, hres0⟩]
      have hstat : (step s (.ship i)).status = fun k => if k = i then .shipped else s.status k := by
        rw [hs]
      have hres : (step s (.ship i)).reserved
          = fun k => if k = s.product i then s.reserved k - s.qty i else s.reserved k := by
        rw [hs]
      have hstk : (step s (.ship i)).stock
          = fun k => if k = s.product i then s.stock k - s.qty i else s.stock k := by
        rw [hs]
      have hprod : (step s (.ship i)).product = s.product := by rw [hs]
      have hqty : (step s (.ship i)).qty = s.qty := by rw [hs]
      have hnid : (step s (.ship i)).nextId = s.nextId := by rw [hs]
      have hother : ∀ k, k ≠ i → (step s (.ship i)).status k = s.status k := by
        intro k hk
        rw [hstat]
        simp [hk]
      have hstati : (step s (.ship i)).status i = .shipped := by
        rw [hstat]
        simp
      refine ⟨?_, ?_, ?_⟩
      · intro x
        rw [hnid, hres]
        have hA := cA x
        have L := paidQuantity_status_update s (step s (.ship i)) i .shipped x hstati hother hprod hqty s.nextId
        simp [hst, hi] at L
        by_cases hx : s.product i = x
        · subst hx
          simp at L ⊢
          omega
        · simp [hx, Ne.symm hx] at L ⊢
          omega
      · intro x
        rw [hres, hstk]
        have hBx := cB x
        by_cases hx : x = s.product i
        · subst hx
          simp
          omega
        · simp [hx]
          exact hBx
      · intro k hk
        have hk' : s.nextId ≤ k := by rw [← hnid]; exact hk
        have hne : k ≠ i := by omega
        rw [hstat]
        simp [hne]
        exact cC k hk'
    · have hs : step s (.ship i) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
      exact ⟨cA, cB, cC⟩
  | cancel i =>
    by_cases hc : i < s.nextId ∧ (s.status i = .created ∨ s.status i = .paid)
    · obtain ⟨hi, hst⟩ := hc
      have hs : step s (.cancel i) = { s with
          status := fun k => if k = i then .cancelled else s.status k
          reserved := fun k =>
            if k = s.product i ∧ s.status i = .paid then s.reserved k - s.qty i else s.reserved k } := by
        simp only [step]
        rw [ite_eq_left ⟨hi, hst⟩]
      have hstat : (step s (.cancel i)).status = fun k => if k = i then .cancelled else s.status k := by
        rw [hs]
      have hres : (step s (.cancel i)).reserved = fun k =>
          if k = s.product i ∧ s.status i = .paid then s.reserved k - s.qty i else s.reserved k := by
        rw [hs]
      have hprod : (step s (.cancel i)).product = s.product := by rw [hs]
      have hqty : (step s (.cancel i)).qty = s.qty := by rw [hs]
      have hnid : (step s (.cancel i)).nextId = s.nextId := by rw [hs]
      have hstk : (step s (.cancel i)).stock = s.stock := by rw [hs]
      have hother : ∀ k, k ≠ i → (step s (.cancel i)).status k = s.status k := by
        intro k hk
        rw [hstat]
        simp [hk]
      have hstati : (step s (.cancel i)).status i = .cancelled := by
        rw [hstat]
        simp
      refine ⟨?_, ?_, ?_⟩
      · intro x
        rw [hnid, hres]
        have hA := cA x
        have L := paidQuantity_status_update s (step s (.cancel i)) i .cancelled x hstati hother hprod hqty s.nextId
        rcases hst with hst | hst
        · simp [hst, hi] at L
          by_cases hx : s.product i = x
          · subst hx
            simp [hst] at L ⊢
            omega
          · simp [Ne.symm hx, hst] at L ⊢
            omega
        · simp [hst, hi] at L
          by_cases hx : s.product i = x
          · subst hx
            simp [hst] at L ⊢
            omega
          · simp [hx, Ne.symm hx, hst] at L ⊢
            omega
      · intro x
        rw [hres, hstk]
        have hBx := cB x
        by_cases hx : x = s.product i
        · subst hx
          by_cases hp : s.status i = .paid
          · simp [hp]
            omega
          · simp [hp]
            exact hBx
        · simp [hx]
          exact hBx
      · intro k hk
        have hk' : s.nextId ≤ k := by rw [← hnid]; exact hk
        have hne : k ≠ i := by omega
        rw [hstat]
        simp [hne]
        exact cC k hk'
    · have hs : step s (.cancel i) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
      exact ⟨cA, cB, cC⟩
  | restock p n =>
    have hstat : (step s (.restock p n)).status = s.status := rfl
    have hres : (step s (.restock p n)).reserved = s.reserved := rfl
    have hnid : (step s (.restock p n)).nextId = s.nextId := rfl
    have hprod : (step s (.restock p n)).product = s.product := rfl
    have hqty : (step s (.restock p n)).qty = s.qty := rfl
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [hnid, hres]
      exact (cA x).trans (paidQuantity_congr s _ x s.nextId (fun k _ => ⟨by rw [hstat], by rw [hprod], by rw [hqty]⟩))
    · intro x
      have hBx := cB x
      have hsk : (step s (.restock p n)).stock x = if x = p then s.stock x + (n : Int) else s.stock x := by
        simp [step]
      rw [hres, hsk]
      by_cases hx : x = p
      · subst hx
        simp
        omega
      · simp [hx]
        exact hBx
    · intro k hk
      rw [hstat]
      exact cC k (by rw [← hnid]; exact hk)

/-- The invariant holds after any sequence of operations, starting from a state that
satisfies it. -/
theorem good_run (ops : List Op) : ∀ s : State, Good s → Good (run s ops) := by
  induction ops with
  | nil =>
    intro s h
    exact h
  | cons o os ih =>
    intro s h
    exact ih (step s o) (good_step s o h)

/-- Every single operation keeps each order's status or moves it along an allowed
transition, from a state satisfying the invariant. -/
theorem transitions_step (s : State) (o : Op) (i : Nat) (hg : Good s) :
    (step s o).status i = s.status i
      ∨ allowedMove (s.status i) ((step s o).status i) = true := by
  obtain ⟨_, _, cC⟩ := hg
  cases o with
  | place p q =>
    left
    by_cases hin : i = s.nextId
    · simp [step, hin, cC s.nextId (Nat.le_refl _)]
    · simp [step, hin]
  | pay j =>
    by_cases hc : j < s.nextId ∧ s.status j = .created
        ∧ ((s.reserved (s.product j) + s.qty j : Nat) : Int) ≤ s.stock (s.product j)
    · obtain ⟨hj, hst, hfit⟩ := hc
      have hs : step s (.pay j) = { s with
          status := fun k => if k = j then .paid else s.status k
          reserved := fun k => if k = s.product j then s.reserved k + s.qty j else s.reserved k } := by
        simp only [step]
        rw [ite_eq_left ⟨hj, hst, hfit⟩]
      by_cases hij : i = j
      · right
        subst hij
        rw [hs]
        simp [hst, allowedMove]
      · left
        rw [hs]
        simp [hij]
    · left
      have hs : step s (.pay j) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
  | ship j =>
    by_cases hc : j < s.nextId ∧ s.status j = .paid ∧ s.qty j ≤ s.reserved (s.product j)
    · obtain ⟨hj, hst, hres0⟩ := hc
      have hs : step s (.ship j) = { s with
          status := fun k => if k = j then .shipped else s.status k
          reserved := fun k => if k = s.product j then s.reserved k - s.qty j else s.reserved k
          stock := fun k => if k = s.product j then s.stock k - s.qty j else s.stock k } := by
        simp only [step]
        rw [ite_eq_left ⟨hj, hst, hres0⟩]
      by_cases hij : i = j
      · right
        subst hij
        rw [hs]
        simp [hst, allowedMove]
      · left
        rw [hs]
        simp [hij]
    · left
      have hs : step s (.ship j) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
  | cancel j =>
    by_cases hc : j < s.nextId ∧ (s.status j = .created ∨ s.status j = .paid)
    · obtain ⟨hj, hst⟩ := hc
      have hs : step s (.cancel j) = { s with
          status := fun k => if k = j then .cancelled else s.status k
          reserved := fun k =>
            if k = s.product j ∧ s.status j = .paid then s.reserved k - s.qty j else s.reserved k } := by
        simp only [step]
        rw [ite_eq_left ⟨hj, hst⟩]
      by_cases hij : i = j
      · right
        subst hij
        rw [hs]
        rcases hst with hst | hst
        · simp [hst, allowedMove]
        · simp [hst, allowedMove]
      · left
        rw [hs]
        simp [hij]
    · left
      have hs : step s (.cancel j) = s := by
        simp only [step]
        rw [ite_eq_right hc]
      rw [hs]
  | restock p n =>
    left
    rfl

/-- The stock of every product is never negative, for any sequence of operations applied
to the initial warehouse. -/
theorem stock_never_negative (ops : List Op) (p : Nat) :
    0 ≤ (run initial ops).stock p := by
  have h := (good_run ops initial good_initial).2.1 p
  omega

/-- Every order status changes only along the allowed transitions: after any operation
applied to the reachable warehouse, order `i` either keeps its status or moves along an
allowed transition. -/
theorem transitions_allowed (ops : List Op) (o : Op) (i : Nat) :
    (step (run initial ops) o).status i = (run initial ops).status i
      ∨ allowedMove ((run initial ops).status i) ((step (run initial ops) o).status i) = true := by
  exact transitions_step (run initial ops) o i (good_run ops initial good_initial)

/-- The reserved stock of each product equals the total quantity of its paid orders that
have not shipped, after any sequence of operations applied to the initial warehouse. -/
theorem reserved_equals_paid_orders (ops : List Op) (p : Nat) :
    (run initial ops).reserved p = paidQuantity (run initial ops) p (run initial ops).nextId := by
  exact (good_run ops initial good_initial).1 p
