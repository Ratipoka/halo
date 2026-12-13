/-!
# Library book loans

A library owns books (identified by numbers), each with a number of copies, and
members (identified by numbers). A member may borrow at most `maxLoans` books at the
same time. The library keeps the list of current loans as pairs `(member, book)`.

Operations:
* `addBook b n`: the library acquires book `b` with `n` copies, all on the shelf. It has
  no effect if book `b` already exists.
* `addMember m`: member `m` joins the library. It has no effect if `m` is already a
  member.
* `borrow m b`: member `m` borrows a copy of book `b`. This needs both to exist, a copy
  to be on the shelf, and `m` to have fewer than `maxLoans` loans.
* `returnBook m b`: member `m` returns a copy of book `b`. This is rejected unless the
  loan `(m, b)` is current.

Any operation that is not allowed leaves the state unchanged.

To prove, for every sequence of operations applied to the initial library:
* for each book, the copies on loan plus the copies on the shelf equal the total copies;
* no member has more than `maxLoans` loans;
* every loan refers to an existing member and an existing book;
* returning a book that was not borrowed is rejected.
-/

/-- The maximum number of books a member may have on loan at the same time. -/
def maxLoans : Nat := 3

/-- Operations on the library: acquiring a book, joining as a member, borrowing and
returning. -/
inductive Op where
  | addBook (b n : Nat)
  | addMember (m : Nat)
  | borrow (m b : Nat)
  | returnBook (m b : Nat)

/-- The state of the library: which books and members exist, how many copies each book
has in total and on the shelf, and the current loans as `(member, book)` pairs. -/
structure State where
  bookExists : Nat → Bool
  memberExists : Nat → Bool
  total : Nat → Nat
  available : Nat → Nat
  loans : List (Nat × Nat)

/-- The empty library: no books, no members, no loans. -/
def initial : State where
  bookExists := fun _ => false
  memberExists := fun _ => false
  total := fun _ => 0
  available := fun _ => 0
  loans := []

/-- The number of loans in a list of loans that concern book `b`. -/
def copiesOnLoan : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | x :: rest, b => (if x.2 = b then 1 else 0) + copiesOnLoan rest b

/-- The number of loans in a list of loans that belong to member `m`. -/
def loansOf : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | x :: rest, m => (if x.1 = m then 1 else 0) + loansOf rest m

/-- Removes the first occurrence of a loan from a list of loans. -/
def removeLoan : List (Nat × Nat) → Nat × Nat → List (Nat × Nat)
  | [], _ => []
  | x :: xs, p => if x = p then xs else x :: removeLoan xs p

/-- Effect of one operation on the library. -/
def step (s : State) : Op → State
  | .addBook b n =>
    if s.bookExists b then
      s
    else
      { s with
        bookExists := fun c => if c = b then true else s.bookExists c
        total := fun c => if c = b then n else s.total c
        available := fun c => if c = b then n else s.available c }
  | .addMember m =>
    if s.memberExists m then
      s
    else
      { s with memberExists := fun c => if c = m then true else s.memberExists c }
  | .borrow m b =>
    if s.memberExists m = true ∧ s.bookExists b = true ∧ 0 < s.available b
        ∧ loansOf s.loans m < maxLoans then
      { s with
        available := fun c => if c = b then s.available c - 1 else s.available c
        loans := (m, b) :: s.loans }
    else
      s
  | .returnBook m b =>
    if (m, b) ∈ s.loans then
      { s with
        available := fun c => if c = b then s.available c + 1 else s.available c
        loans := removeLoan s.loans (m, b) }
    else
      s

/-- The state reached from `s` after applying the operations in order. -/
def run (s : State) : List Op → State
  | [] => s
  | o :: os => run (step s o) os

/-- Removing a loan that is present lowers the count of its book by one, and leaves the
count of every other book unchanged. -/
theorem copies_remove (ls : List (Nat × Nat)) (p : Nat × Nat) (h : p ∈ ls) (c : Nat) :
    copiesOnLoan (removeLoan ls p) c + (if p.2 = c then 1 else 0) = copiesOnLoan ls c := by
  induction ls with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = p
    · subst hx
      simp [removeLoan, copiesOnLoan]
      omega
    · have hp : p ∈ xs := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hx
        · exact h'
      simp [removeLoan, hx, copiesOnLoan]
      have := ih hp
      omega

/-- Removing a loan that is present lowers the count of its member by one, and leaves
the count of every other member unchanged. -/
theorem loans_remove (ls : List (Nat × Nat)) (p : Nat × Nat) (h : p ∈ ls) (m : Nat) :
    loansOf (removeLoan ls p) m + (if p.1 = m then 1 else 0) = loansOf ls m := by
  induction ls with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = p
    · subst hx
      simp [removeLoan, loansOf]
      omega
    · have hp : p ∈ xs := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hx
        · exact h'
      simp [removeLoan, hx, loansOf]
      have := ih hp
      omega

/-- Every loan left after removing a loan was already a loan. -/
theorem removeLoan_mem (ls : List (Nat × Nat)) (p x : Nat × Nat) (h : x ∈ removeLoan ls p) :
    x ∈ ls := by
  induction ls with
  | nil => simp [removeLoan] at h
  | cons y ys ih =>
    by_cases hy : y = p
    · have hr : removeLoan (y :: ys) p = ys := by
        simp [removeLoan, hy]
      rw [hr] at h
      exact List.mem_cons_of_mem _ h
    · have hr : removeLoan (y :: ys) p = y :: removeLoan ys p := by
        simp [removeLoan, hy]
      rw [hr] at h
      rcases List.mem_cons.mp h with h' | h'
      · rw [h']
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h')

/-- A book that is not in the library has no copy on loan, because every loan refers to
an existing book. -/
theorem copies_zero_of_absent (ls : List (Nat × Nat)) (b : Nat)
    (h : ∀ x ∈ ls, x.2 ≠ b) : copiesOnLoan ls b = 0 := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.2 ≠ b := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y.2 ≠ b := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [copiesOnLoan, ih hxs, hx]

/-- The invariant of the library: for each book the copies on loan and on the shelf add
up to the total, no member exceeds the loan limit, and every loan refers to an existing
member and an existing book. -/
def Good (s : State) : Prop :=
  (∀ b, copiesOnLoan s.loans b + s.available b = s.total b) ∧
  (∀ m, loansOf s.loans m ≤ maxLoans) ∧
  (∀ m b, (m, b) ∈ s.loans → s.memberExists m = true ∧ s.bookExists b = true)

/-- The empty library satisfies the invariant. -/
theorem good_initial : Good initial := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    rfl
  · intro m
    simp [initial, loansOf, maxLoans]
  · intro m b h
    simp [initial] at h

/-- Every single operation preserves the invariant. -/
theorem good_step (s : State) (o : Op) (h : Good s) : Good (step s o) := by
  obtain ⟨cA, cB, cC⟩ := h
  cases o with
  | addBook b n =>
    by_cases hb : s.bookExists b = true
    · have hs : step s (.addBook b n) = s := by
        simp [step, hb]
      rw [hs]
      exact ⟨cA, cB, cC⟩
    · have hb' : s.bookExists b = false := by
        simpa using hb
      have hnoloan : copiesOnLoan s.loans b = 0 := by
        apply copies_zero_of_absent
        intro x hx heq
        have := (cC x.1 x.2 hx).2
        rw [heq, hb'] at this
        cases this
      have hs : step s (.addBook b n) = { s with
          bookExists := fun c => if c = b then true else s.bookExists c,
          total := fun c => if c = b then n else s.total c,
          available := fun c => if c = b then n else s.available c } := by
        simp [step, hb']
      rw [hs]
      refine ⟨?_, ?_, ?_⟩
      · intro c
        show copiesOnLoan s.loans c + (if c = b then n else s.available c)
          = (if c = b then n else s.total c)
        by_cases hc : c = b
        · subst hc
          simp [hnoloan]
        · simp [hc]
          exact cA c
      · exact cB
      · intro x c hxc
        have := cC x c hxc
        exact ⟨this.1, by simp [this.2]⟩
  | addMember m =>
    by_cases hm : s.memberExists m = true
    · have hs : step s (.addMember m) = s := by
        simp [step, hm]
      rw [hs]
      exact ⟨cA, cB, cC⟩
    · have hm' : s.memberExists m = false := by
        simpa using hm
      have hs : step s (.addMember m) = { s with
          memberExists := fun c => if c = m then true else s.memberExists c } := by
        simp [step, hm']
      rw [hs]
      refine ⟨cA, cB, ?_⟩
      intro x c hxc
      have := cC x c hxc
      exact ⟨by simp [this.1], this.2⟩
  | borrow m b =>
    by_cases hc : s.memberExists m = true ∧ s.bookExists b = true ∧ 0 < s.available b
        ∧ loansOf s.loans m < maxLoans
    · obtain ⟨hm, hb, hav, hlim⟩ := hc
      have hs : step s (.borrow m b) = { s with
          available := fun c => if c = b then s.available c - 1 else s.available c,
          loans := (m, b) :: s.loans } := by
        simp [step, hm, hb, hav, hlim]
      rw [hs]
      refine ⟨?_, ?_, ?_⟩
      · intro c
        show copiesOnLoan ((m, b) :: s.loans) c
          + (if c = b then s.available c - 1 else s.available c) = s.total c
        by_cases hcb : c = b
        · subst hcb
          have := cA c
          simp [copiesOnLoan]
          omega
        · have hcb' : b ≠ c := fun h' => hcb h'.symm
          simp [copiesOnLoan, hcb, hcb']
          exact cA c
      · intro c
        show loansOf ((m, b) :: s.loans) c ≤ maxLoans
        by_cases hcm : c = m
        · subst hcm
          simp [loansOf]
          omega
        · have hcm' : m ≠ c := fun h' => hcm h'.symm
          simp [loansOf, hcm']
          exact cB c
      · intro x c hxc
        rcases List.mem_cons.mp hxc with h' | h'
        · rw [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact ⟨hm, hb⟩
        · exact cC x c h'
    · have hs : step s (.borrow m b) = s := by
        simp [step, hc]
      rw [hs]
      exact ⟨cA, cB, cC⟩
  | returnBook m b =>
    by_cases hc : (m, b) ∈ s.loans
    · have hs : step s (.returnBook m b) = { s with
          available := fun c => if c = b then s.available c + 1 else s.available c,
          loans := removeLoan s.loans (m, b) } := by
        simp [step, hc]
      rw [hs]
      refine ⟨?_, ?_, ?_⟩
      · intro c
        show copiesOnLoan (removeLoan s.loans (m, b)) c
          + (if c = b then s.available c + 1 else s.available c) = s.total c
        have hcr := copies_remove s.loans (m, b) hc c
        have hA := cA c
        by_cases hcb : c = b
        · subst hcb
          simp at hcr
          simp
          omega
        · have hcb' : b ≠ c := fun h' => hcb h'.symm
          simp [hcb'] at hcr
          simp [hcb]
          omega
      · intro x
        show loansOf (removeLoan s.loans (m, b)) x ≤ maxLoans
        have hlr := loans_remove s.loans (m, b) hc x
        have hB := cB x
        by_cases hxm : m = x
        · subst hxm
          simp at hlr
          omega
        · have hxm' : m ≠ x := hxm
          simp [hxm'] at hlr
          omega
      · intro x c hxc
        exact cC x c (removeLoan_mem s.loans (m, b) (x, c) hxc)
    · have hs : step s (.returnBook m b) = s := by
        simp [step, hc]
      rw [hs]
      exact ⟨cA, cB, cC⟩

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

/-- For each book, the copies on loan plus the copies on the shelf equal the total number
of copies, after any sequence of operations from the empty library. -/
theorem copies_conserved (ops : List Op) (b : Nat) :
    copiesOnLoan (run initial ops).loans b + (run initial ops).available b
      = (run initial ops).total b := by
  exact (good_run ops initial good_initial).1 b

/-- No member has more than `maxLoans` books on loan, after any sequence of operations
from the empty library. -/
theorem loan_limit_respected (ops : List Op) (m : Nat) :
    loansOf (run initial ops).loans m ≤ maxLoans := by
  exact (good_run ops initial good_initial).2.1 m

/-- Every loan refers to a member and a book that exist, after any sequence of
operations from the empty library. -/
theorem loans_refer_to_existing (ops : List Op) (m b : Nat)
    (h : (m, b) ∈ (run initial ops).loans) :
    (run initial ops).memberExists m = true ∧ (run initial ops).bookExists b = true := by
  exact (good_run ops initial good_initial).2.2 m b h

/-- Returning a book that is not on loan to that member is rejected: the state is
unchanged. -/
theorem return_of_unborrowed_rejected (s : State) (m b : Nat) (h : (m, b) ∉ s.loans) :
    step s (.returnBook m b) = s := by
  simp [step, h]
