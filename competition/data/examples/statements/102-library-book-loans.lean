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

/-- For each book, the copies on loan plus the copies on the shelf equal the total number
of copies, after any sequence of operations from the empty library. -/
theorem copies_conserved (ops : List Op) (b : Nat) :
    copiesOnLoan (run initial ops).loans b + (run initial ops).available b
      = (run initial ops).total b := by
  sorry

/-- No member has more than `maxLoans` books on loan, after any sequence of operations
from the empty library. -/
theorem loan_limit_respected (ops : List Op) (m : Nat) :
    loansOf (run initial ops).loans m ≤ maxLoans := by
  sorry

/-- Every loan refers to a member and a book that exist, after any sequence of
operations from the empty library. -/
theorem loans_refer_to_existing (ops : List Op) (m b : Nat)
    (h : (m, b) ∈ (run initial ops).loans) :
    (run initial ops).memberExists m = true ∧ (run initial ops).bookExists b = true := by
  sorry

/-- Returning a book that is not on loan to that member is rejected: the state is
unchanged. -/
theorem return_of_unborrowed_rejected (s : State) (m b : Nat) (h : (m, b) ∉ s.loans) :
    step s (.returnBook m b) = s := by
  sorry
