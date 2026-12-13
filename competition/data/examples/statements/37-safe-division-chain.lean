/-
Safe chains of natural-number divisions.

`divChain n ds` starts from the value `n` and divides it successively by each
element of the list `ds`, from left to right. Integer division by zero is not
allowed, so as soon as a zero divisor is reached the computation stops with an
error message instead of producing a value. The result has type
`Except String Nat`: `Except.ok` carries the final quotient and `Except.error`
carries the message.

The theorems ask us to check two properties of this safe chain: it fails exactly
when some divisor of the chain is zero, and when no divisor is zero it agrees
with the ordinary, unchecked computation of the successive quotients.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- Divides `n` successively by the elements of `ds`, from left to right. A zero
divisor makes the whole chain fail with an error message. -/
def divChain (n : Nat) : List Nat → Except String Nat
  | [] => Except.ok n
  | d :: ds => if d = 0 then Except.error "division by zero" else divChain (n / d) ds

/-- The chain fails if and only if some divisor in it is zero. -/
theorem divChain_error_iff (n : Nat) (ds : List Nat) :
    (∃ msg, divChain n ds = Except.error msg) ↔ 0 ∈ ds := sorry

/-- Without any zero divisor, the chain returns the plain quotient computed by
folding division over the list. -/
theorem divChain_ok_of_no_zero (n : Nat) (ds : List Nat) (h : 0 ∉ ds) :
    divChain n ds = Except.ok (ds.foldl (fun acc d => acc / d) n) := sorry
