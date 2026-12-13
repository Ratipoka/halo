/-
Safe chains of natural-number divisions: complete proofs.

This file contains the same definition and theorem statements as the statements
file, now fully proved. The proofs go by induction on the list of divisors,
generalizing the starting value, and use the fact that a zero divisor anywhere
in the list is exactly what makes the chain fail.
-/

/-- Divides `n` successively by the elements of `ds`, from left to right. A zero
divisor makes the whole chain fail with an error message. -/
def divChain (n : Nat) : List Nat → Except String Nat
  | [] => Except.ok n
  | d :: ds => if d = 0 then Except.error "division by zero" else divChain (n / d) ds

/-- The chain fails if and only if some divisor in it is zero. -/
theorem divChain_error_iff (n : Nat) (ds : List Nat) :
    (∃ msg, divChain n ds = Except.error msg) ↔ 0 ∈ ds := by
  induction ds generalizing n with
  | nil => simp [divChain]
  | cons d ds ih =>
    by_cases hd : d = 0
    · simp [divChain, hd]
    · have hd' : 0 ≠ d := fun e => hd e.symm
      simp [divChain, hd, hd', ih]

/-- Without any zero divisor, the chain returns the plain quotient computed by
folding division over the list. -/
theorem divChain_ok_of_no_zero (n : Nat) (ds : List Nat) (h : 0 ∉ ds) :
    divChain n ds = Except.ok (ds.foldl (fun acc d => acc / d) n) := by
  induction ds generalizing n with
  | nil => simp [divChain]
  | cons d ds ih =>
    have hd : d ≠ 0 := fun e => h (by simp [e])
    have hds : 0 ∉ ds := fun e => h (List.mem_cons_of_mem d e)
    simp only [divChain, hd, ite_false, List.foldl_cons]
    exact ih (n / d) hds
