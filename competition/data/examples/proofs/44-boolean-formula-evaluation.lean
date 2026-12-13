/-
Propositional formulas, their evaluation, and negation normal form: complete
proofs.

This file contains the same definitions and theorem statements as the statements
file, now fully proved. The key lemma is `nnf_eval`: the polarity-carrying
conversion `nnf pos f` has the truth value of `f` when `pos` is true and of its
negation when `pos` is false. It is proved by induction on the formula,
generalizing the polarity. A second induction shows that every output of `nnf`
is in negation normal form.
-/

/-- Propositional formulas over variables indexed by natural numbers. -/
inductive Formula where
  /-- A propositional variable. -/
  | var : Nat → Formula
  /-- The negation of a formula. -/
  | not : Formula → Formula
  /-- The conjunction of two formulas. -/
  | and : Formula → Formula → Formula
  /-- The disjunction of two formulas. -/
  | or : Formula → Formula → Formula

/-- The truth value of a formula under an environment giving a Boolean value to
each variable. -/
def eval (env : Nat → Bool) : Formula → Bool
  | .var x => env x
  | .not f => !eval env f
  | .and f g => eval env f && eval env g
  | .or f g => eval env f || eval env g

/-- Pushes negations inward. With `pos = true` the result is equivalent to the
formula; with `pos = false` it is equivalent to the negation of the formula. -/
def nnf (pos : Bool) : Formula → Formula
  | .var x => if pos then .var x else .not (.var x)
  | .not f => nnf (!pos) f
  | .and f g => if pos then .and (nnf true f) (nnf true g) else .or (nnf false f) (nnf false g)
  | .or f g => if pos then .or (nnf true f) (nnf true g) else .and (nnf false f) (nnf false g)

/-- Converts a formula into an equivalent formula in negation normal form. -/
def toNNF (f : Formula) : Formula := nnf true f

/-- Checks that negations occur only directly in front of variables. -/
def isNNF : Formula → Bool
  | .var _ => true
  | .not (.var _) => true
  | .not _ => false
  | .and f g => isNNF f && isNNF g
  | .or f g => isNNF f && isNNF g

/-- The polarity-carrying conversion computes the formula itself when the
polarity is positive, and its negation when the polarity is negative. -/
theorem nnf_eval (env : Nat → Bool) (f : Formula) :
    ∀ pos : Bool, eval env (nnf pos f) = if pos then eval env f else !eval env f := by
  induction f with
  | var x => intro pos; cases pos <;> simp [nnf, eval]
  | not f ih =>
    intro pos
    cases pos <;> simp [nnf, eval, ih]
  | and f g ihf ihg =>
    intro pos
    cases pos
    · simp only [nnf, eval, ihf, ihg, Bool.false_eq_true, ite_false]
      cases eval env f <;> cases eval env g <;> rfl
    · simp [nnf, eval, ihf, ihg]
  | or f g ihf ihg =>
    intro pos
    cases pos
    · simp only [nnf, eval, ihf, ihg, Bool.false_eq_true, ite_false]
      cases eval env f <;> cases eval env g <;> rfl
    · simp [nnf, eval, ihf, ihg]

/-- The negation normal form has the same truth value as the original formula in
every environment. -/
theorem toNNF_eval (env : Nat → Bool) (f : Formula) : eval env (toNNF f) = eval env f := by
  unfold toNNF
  rw [nnf_eval env f true]
  simp

/-- Every output of the polarity-carrying conversion is in negation normal form. -/
theorem nnf_isNNF (f : Formula) : ∀ pos : Bool, isNNF (nnf pos f) = true := by
  induction f with
  | var x => intro pos; cases pos <;> simp [nnf, isNNF]
  | not f ih =>
    intro pos
    simp only [nnf]
    exact ih _
  | and f g ihf ihg =>
    intro pos
    cases pos <;> simp [nnf, isNNF, ihf, ihg]
  | or f g ihf ihg =>
    intro pos
    cases pos <;> simp [nnf, isNNF, ihf, ihg]

/-- The output of the conversion is in negation normal form. -/
theorem toNNF_isNNF (f : Formula) : isNNF (toNNF f) = true := by
  unfold toNNF
  exact nnf_isNNF f true
