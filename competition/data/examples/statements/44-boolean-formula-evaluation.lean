/-
Propositional formulas, their evaluation, and negation normal form.

A formula is built from propositional variables (natural number indices), negation,
conjunction and disjunction. An environment assigns a Boolean value to every
variable, and `eval` computes the truth value of a formula in an environment.

A formula is in negation normal form (NNF) when negations are applied only
directly to variables. `toNNF` converts any formula into an equivalent formula in
negation normal form, by pushing negations inward with De Morgan's laws and
removing double negations. The conversion works by carrying a polarity flag down
the tree: under a negation the polarity is flipped and the connectives are
exchanged.

The theorems ask us to check that the conversion preserves the meaning of a
formula in every environment, and that its output is really in negation normal
form.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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

/-- The negation normal form has the same truth value as the original formula in
every environment. -/
theorem toNNF_eval (env : Nat → Bool) (f : Formula) : eval env (toNNF f) = eval env f := sorry

/-- The output of the conversion is in negation normal form. -/
theorem toNNF_isNNF (f : Formula) : isNNF (toNNF f) = true := sorry
