/-!
# Simple type soundness

A small language with booleans and natural numbers, in the style of the
"arith + bool" language of Pierce's *Types and Programming Languages*.

The file defines:
* untyped terms `Term`, a typing relation `HasType`,
* values `IsValue` (booleans and numerals), and a small-step reduction relation
  `Step`, together with its reflexive-transitive closure `Steps`.

To be proven:
* **Progress**: a well-typed term is either a value or can take a reduction step,
* **Preservation**: reducing a well-typed term yields a term of the same type,
* **Never stuck**: starting from a well-typed term, any sequence of reduction steps
  ends either in a value or in a term that can still step.
-/

/-- The types of the language: booleans and natural numbers. -/
inductive Ty where
  | bool
  | nat
  deriving DecidableEq

/-- Untyped terms: boolean constants, numerals built from `zero` and `succ`,
predecessor, zero-test, and conditionals. -/
inductive Term where
  | tru
  | fls
  | zero
  | succ : Term → Term
  | pred : Term → Term
  | isZero : Term → Term
  | ite : Term → Term → Term → Term

/-- The typing relation: `HasType t T` says that `t` has type `T` under the usual
rules for the constructors. -/
inductive HasType : Term → Ty → Prop where
  | tru : HasType .tru .bool
  | fls : HasType .fls .bool
  | zero : HasType .zero .nat
  | succ {t : Term} : HasType t .nat → HasType (.succ t) .nat
  | pred {t : Term} : HasType t .nat → HasType (.pred t) .nat
  | isZero {t : Term} : HasType t .nat → HasType (.isZero t) .bool
  | ite {c a b : Term} {T : Ty} :
      HasType c .bool → HasType a T → HasType b T → HasType (.ite c a b) T

/-- Numeric values: the numerals `zero`, `succ zero`, `succ (succ zero)`, and so on. -/
inductive NumVal : Term → Prop where
  | zero : NumVal .zero
  | succ {t : Term} : NumVal t → NumVal (.succ t)

/-- Values: the two boolean constants and the numeric values. -/
inductive IsValue : Term → Prop where
  | tru : IsValue .tru
  | fls : IsValue .fls
  | num {t : Term} : NumVal t → IsValue t

/-- Small-step reduction: `Step t t'` means that `t` evaluates to `t'` in one step. -/
inductive Step : Term → Term → Prop where
  | ifTrue {t e : Term} : Step (.ite .tru t e) t
  | ifFalse {t e : Term} : Step (.ite .fls t e) e
  | ite {c c' t e : Term} : Step c c' → Step (.ite c t e) (.ite c' t e)
  | succ {t t' : Term} : Step t t' → Step (.succ t) (.succ t')
  | predZero : Step (.pred .zero) .zero
  | predSucc {nv : Term} : NumVal nv → Step (.pred (.succ nv)) nv
  | pred {t t' : Term} : Step t t' → Step (.pred t) (.pred t')
  | isZeroZero : Step (.isZero .zero) .tru
  | isZeroSucc {nv : Term} : NumVal nv → Step (.isZero (.succ nv)) .fls
  | isZero {t t' : Term} : Step t t' → Step (.isZero t) (.isZero t')

/-- Zero or more reduction steps. -/
inductive Steps : Term → Term → Prop where
  | refl (t : Term) : Steps t t
  | step {t u v : Term} : Step t u → Steps u v → Steps t v

/-- Progress: a well-typed term is a value or can take a reduction step. -/
theorem progress {t : Term} {T : Ty} (h : HasType t T) :
    IsValue t ∨ ∃ t', Step t t' := by sorry

/-- Preservation: a reduction step keeps the type of a well-typed term. -/
theorem preservation {t t' : Term} {T : Ty} (h : HasType t T) (hs : Step t t') :
    HasType t' T := by sorry

/-- Well-typed terms never get stuck: after any number of reduction steps, the
term is either a value or can still take a step. -/
theorem never_stuck {t t' : Term} {T : Ty} (h : HasType t T) (hs : Steps t t') :
    IsValue t' ∨ ∃ u, Step t' u := by sorry
