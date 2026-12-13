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

/-- A value of type `nat` is a numeric value. -/
theorem nat_canonical {v : Term} (h : HasType v .nat) (hv : IsValue v) : NumVal v := by
  cases hv with
  | tru => cases h
  | fls => cases h
  | num hn => exact hn

/-- A value of type `bool` is one of the two boolean constants. -/
theorem bool_canonical {v : Term} (h : HasType v .bool) (hv : IsValue v) :
    v = .tru ∨ v = .fls := by
  cases hv with
  | tru => exact Or.inl rfl
  | fls => exact Or.inr rfl
  | num hn =>
    cases hn with
    | zero => cases h
    | succ _ => cases h

/-- Progress: a well-typed term is a value or can take a reduction step. -/
theorem progress {t : Term} {T : Ty} (h : HasType t T) :
    IsValue t ∨ ∃ t', Step t t' := by
  induction h with
  | tru => exact Or.inl IsValue.tru
  | fls => exact Or.inl IsValue.fls
  | zero => exact Or.inl (IsValue.num NumVal.zero)
  | succ ht ih =>
    rcases ih with hv | ⟨t', hs⟩
    · exact Or.inl (IsValue.num (NumVal.succ (nat_canonical ht hv)))
    · exact Or.inr ⟨_, Step.succ hs⟩
  | pred ht ih =>
    rcases ih with hv | ⟨t', hs⟩
    · have hn := nat_canonical ht hv
      cases hn with
      | zero => exact Or.inr ⟨_, Step.predZero⟩
      | succ hn' => exact Or.inr ⟨_, Step.predSucc hn'⟩
    · exact Or.inr ⟨_, Step.pred hs⟩
  | isZero ht ih =>
    rcases ih with hv | ⟨t', hs⟩
    · have hn := nat_canonical ht hv
      cases hn with
      | zero => exact Or.inr ⟨_, Step.isZeroZero⟩
      | succ hn' => exact Or.inr ⟨_, Step.isZeroSucc hn'⟩
    · exact Or.inr ⟨_, Step.isZero hs⟩
  | ite hc ha hb ihc _ _ =>
    rcases ihc with hv | ⟨c', hs⟩
    · rcases bool_canonical hc hv with rfl | rfl
      · exact Or.inr ⟨_, Step.ifTrue⟩
      · exact Or.inr ⟨_, Step.ifFalse⟩
    · exact Or.inr ⟨_, Step.ite hs⟩

/-- Preservation: a reduction step keeps the type of a well-typed term. -/
theorem preservation {t t' : Term} {T : Ty} (h : HasType t T) (hs : Step t t') :
    HasType t' T := by
  induction hs generalizing T with
  | ifTrue =>
    cases h with
    | ite _ ha _ => exact ha
  | ifFalse =>
    cases h with
    | ite _ _ hb => exact hb
  | ite _ ih =>
    cases h with
    | ite hc ha hb => exact HasType.ite (ih hc) ha hb
  | succ _ ih =>
    cases h with
    | succ ht => exact HasType.succ (ih ht)
  | predZero => cases h with
    | pred _ => exact HasType.zero
  | predSucc _ =>
    cases h with
    | pred ht =>
      cases ht with
      | succ hn => exact hn
  | pred _ ih =>
    cases h with
    | pred ht => exact HasType.pred (ih ht)
  | isZeroZero => cases h with
    | isZero _ => exact HasType.tru
  | isZeroSucc _ =>
    cases h with
    | isZero _ => exact HasType.fls
  | isZero _ ih =>
    cases h with
    | isZero ht => exact HasType.isZero (ih ht)

/-- Well-typed terms never get stuck: after any number of reduction steps, the
term is either a value or can still take a step. -/
theorem never_stuck {t t' : Term} {T : Ty} (h : HasType t T) (hs : Steps t t') :
    IsValue t' ∨ ∃ u, Step t' u := by
  induction hs with
  | refl t =>
    exact progress h
  | step s _ ih =>
    exact ih (preservation h s)
