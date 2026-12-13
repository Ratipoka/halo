/-!
# A well-typed expression language

This file defines a small expression language over natural numbers and booleans
in two styles.

1. A *typed* version, `Expr t`, where the Lean index `t : Ty` is the object type
   of the expression. Only well-typed expressions can be built, and the
   evaluator `Expr.eval` returns a value of the Lean type `t.denote` directly,
   so it never fails.
2. An *untyped* version, `UExpr`, with a runtime evaluator `evalU` that returns
   `none` on ill-typed operations, and a type checker `typeCheck`.

To be proven:
* the typed evaluator agrees with the untyped evaluator on the erasure of every
  well-typed expression (in particular it never fails),
* if the type checker accepts an untyped expression with type `t`, then the
  untyped evaluator returns a value of type `t`.
-/

/-- The object types of the language: natural numbers and booleans. -/
inductive Ty where
  | nat
  | bool
  deriving DecidableEq, Repr

/-- The Lean type of the values of an object type. -/
abbrev Ty.denote : Ty → Type
  | .nat => Nat
  | .bool => Bool

/-- Well-typed expressions, indexed by the type of the value they produce. Only
expressions that respect the typing rules can be constructed. -/
inductive Expr : Ty → Type where
  | natLit : Nat → Expr .nat
  | boolLit : Bool → Expr .bool
  | add : Expr .nat → Expr .nat → Expr .nat
  | eq : Expr .nat → Expr .nat → Expr .bool
  | ite : {t : Ty} → Expr .bool → Expr t → Expr t → Expr t

/-- Evaluate a well-typed expression. The result has the Lean type denoted by the
index, so there is no failure case to handle. -/
def Expr.eval {t : Ty} : Expr t → t.denote
  | .natLit n => n
  | .boolLit b => b
  | .add a b => a.eval + b.eval
  | .eq a b => decide (a.eval = b.eval)
  | .ite c a b => if c.eval then a.eval else b.eval

/-- Untyped expressions, as they might come out of a parser before type checking. -/
inductive UExpr where
  | natLit : Nat → UExpr
  | boolLit : Bool → UExpr
  | add : UExpr → UExpr → UExpr
  | eq : UExpr → UExpr → UExpr
  | ite : UExpr → UExpr → UExpr → UExpr

/-- Runtime values of the untyped language. -/
inductive Val where
  | nat : Nat → Val
  | bool : Bool → Val

/-- The object type of a runtime value. -/
def Val.ty : Val → Ty
  | .nat _ => .nat
  | .bool _ => .bool

/-- Untyped evaluation. It returns `none` when an operation receives a value of the
wrong kind. -/
def evalU : UExpr → Option Val
  | .natLit n => some (.nat n)
  | .boolLit b => some (.bool b)
  | .add a b =>
    match evalU a, evalU b with
    | some (.nat m), some (.nat n) => some (.nat (m + n))
    | _, _ => none
  | .eq a b =>
    match evalU a, evalU b with
    | some (.nat m), some (.nat n) => some (.bool (decide (m = n)))
    | _, _ => none
  | .ite c a b =>
    match evalU c with
    | some (.bool true) => evalU a
    | some (.bool false) => evalU b
    | _ => none

/-- Type checking for untyped expressions. It returns the object type of the
expression, or `none` if the expression is ill-typed. -/
def typeCheck : UExpr → Option Ty
  | .natLit _ => some .nat
  | .boolLit _ => some .bool
  | .add a b =>
    match typeCheck a, typeCheck b with
    | some .nat, some .nat => some .nat
    | _, _ => none
  | .eq a b =>
    match typeCheck a, typeCheck b with
    | some .nat, some .nat => some .bool
    | _, _ => none
  | .ite c a b =>
    match typeCheck c, typeCheck a, typeCheck b with
    | some .bool, some .nat, some .nat => some .nat
    | some .bool, some .bool, some .bool => some .bool
    | _, _, _ => none

/-- Forget the type index of a typed expression, obtaining the untyped expression
with the same shape. -/
def Expr.erase {t : Ty} : Expr t → UExpr
  | .natLit n => .natLit n
  | .boolLit b => .boolLit b
  | .add a b => .add a.erase b.erase
  | .eq a b => .eq a.erase b.erase
  | .ite c a b => .ite c.erase a.erase b.erase

/-- Turn a typed result of type `t.denote` into a runtime value. -/
def toVal : (t : Ty) → t.denote → Val
  | .nat, n => .nat n
  | .bool, b => .bool b

/-- A runtime value of object type `nat` is a natural number. -/
theorem Val.exists_nat {v : Val} (h : v.ty = .nat) : ∃ m, v = .nat m := by
  cases v with
  | nat m => exact ⟨m, rfl⟩
  | bool b => simp [Val.ty] at h

/-- A runtime value of object type `bool` is a boolean. -/
theorem Val.exists_bool {v : Val} (h : v.ty = .bool) : ∃ b, v = .bool b := by
  cases v with
  | nat m => simp [Val.ty] at h
  | bool b => exact ⟨b, rfl⟩

/-- The untyped evaluator, run on the erasure of a well-typed expression, returns
exactly the value computed by the typed evaluator. In particular it never fails. -/
theorem eval_erase {t : Ty} (e : Expr t) :
    evalU e.erase = some (toVal t e.eval) := by
  induction e with
  | natLit n => simp [Expr.erase, evalU, Expr.eval, toVal]
  | boolLit b => simp [Expr.erase, evalU, Expr.eval, toVal]
  | add a b iha ihb =>
    simp only [Expr.erase, evalU, iha, ihb, Expr.eval, toVal]
  | eq a b iha ihb =>
    simp only [Expr.erase, evalU, iha, ihb, Expr.eval, toVal]
  | ite c a b ihc iha ihb =>
    simp only [Expr.erase, evalU, ihc]
    cases hb : c.eval <;> simp [Expr.eval, toVal, hb, iha, ihb]

/-- If the type checker accepts an untyped expression with type `t`, the untyped
evaluator produces a value of type `t`. -/
theorem typeCheck_sound (e : UExpr) (t : Ty) (h : typeCheck e = some t) :
    ∃ v : Val, evalU e = some v ∧ v.ty = t := by
  induction e generalizing t with
  | natLit n =>
    simp only [typeCheck, Option.some.injEq] at h
    subst h
    exact ⟨.nat n, by simp [evalU], rfl⟩
  | boolLit b =>
    simp only [typeCheck, Option.some.injEq] at h
    subst h
    exact ⟨.bool b, by simp [evalU], rfl⟩
  | add a b iha ihb =>
    simp only [typeCheck] at h
    split at h
    · rename_i ha hb
      obtain ⟨va, hva, hta⟩ := iha _ ha
      obtain ⟨vb, hvb, htb⟩ := ihb _ hb
      obtain ⟨m, rfl⟩ := Val.exists_nat hta
      obtain ⟨n, rfl⟩ := Val.exists_nat htb
      cases h
      exact ⟨.nat (m + n), by simp [evalU, hva, hvb], rfl⟩
    · cases h
  | eq a b iha ihb =>
    simp only [typeCheck] at h
    split at h
    · rename_i ha hb
      obtain ⟨va, hva, hta⟩ := iha _ ha
      obtain ⟨vb, hvb, htb⟩ := ihb _ hb
      obtain ⟨m, rfl⟩ := Val.exists_nat hta
      obtain ⟨n, rfl⟩ := Val.exists_nat htb
      cases h
      exact ⟨.bool (decide (m = n)), by simp [evalU, hva, hvb], rfl⟩
    · cases h
  | ite c a b ihc iha ihb =>
    simp only [typeCheck] at h
    split at h
    · rename_i hc ha hb
      obtain ⟨vc, hvc, htc⟩ := ihc _ hc
      obtain ⟨bc, rfl⟩ := Val.exists_bool htc
      cases h
      cases bc
      · obtain ⟨vb, hvb, htb⟩ := ihb _ hb
        exact ⟨vb, by simp [evalU, hvc, hvb], htb⟩
      · obtain ⟨va, hva, hta⟩ := iha _ ha
        exact ⟨va, by simp [evalU, hvc, hva], hta⟩
    · rename_i hc ha hb
      obtain ⟨vc, hvc, htc⟩ := ihc _ hc
      obtain ⟨bc, rfl⟩ := Val.exists_bool htc
      cases h
      cases bc
      · obtain ⟨vb, hvb, htb⟩ := ihb _ hb
        exact ⟨vb, by simp [evalU, hvc, hvb], htb⟩
      · obtain ⟨va, hva, hta⟩ := iha _ ha
        exact ⟨va, by simp [evalU, hvc, hva], hta⟩
    · cases h
