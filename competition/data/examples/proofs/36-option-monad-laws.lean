/-!
Monad laws for a custom option type: complete proofs.

This file has the same definitions and theorem statements as the statements
file. The laws are checked by case analysis on the monadic value: in each case
both sides reduce to the same constructor by the defining equations of `bind`,
so the proofs are closed by reduction or by simplification.
-/

/-- A natural number that may be absent. `nothing` represents the absence of a
value, and `just n` carries the value `n`. -/
inductive Maybe where
  | nothing : Maybe
  | just : Nat → Maybe

/-- Wraps a natural number as a present value. -/
def Maybe.pure (x : Nat) : Maybe := Maybe.just x

/-- Sequences a computation: if the value is present, the function is applied to it;
otherwise the absence is propagated. -/
def Maybe.bind : Maybe → (Nat → Maybe) → Maybe
  | Maybe.nothing, _ => Maybe.nothing
  | Maybe.just x, f => f x

/-- Applies a function to a present value, leaving absence unchanged. -/
def Maybe.map (f : Nat → Nat) (m : Maybe) : Maybe :=
  Maybe.bind m (fun x => Maybe.pure (f x))

/-- Left identity: binding a wrapped value is the same as applying the function to it. -/
theorem maybe_bind_pure_left (x : Nat) (f : Nat → Maybe) :
    Maybe.bind (Maybe.pure x) f = f x := rfl

/-- Right identity: binding with `pure` does not change the value. -/
theorem maybe_bind_pure_right (m : Maybe) : Maybe.bind m Maybe.pure = m := by
  cases m with
  | nothing => rfl
  | just x => rfl

/-- Associativity: chaining two bindings can be grouped in either way. -/
theorem maybe_bind_assoc (m : Maybe) (f g : Nat → Maybe) :
    Maybe.bind (Maybe.bind m f) g = Maybe.bind m (fun x => Maybe.bind (f x) g) := by
  cases m with
  | nothing => rfl
  | just x => rfl

/-- Mapping a function over a present value gives a present value of the result. -/
theorem maybe_map_just (f : Nat → Nat) (x : Nat) :
    Maybe.map f (Maybe.just x) = Maybe.just (f x) := rfl

/-- Mapping a function over an absent value gives an absent value. -/
theorem maybe_map_nothing (f : Nat → Nat) : Maybe.map f Maybe.nothing = Maybe.nothing := rfl
