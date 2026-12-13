/-!
Monad laws for a custom option type.

`Maybe` is a type with two cases: `nothing`, meaning no value, and `just n` for a
natural number `n`. It plays the role of `Option Nat`, and we define on it the
two monad operations, `pure` (wrapping a value) and `bind` (sequencing a
computation that may fail), together with the derived `map`.

The theorems say that the three monad laws hold: `pure` is a left identity for
`bind`, it is a right identity, and `bind` is associative. They also say how `map`
acts on each case.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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
    Maybe.bind (Maybe.pure x) f = f x := sorry

/-- Right identity: binding with `pure` does not change the value. -/
theorem maybe_bind_pure_right (m : Maybe) : Maybe.bind m Maybe.pure = m := sorry

/-- Associativity: chaining two bindings can be grouped in either way. -/
theorem maybe_bind_assoc (m : Maybe) (f g : Nat → Maybe) :
    Maybe.bind (Maybe.bind m f) g = Maybe.bind m (fun x => Maybe.bind (f x) g) := sorry

/-- Mapping a function over a present value gives a present value of the result. -/
theorem maybe_map_just (f : Nat → Nat) (x : Nat) :
    Maybe.map f (Maybe.just x) = Maybe.just (f x) := sorry

/-- Mapping a function over an absent value gives an absent value. -/
theorem maybe_map_nothing (f : Nat → Nat) : Maybe.map f Maybe.nothing = Maybe.nothing := sorry
