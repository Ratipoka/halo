/-!
# Linear search (complete proofs)

Same definitions and theorem statements as the statements file, now proved.

Both guarantees come from two facts about the scan started at an arbitrary
position `i`. Each is proved by induction on the number `n = a.size - i` of
positions still to be scanned:

- if the scan returns `some i'`, then `i'` is a matching position, at least `i`,
  and all positions from `i` up to `i'` fail the predicate;
- if the scan returns `none`, every position from `i` onwards fails the predicate.

The starting position `0` then gives the theorems.
-/

/-- Scan the array `a` from position `i` onwards and return the index of the first
position where the predicate `p` holds. Positions past the end of the array are
never examined, and the result is `none` when the scan reaches the end. -/
def linearSearchFrom (p : Nat → Bool) (a : Array Nat) (i : Nat) : Option Nat :=
  if h : i < a.size then
    if p a[i] then some i else linearSearchFrom p a (i + 1)
  else none
termination_by a.size - i
decreasing_by omega

/-- Return the index of the first element of the array `a` that satisfies the
predicate `p`, or `none` if no element satisfies it. -/
def linearSearch (p : Nat → Bool) (a : Array Nat) : Option Nat :=
  linearSearchFrom p a 0

/-- If the scan from position `i` returns `none`, the predicate fails on every
position from `i` up to the end of the array. -/
theorem linearSearchFrom_none_aux (p : Nat → Bool) (a : Array Nat) (n : Nat) :
    ∀ (i : Nat), a.size - i = n → linearSearchFrom p a i = none →
      ∀ (j : Nat) (hj : j < a.size), i ≤ j → p a[j] = false := by
  induction n with
  | zero =>
    intro i hn _ j hj hij
    exfalso
    omega
  | succ n ih =>
    intro i hn h j hj hij
    by_cases hi : i < a.size
    · rw [linearSearchFrom] at h
      simp only [hi, ↓reduceDIte] at h
      split at h
      · cases h
      · rename_i hp
        have hp' : p a[i] = false := by simpa using hp
        rcases Nat.eq_or_lt_of_le hij with heq | hlt
        · subst heq
          exact hp'
        · exact ih (i + 1) (by omega) h j hj (by omega)
    · exfalso
      omega

/-- If the scan from position `i` returns `some i'`, then `i'` is a matching position
at or after `i`, and every position from `i` up to `i'` fails the predicate. -/
theorem linearSearchFrom_some_aux (p : Nat → Bool) (a : Array Nat) (n : Nat) :
    ∀ (i i' : Nat), a.size - i = n → linearSearchFrom p a i = some i' →
      ∃ hi : i' < a.size, i ≤ i' ∧ p a[i'] = true ∧
        ∀ (j : Nat) (hj : j < i'), i ≤ j → p (a[j]'(Nat.lt_trans hj hi)) = false := by
  induction n with
  | zero =>
    intro i i' hn h
    exfalso
    have hi : ¬ i < a.size := by omega
    rw [linearSearchFrom] at h
    simp only [hi, ↓reduceDIte] at h
    cases h
  | succ n ih =>
    intro i i' hn h
    by_cases hi : i < a.size
    · rw [linearSearchFrom] at h
      simp only [hi, ↓reduceDIte] at h
      split at h
      · rename_i hp
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨hi, Nat.le_refl _, hp, fun j hj hij => absurd hij (by omega)⟩
      · rename_i hp
        have hp' : p a[i] = false := by simpa using hp
        obtain ⟨hi', hle, hpi', hall⟩ := ih (i + 1) i' (by omega) h
        refine ⟨hi', by omega, hpi', fun j hj hij => ?_⟩
        rcases Nat.eq_or_lt_of_le hij with heq | hlt
        · subst heq
          exact hp'
        · exact hall j hj (by omega)
    · exfalso
      rw [linearSearchFrom] at h
      simp only [hi, ↓reduceDIte] at h
      cases h

/-- If the search returns an index `i`, then `i` is a valid index of `a`, the
element at `i` satisfies the predicate, and every element before `i` does not. -/
theorem linearSearch_some (p : Nat → Bool) (a : Array Nat) (i : Nat)
    (h : linearSearch p a = some i) :
    ∃ hi : i < a.size, p a[i] = true ∧
      ∀ (j : Nat) (hj : j < i), p (a[j]'(Nat.lt_trans hj hi)) = false := by
  obtain ⟨hi, _, hp, hall⟩ := linearSearchFrom_some_aux p a a.size 0 i (by omega) h
  exact ⟨hi, hp, fun j hj => hall j hj (Nat.zero_le _)⟩

/-- If the search returns `none`, then the predicate fails on every element of the
array. -/
theorem linearSearch_none (p : Nat → Bool) (a : Array Nat)
    (h : linearSearch p a = none) :
    ∀ (i : Nat) (hi : i < a.size), p a[i] = false :=
  fun i hi => linearSearchFrom_none_aux p a a.size 0 (by omega) h i hi (Nat.zero_le _)
