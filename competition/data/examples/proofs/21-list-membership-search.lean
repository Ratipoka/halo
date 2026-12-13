/-
  Example 21: List Membership Search (proofs)

  Same definition and statements as the statements file, with complete proofs
  that the returned position is the first occurrence and that `none` means
  absence.
-/

/-- Return the position of the first occurrence of `x` in the list, or `none` if `x` does not occur. -/
def indexOf (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if y = x then some 0 else (indexOf x ys).map (· + 1)

/-- A returned position holds the searched value, and no earlier position holds it. -/
theorem indexOf_some (x : Nat) (xs : List Nat) (i : Nat) (h : indexOf x xs = some i) :
    xs[i]? = some x ∧ ∀ j, j < i → xs[j]? ≠ some x := by
  induction xs generalizing i with
  | nil => simp [indexOf] at h
  | cons y ys ih =>
    by_cases hy : y = x
    · have hi : i = 0 := by
        simp [indexOf, hy] at h
        omega
      subst hi
      refine ⟨by simp [hy], fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · have h' : (indexOf x ys).map (· + 1) = some i := by
        simpa [indexOf, hy] using h
      cases hk : indexOf x ys with
      | none => simp [hk] at h'
      | some k =>
        simp [hk] at h'
        subst h'
        obtain ⟨h1, h2⟩ := ih k hk
        refine ⟨by simpa using h1, fun j hj => ?_⟩
        cases j with
        | zero => simp [hy]
        | succ j => simpa using h2 j (by omega)

/-- `indexOf` finds nothing exactly when the value does not occur in the list. -/
theorem indexOf_eq_none_iff (x : Nat) (xs : List Nat) : indexOf x xs = none ↔ x ∉ xs := by
  induction xs with
  | nil => simp [indexOf]
  | cons y ys ih =>
    by_cases hy : y = x
    · subst hy
      simp [indexOf]
    · simp [indexOf, hy, ih]
      intro _ heq
      exact hy heq.symm
