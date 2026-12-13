/-!
Index of the maximum of a nonempty array: complete proofs.

This file has the same definitions and theorem statements as the statements
file. The loop is correct because of an invariant on the pair (current index,
best position): every entry before the current index is at most the best entry,
and every entry before the best position is strictly smaller than it. A strict
comparison when a new best is chosen keeps the first occurrence of the maximum.

The helper `valAt` reads an entry with a default value outside the array; it is
used only inside the proofs, and it agrees with `a[j]` on valid indices.
-/

/-- Loop that scans the array from index `i` on, keeping the position `best` of the
largest entry seen so far. An entry replaces the current best only if it is
strictly larger. The loop stops at the end of the array. -/
def argMaxLoop (a : Array Nat) (i best : Nat) (hbest : best < a.size) : Nat :=
  if h : i < a.size then
    if a[best] < a[i] then argMaxLoop a (i + 1) i h
    else argMaxLoop a (i + 1) best hbest
  else best
termination_by a.size - i
decreasing_by
  all_goals omega

/-- Position of the first largest entry of a nonempty array of naturals. -/
def argMax (a : Array Nat) (h : 0 < a.size) : Nat :=
  argMaxLoop a 1 0 h

/-- Reads entry `j` of the array, with the value `0` outside the array. Used only
in proofs, to state comparisons at indices that may be out of range. -/
def valAt (a : Array Nat) (j : Nat) : Nat :=
  if h : j < a.size then a[j] else 0

/-- On valid indices, the helper reading function agrees with the array access. -/
theorem valAt_eq (a : Array Nat) (j : Nat) (hj : j < a.size) : valAt a j = a[j] := by
  unfold valAt
  simp [hj]

/-- Loop invariant for the scan: the current index is within the array, the best
position precedes the current index, every entry before the current index is at
most the best entry, and every entry before the best position is strictly
smaller than the best entry. -/
def AInv (a : Array Nat) (i best : Nat) : Prop :=
  i ≤ a.size ∧ best < i ∧
    (∀ j, j < i → valAt a j ≤ valAt a best) ∧
    (∀ j, j < best → valAt a j < valAt a best)

/-- Correctness of the scan: under the invariant, the loop returns a valid position
which is a maximum, and every earlier entry is strictly smaller. -/
theorem argMaxLoop_correct (a : Array Nat) (i best : Nat) (hbest : best < a.size)
    (hinv : AInv a i best) :
    argMaxLoop a i best hbest < a.size ∧
    (∀ j, j < a.size → valAt a j ≤ valAt a (argMaxLoop a i best hbest)) ∧
    (∀ j, j < a.size → j < argMaxLoop a i best hbest →
      valAt a j < valAt a (argMaxLoop a i best hbest)) := by
  obtain ⟨hle, hlt, h1, h2⟩ := hinv
  rw [argMaxLoop]
  split
  · rename_i h
    have hvi : valAt a i = a[i] := valAt_eq a i h
    have hvb : valAt a best = a[best] := valAt_eq a best hbest
    split
    · rename_i hc
      have hlt' : valAt a best < valAt a i := by
        rw [hvb, hvi]
        exact hc
      apply argMaxLoop_correct a (i + 1) i h
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji
          exact Nat.le_refl _
        · have := h1 j (by omega)
          omega
      · intro j hj
        have := h1 j hj
        omega
    · rename_i hc
      have hle' : valAt a i ≤ valAt a best := by
        rw [hvb, hvi]
        omega
      apply argMaxLoop_correct a (i + 1) best hbest
      refine ⟨by omega, by omega, ?_, h2⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji
          exact hle'
        · exact h1 j (by omega)
  · rename_i h
    have hi : i = a.size := by omega
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      exact h1 j (by omega)
    · intro j hj hjb
      exact h2 j hjb
termination_by a.size - i
decreasing_by
  all_goals omega

/-- The scan from index `1` with position `0` satisfies the three guarantees for
the returned position. -/
theorem argMax_spec (a : Array Nat) (h : 0 < a.size) :
    argMax a h < a.size ∧
    (∀ j, j < a.size → valAt a j ≤ valAt a (argMax a h)) ∧
    (∀ j, j < a.size → j < argMax a h → valAt a j < valAt a (argMax a h)) :=
  argMaxLoop_correct a 1 0 h ⟨h, by omega, fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact Nat.le_refl _, fun j hj => by omega⟩

/-- The returned position is a valid index of the array. -/
theorem argMax_lt (a : Array Nat) (h : 0 < a.size) : argMax a h < a.size :=
  (argMax_spec a h).1

/-- No entry of the array is larger than the entry at the returned position. -/
theorem argMax_ge (a : Array Nat) (h : 0 < a.size) (hr : argMax a h < a.size)
    (j : Nat) (hj : j < a.size) : a[j] ≤ a[argMax a h]'hr := by
  have key := (argMax_spec a h).2.1 j hj
  rw [valAt_eq a j hj, valAt_eq a (argMax a h) hr] at key
  exact key

/-- If several entries share the maximum, the returned position is the smallest one:
every entry before it is strictly smaller than the maximum. -/
theorem argMax_first (a : Array Nat) (h : 0 < a.size) (hr : argMax a h < a.size)
    (j : Nat) (hj : j < a.size) (hjr : j < argMax a h) : a[j] < a[argMax a h]'hr := by
  have key := (argMax_spec a h).2.2 j hj hjr
  rw [valAt_eq a j hj, valAt_eq a (argMax a h) hr] at key
  exact key
