/-
  Example 26: Interleave Two Lists (proofs)

  Same definition and statements as the statements file, with complete proofs,
  including the termination argument. The helpers compute the interleaving of
  two non-empty lists and track both even and odd positions together.
-/

/-- Alternate the elements of two lists, starting with the first; leftover elements of the longer list are appended. -/
def interleave (xs ys : List Nat) : List Nat :=
  match xs with
  | [] => ys
  | x :: xs' => x :: interleave ys xs'
termination_by xs.length + ys.length
decreasing_by
  all_goals simp
  all_goals omega

/-- Interleaving two non-empty lists takes the heads first, then continues with the tails. -/
theorem interleave_cons_cons (x y : Nat) (xs ys : List Nat) :
    interleave (x :: xs) (y :: ys) = x :: y :: interleave xs ys := by
  simp [interleave]

/-- The interleaved list has as many elements as the two inputs together. -/
theorem interleave_length (xs ys : List Nat) :
    (interleave xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [interleave]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interleave]
    | cons y ys =>
      rw [interleave_cons_cons]
      simp only [List.length_cons, List.length_cons] at ih ⊢
      simp [ih]
      omega

/-- The interleaved list uses exactly the elements of the two inputs, in some order. -/
theorem interleave_perm (xs ys : List Nat) :
    (interleave xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [interleave]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interleave]
    | cons y ys =>
      rw [interleave_cons_cons, List.cons_append]
      exact (List.Perm.cons x (List.Perm.cons y (ih ys))).trans
        (List.Perm.cons x List.perm_middle.symm)

/-- Positions of an interleaving of equal-length lists: even positions hold the first list, odd positions the second. -/
theorem interleave_positions (xs ys : List Nat) (h : xs.length = ys.length) :
    ∀ i, (interleave xs ys)[2 * i]? = xs[i]? ∧ (interleave xs ys)[2 * i + 1]? = ys[i]? := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro i; simp [interleave]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rw [interleave_cons_cons]
      have h' : xs.length = ys.length := by simpa using h
      intro i
      cases i with
      | zero => simp
      | succ j =>
        have hj := ih ys h' j
        have e1 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
        have e2 : 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 := by omega
        rw [e2, e1]
        simp [hj.1, hj.2]

/-- For inputs of equal length, the elements at even positions of the interleaving are the elements of the first list. -/
theorem interleave_even (xs ys : List Nat) (h : xs.length = ys.length) (i : Nat) :
    (interleave xs ys)[2 * i]? = xs[i]? :=
  (interleave_positions xs ys h i).1
