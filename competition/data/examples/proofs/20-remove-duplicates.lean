/-
  Example 20: Remove Duplicates (proofs)

  Same definition and statements as the statements file, with complete proofs,
  including the termination argument of `dedup`. The helpers below give a
  strong induction principle on the length of a list and the unfolding
  equation for `dedup` on a cons cell.
-/

/-- Remove repeated natural numbers from a list, keeping only the first occurrence of each value. -/
def dedup (xs : List Nat) : List Nat :=
  match xs with
  | [] => []
  | x :: rest => x :: dedup (rest.filter (fun y => y != x))
termination_by xs.length
decreasing_by
  all_goals simp
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Strong induction on the length of a list of natural numbers. -/
theorem list_strong_ind (P : List Nat → Prop)
    (h : ∀ xs : List Nat, (∀ ys : List Nat, ys.length < xs.length → P ys) → P xs) :
    ∀ xs : List Nat, P xs := by
  have key : ∀ n : Nat, ∀ xs : List Nat, xs.length ≤ n → P xs := by
    intro n
    induction n with
    | zero =>
      intro xs hxs
      apply h
      intro ys hys
      exact absurd hys (by omega)
    | succ n ih =>
      intro xs hxs
      apply h
      intro ys hys
      exact ih ys (by omega)
  intro xs
  exact key xs.length xs (Nat.le_refl _)

/-- Unfolding `dedup` on a non-empty list. -/
theorem dedup_cons (y : Nat) (rest : List Nat) :
    dedup (y :: rest) = y :: dedup (rest.filter (fun z => z != y)) := by
  rw [dedup]

/-- A value occurs in the result of `dedup` exactly when it occurs in the input. -/
theorem mem_dedup (x : Nat) (xs : List Nat) : x ∈ dedup xs ↔ x ∈ xs := by
  refine list_strong_ind (fun xs => x ∈ dedup xs ↔ x ∈ xs) ?_ xs
  intro xs ih
  cases xs with
  | nil => simp [dedup]
  | cons y rest =>
    have hlt : (rest.filter (fun z => z != y)).length < (y :: rest).length := by
      have := List.length_filter_le (fun z => z != y) rest
      simp only [List.length_cons]
      omega
    have ih' : x ∈ dedup (rest.filter (fun z => z != y)) ↔
        x ∈ rest.filter (fun z => z != y) :=
      ih _ hlt
    rw [dedup_cons]
    by_cases h : x = y
    · subst h
      simp
    · simp [h, ih', List.mem_filter]

/-- The result of `dedup` contains no value twice. -/
theorem dedup_nodup (xs : List Nat) : (dedup xs).Nodup := by
  refine list_strong_ind (fun xs => (dedup xs).Nodup) ?_ xs
  intro xs ih
  cases xs with
  | nil => simp [dedup]
  | cons y rest =>
    have hlt : (rest.filter (fun z => z != y)).length < (y :: rest).length := by
      have := List.length_filter_le (fun z => z != y) rest
      simp only [List.length_cons]
      omega
    rw [dedup_cons, List.nodup_cons]
    constructor
    · intro hmem
      have hm := (mem_dedup y _).1 hmem
      rw [List.mem_filter] at hm
      simp at hm
    · exact ih _ hlt

/-- The result of `dedup` is a sublist of the input list. -/
theorem dedup_sublist (xs : List Nat) : (dedup xs).Sublist xs := by
  refine list_strong_ind (fun xs => (dedup xs).Sublist xs) ?_ xs
  intro xs ih
  cases xs with
  | nil => simp [dedup]
  | cons y rest =>
    have hlt : (rest.filter (fun z => z != y)).length < (y :: rest).length := by
      have := List.length_filter_le (fun z => z != y) rest
      simp only [List.length_cons]
      omega
    rw [dedup_cons]
    exact List.Sublist.cons_cons y ((ih _ hlt).trans List.filter_sublist)

/-- If a list has no repeated values, `dedup` leaves it unchanged. -/
theorem dedup_of_nodup (xs : List Nat) (h : xs.Nodup) : dedup xs = xs := by
  refine list_strong_ind (fun xs => xs.Nodup → dedup xs = xs) ?_ xs h
  intro xs ih hn
  cases xs with
  | nil => simp [dedup]
  | cons y rest =>
    have hlt : (rest.filter (fun z => z != y)).length < (y :: rest).length := by
      have := List.length_filter_le (fun z => z != y) rest
      simp only [List.length_cons]
      omega
    rw [List.nodup_cons] at hn
    rw [dedup_cons, ih _ hlt (hn.2.filter _)]
    congr 1
    apply List.filter_eq_self.2
    intro a ha
    simp only [bne_iff_ne, ne_eq]
    intro heq
    subst heq
    exact hn.1 ha

/-- Removing repetitions a second time changes nothing. -/
theorem dedup_idempotent (xs : List Nat) : dedup (dedup xs) = dedup xs :=
  dedup_of_nodup (dedup xs) (dedup_nodup xs)
