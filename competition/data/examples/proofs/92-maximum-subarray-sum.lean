/-!
# Maximum subarray sum (Kadane's algorithm)

Given a list of integers, we want the largest sum of a non-empty contiguous block
of consecutive entries (a *subarray*). A direct method looks at all the blocks and
takes the best, which costs quadratic time. Kadane's algorithm does a single
left-to-right pass, keeping two numbers:

* `cur`: the best sum of a non-empty block that ends at the current element,
* `best`: the best sum of a non-empty block seen so far.

For each new element `x`, the best block ending there either starts at `x` or
extends the previous best block ending at the last element, so
`cur' = max x (cur + x)`, and then `best' = max best cur'`.

The theorem states that the result of Kadane's algorithm equals the maximum over
all contiguous non-empty sublists of the list, written in the quadratic form
(a list is a contiguous block of `l` when `l = pre ++ s ++ suf`). Every theorem is
proved in the matching proofs file.
-/

/-- The sum of the entries of a list of integers. -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-- One pass of Kadane's algorithm over the remaining entries. `cur` is the best sum of
a block ending at the previous entry, `best` the best sum found so far. -/
def kadaneAux : Int → Int → List Int → Int
  | _, best, [] => best
  | cur, best, x :: xs =>
    let cur' := max x (cur + x)
    kadaneAux cur' (max best cur') xs

/-- The maximum subarray sum of a list, computed by Kadane's algorithm. It is `none`
for the empty list, which has no non-empty subarray. -/
def kadane : List Int → Option Int
  | [] => none
  | x :: xs => some (kadaneAux x x xs)

/-- The sum of an append is the sum of the parts. -/
theorem sumInt_append (a b : List Int) : sumInt (a ++ b) = sumInt a + sumInt b := by
  induction a with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [List.cons_append, sumInt, ih]
    omega

/-- Invariant of Kadane's pass after a processed prefix `P` with state `cur`, `best`:
`best` bounds and attains the sums of all blocks of `P`, and `cur` bounds and
attains the sums of the blocks of `P` that end at its last entry. -/
def KInv (P : List Int) (cur best : Int) : Prop :=
  (∀ pre s suf, P = pre ++ s ++ suf → s ≠ [] → sumInt s ≤ best) ∧
    (∃ pre s suf, P = pre ++ s ++ suf ∧ s ≠ [] ∧ sumInt s = best) ∧
    (∀ pre s, P = pre ++ s → s ≠ [] → sumInt s ≤ cur) ∧
    (∃ pre s, P = pre ++ s ∧ s ≠ [] ∧ sumInt s = cur)

/-- A block of `pre ++ s` that ends at the new last entry `x` of `P ++ [x]` is
`s0 ++ [x]`, where `pre ++ s0 = P`. -/
theorem split_s (pre P s : List Int) (x : Int) (h : pre ++ s = P ++ [x]) (hs : s ≠ []) :
    ∃ s0, s = s0 ++ [x] ∧ pre ++ s0 = P := by
  rcases List.eq_nil_or_concat s with h0 | ⟨s', c, rfl⟩
  · exact absurd h0 hs
  · simp only [List.concat_eq_append] at h ⊢
    rw [← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
    have hc : c = x := by simpa using h2
    exact ⟨s', by rw [hc], h1⟩

/-- A block of `P ++ [x]` that does not end at its last entry lies inside `P`. -/
theorem split_suf (pre s suf P : List Int) (x : Int) (h : pre ++ s ++ suf = P ++ [x])
    (hsuf : suf ≠ []) : ∃ suf', pre ++ s ++ suf' = P ∧ suf = suf' ++ [x] := by
  rcases List.eq_nil_or_concat suf with h0 | ⟨suf', c, rfl⟩
  · exact absurd h0 hsuf
  · simp only [List.concat_eq_append] at h ⊢
    rw [← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
    have hc : c = x := by simpa using h2
    exact ⟨suf', h1, by rw [hc]⟩

/-- The invariant holds for the one-element prefix `[x]`. -/
theorem kinv_single (x : Int) : KInv [x] x x := by
  refine ⟨?_, ⟨[], [x], [], by simp, by simp, by simp [sumInt]⟩, ?_, ⟨[], [x], by simp, by simp, by simp [sumInt]⟩⟩
  · intro pre s suf h hs
    have hl := congrArg List.length h
    have hs1 : 0 < s.length := List.length_pos_iff.mpr hs
    simp only [List.length_append, List.length_singleton] at hl
    have hpre : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hsuf : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpre
    subst hsuf
    simp only [List.nil_append, List.append_nil] at h
    subst h
    simp [sumInt]
  · intro pre s h hs
    have hl := congrArg List.length h
    have hs1 : 0 < s.length := List.length_pos_iff.mpr hs
    simp only [List.length_append, List.length_singleton] at hl
    have hpre : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpre
    simp only [List.nil_append] at h
    subst h
    simp [sumInt]

/-- One step of Kadane's pass keeps the invariant. -/
theorem kinv_step (P : List Int) (x cur best : Int) (h : KInv P cur best) :
    KInv (P ++ [x]) (max x (cur + x)) (max best (max x (cur + x))) := by
  obtain ⟨hBU, hBA, hCU, hCA⟩ := h
  have hCA' : ∃ pre s, P ++ [x] = pre ++ s ∧ s ≠ [] ∧ sumInt s = max x (cur + x) := by
    by_cases hxc : x ≤ cur + x
    · obtain ⟨pre, s, hP, hs, hsum⟩ := hCA
      refine ⟨pre, s ++ [x], by simp [hP], by simp, ?_⟩
      rw [sumInt_append, hsum]
      simp [sumInt]
      omega
    · refine ⟨P, [x], by simp, by simp, ?_⟩
      simp [sumInt]
      omega
  have hCU' : ∀ pre s, P ++ [x] = pre ++ s → s ≠ [] → sumInt s ≤ max x (cur + x) := by
    intro pre s he hs
    obtain ⟨s0, rfl, hP⟩ := split_s pre P s x he.symm hs
    have hsum : sumInt (s0 ++ [x]) = sumInt s0 + x := by
      simp [sumInt_append, sumInt]
    rw [hsum]
    by_cases hs0 : s0 = []
    · subst hs0
      simp only [sumInt]
      omega
    · have := hCU pre s0 hP.symm hs0
      omega
  refine ⟨?_, ?_, hCU', hCA'⟩
  · intro pre s suf he hs
    by_cases hsuf : suf = []
    · subst hsuf
      simp only [List.append_nil] at he
      have hCs := hCU' pre s he hs
      have : max best (max x (cur + x)) ≥ max x (cur + x) := by omega
      omega
    · obtain ⟨suf', hP, rfl⟩ := split_suf pre s suf P x he.symm hsuf
      have := hBU pre s suf' hP.symm hs
      omega
  · by_cases hb : max x (cur + x) ≤ best
    · have e : max best (max x (cur + x)) = best := by omega
      rw [e]
      obtain ⟨pre, s, suf, hP, hs, hsum⟩ := hBA
      exact ⟨pre, s, suf ++ [x], by rw [hP]; simp [List.append_assoc], hs, hsum⟩
    · have e : max best (max x (cur + x)) = max x (cur + x) := by omega
      rw [e]
      obtain ⟨pre, s, he, hs, hsum⟩ := hCA'
      exact ⟨pre, s, [], by simp [he], hs, hsum⟩

/-- Running Kadane's pass over the remaining entries `R`, starting from a prefix `P`
with its state, returns the best block of `P ++ R`. -/
theorem kadane_loop (R : List Int) : ∀ (P : List Int) (cur best : Int), KInv P cur best →
    (∀ pre s suf, P ++ R = pre ++ s ++ suf → s ≠ [] → sumInt s ≤ kadaneAux cur best R) ∧
      (∃ pre s suf, P ++ R = pre ++ s ++ suf ∧ s ≠ [] ∧ sumInt s = kadaneAux cur best R) := by
  induction R with
  | nil =>
    intro P cur best h
    simp only [kadaneAux, List.append_nil]
    exact ⟨h.1, h.2.1⟩
  | cons x R ih =>
    intro P cur best h
    have e : kadaneAux cur best (x :: R) =
        kadaneAux (max x (cur + x)) (max best (max x (cur + x))) R := by
      simp [kadaneAux]
    have e2 : P ++ (x :: R) = (P ++ [x]) ++ R := by simp
    rw [e, e2]
    exact ih (P ++ [x]) _ _ (kinv_step P x cur best h)

/-- When Kadane's algorithm returns `m`, the number `m` is the largest sum of a
non-empty contiguous block of the list: every such block has sum at most `m`, and
some such block has sum exactly `m`. -/
theorem kadane_correct (l : List Int) (m : Int) (hk : kadane l = some m) :
    (∀ pre s suf, l = pre ++ s ++ suf → s ≠ [] → sumInt s ≤ m) ∧
      (∃ pre s suf, l = pre ++ s ++ suf ∧ s ≠ [] ∧ sumInt s = m) := by
  cases l with
  | nil => simp [kadane] at hk
  | cons x xs =>
    have hm : kadaneAux x x xs = m := by
      simpa [kadane] using hk
    have key := kadane_loop xs [x] x x (kinv_single x)
    rw [hm] at key
    exact key
