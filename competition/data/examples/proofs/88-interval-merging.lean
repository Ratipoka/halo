/-!
# Merging closed intervals

An interval `[lo, hi]` of natural numbers is closed: it contains every number `x`
with `lo ≤ x ≤ hi`. Given a list of intervals, we want to merge overlapping or
touching intervals, so that the result is a list of disjoint intervals that cover
exactly the same points as the input.

The method has two steps:

* `sortByLo` sorts the intervals by their left end (insertion sort);
* `mergeSorted` walks through the sorted list, and whenever the next interval starts
  no later than one unit after the current merged interval ends, it extends the
  current interval instead of starting a new one.

The theorems state that the merged list covers exactly the same points as the
input, and that its intervals are sorted and separated by a gap of at least one
unit (so they are pairwise disjoint and not adjacent).

This file contains the same definitions and theorem statements as the statements
file, now fully proved.
-/

/-- A closed interval `[lo, hi]` of natural numbers. -/
structure Interval where
  /-- The smallest number in the interval. -/
  lo : Nat
  /-- The largest number in the interval. -/
  hi : Nat

/-- Insert an interval into a list that is sorted by left end, so that the result
is still sorted by left end. -/
def insertByLo (i : Interval) : List Interval → List Interval
  | [] => [i]
  | j :: js => if i.lo ≤ j.lo then i :: j :: js else j :: insertByLo i js

/-- Sort a list of intervals by left end, by insertion. -/
def sortByLo : List Interval → List Interval
  | [] => []
  | i :: is => insertByLo i (sortByLo is)

/-- Merge a list of intervals that is already sorted by left end. -/
def mergeSorted : List Interval → List Interval
  | [] => []
  | [i] => [i]
  | a :: b :: rest =>
    if b.lo ≤ a.hi + 1 then
      mergeSorted ({ lo := a.lo, hi := max a.hi b.hi } :: rest)
    else
      a :: mergeSorted (b :: rest)
termination_by l => l.length
decreasing_by
  all_goals simp
  all_goals omega

/-- Merge a list of closed intervals: sort them by left end, then merge the
overlapping or touching ones. -/
def mergeIntervals (l : List Interval) : List Interval :=
  mergeSorted (sortByLo l)

/-- Membership in an insertion: the inserted interval or one of the old ones. -/
theorem mem_insertByLo (i x : Interval) (l : List Interval) :
    x ∈ insertByLo i l ↔ x = i ∨ x ∈ l := by
  induction l with
  | nil => simp [insertByLo]
  | cons j js ih =>
    by_cases hle : i.lo ≤ j.lo
    · simp only [insertByLo, hle, ↓reduceIte, List.mem_cons]
    · simp only [insertByLo, hle, ↓reduceIte, List.mem_cons, ih]
      exact or_left_comm

/-- Sorting keeps exactly the same intervals. -/
theorem mem_sortByLo (l : List Interval) (x : Interval) : x ∈ sortByLo l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortByLo]
  | cons i is ih =>
    simp only [sortByLo, mem_insertByLo, List.mem_cons, ih]

/-- Inserting into a sorted list keeps it sorted. -/
theorem insertByLo_sorted (i : Interval) (l : List Interval)
    (h : List.Pairwise (fun a b => a.lo ≤ b.lo) l) :
    List.Pairwise (fun a b => a.lo ≤ b.lo) (insertByLo i l) := by
  induction l with
  | nil => simp [insertByLo]
  | cons j js ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨hj, hjs⟩ := h
    by_cases hle : i.lo ≤ j.lo
    · simp only [insertByLo, hle, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨fun a' ha' => ?_, List.Pairwise.cons hj hjs⟩
      rcases List.mem_cons.mp ha' with rfl | ha''
      · exact hle
      · exact Nat.le_trans hle (hj a' ha'')
    · simp only [insertByLo, hle, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨fun a' ha' => ?_, ih hjs⟩
      rcases (mem_insertByLo i a' js).mp ha' with rfl | ha''
      · omega
      · exact hj a' ha''

/-- The sorting function returns a list sorted by left end. -/
theorem sortByLo_sorted (l : List Interval) :
    List.Pairwise (fun a b => a.lo ≤ b.lo) (sortByLo l) := by
  induction l with
  | nil => simp [sortByLo]
  | cons i is ih =>
    simp only [sortByLo]
    exact insertByLo_sorted i _ ih

/-- Every output interval starts at or after a bound `c` that all input intervals
respect. -/
theorem mergeSorted_lb (l : List Interval) :
    ∀ c, List.Pairwise (fun a b => a.lo ≤ b.lo) l → (∀ x ∈ l, c ≤ x.lo) →
      ∀ y ∈ mergeSorted l, c ≤ y.lo := by
  induction l using mergeSorted.induct with
  | case1 =>
    intro c _ _ y hy
    simp [mergeSorted] at hy
  | case2 =>
    intro c _ hc y hy
    simp only [mergeSorted, List.mem_singleton] at hy
    rw [hy]
    exact hc _ (by simp)
  | case3 a b rest hcond ih =>
    intro c hs hc y hy
    rw [mergeSorted, ite_eq_left hcond] at hy
    have hs' := List.pairwise_cons.mp hs
    have hs2 := List.pairwise_cons.mp hs'.2
    have hab : a.lo ≤ b.lo := hs'.1 b (by simp)
    refine ih c ?_ ?_ y hy
    · refine List.pairwise_cons.mpr ⟨fun r hr => ?_, hs2.2⟩
      exact hs'.1 r (by simp [hr])
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hc a (by simp)
      · exact hc x (by simp [hx'])
  | case4 a b rest hcond ih =>
    intro c hs hc y hy
    rw [mergeSorted, ite_eq_right hcond] at hy
    have hs' := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hc _ (by simp)
    · exact ih c hs'.2 (fun x hx => hc x (by simp [hx])) y hy'

/-- Merging a sorted list gives a sorted list. -/
theorem mergeSorted_sorted (l : List Interval) :
    List.Pairwise (fun a b => a.lo ≤ b.lo) l →
      List.Pairwise (fun a b => a.lo ≤ b.lo) (mergeSorted l) := by
  induction l using mergeSorted.induct with
  | case1 => intro _; simp [mergeSorted]
  | case2 i => intro _; simp [mergeSorted]
  | case3 a b rest hcond ih =>
    intro hs
    rw [mergeSorted, ite_eq_left hcond]
    have hs' := List.pairwise_cons.mp hs
    have hs2 := List.pairwise_cons.mp hs'.2
    have hab : a.lo ≤ b.lo := hs'.1 b (by simp)
    refine ih ?_
    refine List.pairwise_cons.mpr ⟨fun r hr => ?_, hs2.2⟩
    exact hs'.1 r (by simp [hr])
  | case4 a b rest hcond ih =>
    intro hs
    rw [mergeSorted, ite_eq_right hcond]
    have hs' := List.pairwise_cons.mp hs
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hs'.2⟩
    exact mergeSorted_lb (b :: rest) a.lo hs'.2 (fun x hx => hs'.1 x hx) y hy

/-- Merging a sorted list gives intervals that are pairwise separated by a gap. -/
theorem mergeSorted_gap (l : List Interval) :
    List.Pairwise (fun a b => a.lo ≤ b.lo) l →
      List.Pairwise (fun a b => a.hi + 1 < b.lo) (mergeSorted l) := by
  induction l using mergeSorted.induct with
  | case1 => intro _; simp [mergeSorted]
  | case2 i => intro _; simp [mergeSorted]
  | case3 a b rest hcond ih =>
    intro hs
    rw [mergeSorted, ite_eq_left hcond]
    have hs' := List.pairwise_cons.mp hs
    have hs2 := List.pairwise_cons.mp hs'.2
    have hab : a.lo ≤ b.lo := hs'.1 b (by simp)
    refine ih ?_
    refine List.pairwise_cons.mpr ⟨fun r hr => ?_, hs2.2⟩
    exact hs'.1 r (by simp [hr])
  | case4 a b rest hcond ih =>
    intro hs
    rw [mergeSorted, ite_eq_right hcond]
    have hs' := List.pairwise_cons.mp hs
    have hbl : ∀ x ∈ b :: rest, b.lo ≤ x.lo := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp hs'.2).1 x hx'
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hs'.2⟩
    have hb := mergeSorted_lb (b :: rest) b.lo hs'.2 hbl y hy
    omega

/-- Merging keeps the covered points, for a sorted list of valid intervals. -/
theorem mergeSorted_covers (l : List Interval) :
    List.Pairwise (fun a b => a.lo ≤ b.lo) l → (∀ i ∈ l, i.lo ≤ i.hi) → ∀ x,
      ((∃ i ∈ l, i.lo ≤ x ∧ x ≤ i.hi) ↔ (∃ i ∈ mergeSorted l, i.lo ≤ x ∧ x ≤ i.hi)) := by
  induction l using mergeSorted.induct with
  | case1 => intro _ _ x; simp [mergeSorted]
  | case2 i => intro _ _ x; simp [mergeSorted]
  | case3 a b rest hcond ih =>
    intro hs hv x
    rw [mergeSorted, ite_eq_left hcond]
    have hs' := List.pairwise_cons.mp hs
    have hs2 := List.pairwise_cons.mp hs'.2
    have hab : a.lo ≤ b.lo := hs'.1 b (by simp)
    have hva : a.lo ≤ a.hi := hv a (by simp)
    have hvb : b.lo ≤ b.hi := hv b (by simp)
    have hsM : List.Pairwise (fun a b => a.lo ≤ b.lo)
        ({ lo := a.lo, hi := max a.hi b.hi } :: rest) := by
      refine List.pairwise_cons.mpr ⟨fun r hr => ?_, hs2.2⟩
      exact hs'.1 r (by simp [hr])
    have hvM : ∀ i ∈ ({ lo := a.lo, hi := max a.hi b.hi } :: rest), i.lo ≤ i.hi := by
      intro i hi
      rcases List.mem_cons.mp hi with hiM | hi'
      · rw [hiM]
        show a.lo ≤ max a.hi b.hi
        omega
      · exact hv i (by simp [hi'])
    rw [← ih hsM hvM x]
    constructor
    · rintro ⟨i, hi, h1, h2⟩
      rcases List.mem_cons.mp hi with hia | hi'
      · refine ⟨{ lo := a.lo, hi := max a.hi b.hi }, by simp, ?_, ?_⟩
        · show a.lo ≤ x
          rw [hia] at h1
          omega
        · show x ≤ max a.hi b.hi
          rw [hia] at h2
          omega
      · rcases List.mem_cons.mp hi' with hib | hi''
        · refine ⟨{ lo := a.lo, hi := max a.hi b.hi }, by simp, ?_, ?_⟩
          · show a.lo ≤ x
            rw [hib] at h1
            omega
          · show x ≤ max a.hi b.hi
            rw [hib] at h2
            omega
        · exact ⟨i, List.mem_cons_of_mem _ hi'', h1, h2⟩
    · rintro ⟨i, hi, h1, h2⟩
      rcases List.mem_cons.mp hi with hiM | hi'
      · rw [hiM] at h1 h2
        have h1' : a.lo ≤ x := h1
        have h2' : x ≤ max a.hi b.hi := h2
        by_cases hxa : x ≤ a.hi
        · exact ⟨a, by simp, h1', hxa⟩
        · exact ⟨b, by simp, by omega, by omega⟩
      · exact ⟨i, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi'), h1, h2⟩
  | case4 a b rest hcond ih =>
    intro hs hv x
    rw [mergeSorted, ite_eq_right hcond]
    have hs' := List.pairwise_cons.mp hs
    have hv' : ∀ i ∈ b :: rest, i.lo ≤ i.hi := fun i hi => hv i (by simp [hi])
    have IH := ih hs'.2 hv' x
    constructor
    · rintro ⟨i, hi, hc⟩
      rcases List.mem_cons.mp hi with hia | hi'
      · exact ⟨i, by simp [hia], hc⟩
      · obtain ⟨j, hj, hcj⟩ := IH.mp ⟨i, hi', hc⟩
        exact ⟨j, by simp [hj], hcj⟩
    · rintro ⟨i, hi, hc⟩
      rcases List.mem_cons.mp hi with hia | hi'
      · exact ⟨i, by simp [hia], hc⟩
      · obtain ⟨j, hj, hcj⟩ := IH.mpr ⟨i, hi', hc⟩
        exact ⟨j, by simp [hj], hcj⟩

/-- Merging does not change the set of covered points: a number lies in one of the
output intervals exactly when it lies in one of the input intervals. -/
theorem merge_covers (l : List Interval) (hl : ∀ i ∈ l, i.lo ≤ i.hi) (x : Nat) :
    (∃ i ∈ l, i.lo ≤ x ∧ x ≤ i.hi) ↔ (∃ i ∈ mergeIntervals l, i.lo ≤ x ∧ x ≤ i.hi) := by
  have h1 := mergeSorted_covers (sortByLo l) (sortByLo_sorted l)
    (fun i hi => hl i ((mem_sortByLo l i).mp hi)) x
  unfold mergeIntervals
  rw [← h1]
  simp only [mem_sortByLo]

/-- The output intervals are sorted by left end. -/
theorem merge_sorted (l : List Interval) :
    List.Pairwise (fun a b => a.lo ≤ b.lo) (mergeIntervals l) :=
  mergeSorted_sorted (sortByLo l) (sortByLo_sorted l)

/-- Any two output intervals are disjoint and not adjacent: the earlier one ends at
least two units before the later one starts. -/
theorem merge_gap (l : List Interval) :
    List.Pairwise (fun a b => a.hi + 1 < b.lo) (mergeIntervals l) :=
  mergeSorted_gap (sortByLo l) (sortByLo_sorted l)
