/-
Breadth-first search on a directed graph: distances from a source, complete proofs.

This file has the same definitions and theorem statements as the statements
file, now fully proved. Termination of `bfsLevels` uses the measure (length of the
frontier plus number of unreached vertices): one call removes the frontier and
the new frontier consists of newly reached vertices, so the measure drops by one.

The invariant of a level-by-level search, for a frontier `F` at level `ℓ`, says:
frontier vertices are at distance `ℓ`; no recorded distance exceeds `ℓ`; a vertex
at distance below `ℓ` has all its existing out-neighbours reached within one more
step; vertices at distance `ℓ` are in the frontier; recorded distances are
realized by walks. Each level step keeps the invariant, and at the end the
invariant gives both the closure property and the optimality statements.
-/

/-- `Walk g s v k`: there is a walk of length `k` from `s` to `v` in `g`, that is,
a sequence of `k` edges leading from `s` to `v`. -/
inductive Walk (g : Array (List Nat)) (s : Nat) : Nat → Nat → Prop
  | nil : Walk g s s 0
  | snoc {u v k : Nat} : Walk g s u k → v ∈ g[u]?.getD [] → Walk g s v (k + 1)

/-- Gives distance `ℓ + 1` to each vertex of the list `ns` that is still unreached,
and appends these vertices to `next`, in order. Returns the new `next` list and the
new distance array. -/
def bfsNeighbours (ℓ : Nat) : List Nat → List Nat → Array (Option Nat) →
    List Nat × Array (Option Nat)
  | [], next, dist => (next, dist)
  | w :: ws, next, dist =>
    if dist[w]? = some none then
      bfsNeighbours ℓ ws (next ++ [w]) (dist.setIfInBounds w (some (ℓ + 1)))
    else
      bfsNeighbours ℓ ws next dist

/-- Helper: a recorded entry at a valid index is in range of the array. -/
theorem opt_lt_size (D : Array (Option Nat)) (x : Nat) (b : Option Nat)
    (h : D[x]? = some b) : x < D.size := by
  rcases Nat.lt_or_ge x D.size with hlt | hge
  · exact hlt
  · rw [Array.getElem?_eq_none hge] at h
    cases h

/-- Helper: a valid index has an entry. -/
theorem opt_some_of_lt (D : Array (Option Nat)) (x : Nat) (h : x < D.size) :
    ∃ b, D[x]? = some b :=
  ⟨D[x], Array.getElem?_eq_getElem h⟩

/-- Helper: reading back an updated position. -/
theorem set_self (D : Array (Option Nat)) (w : Nat) (c : Option Nat) (h : w < D.size) :
    (D.setIfInBounds w c)[w]? = some c := by
  simp [h]

/-- Helper: reading a different position after an update. -/
theorem set_other (D : Array (Option Nat)) (w x : Nat) (c : Option Nat) (h : w ≠ x) :
    (D.setIfInBounds w c)[x]? = D[x]? := by
  simp [h]

/-- Helper: a value read after an update either comes from the new entry or was
already there. -/
theorem set_cases (D : Array (Option Nat)) (w x : Nat) (c y : Option Nat)
    (h : (D.setIfInBounds w c)[x]? = some y) :
    (w = x ∧ w < D.size ∧ c = y) ∨ (w ≠ x ∧ D[x]? = some y) := by
  rw [Array.getElem?_setIfInBounds] at h
  split at h
  · split at h
    · exact Or.inl ⟨by assumption, by assumption, Option.some.inj h⟩
    · cases h
  · exact Or.inr ⟨by assumption, h⟩

/-- Helper: an update at a valid index does not change the size. -/
theorem set_size (D : Array (Option Nat)) (w : Nat) (c : Option Nat) :
    (D.setIfInBounds w c).size = D.size := by
  simp

/-- Helper: marking an unreached entry as reached lowers the number of unreached
entries by one. -/
theorem count_set_none (D : Array (Option Nat)) (w : Nat) (v : Nat)
    (h : D[w]? = some none) :
    (D.setIfInBounds w (some v)).toList.countP (fun o => o.isNone) + 1 =
      D.toList.countP (fun o => o.isNone) := by
  have hw : w < D.size := opt_lt_size D w none h
  have hget : D.toList[w]? = some none := by
    rw [Array.getElem?_toList]
    exact h
  have hlt : w < D.toList.length := by
    simp only [Array.length_toList]
    exact hw
  have hval : D.toList[w] = none := by
    rw [List.getElem?_eq_getElem hlt] at hget
    injection hget
  rw [Array.toList_setIfInBounds, List.countP_set hlt]
  simp only [hval, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  have hpos : 0 < D.toList.countP (fun o => o.isNone) := by
    rw [List.countP_pos_iff]
    exact ⟨D.toList[w], List.getElem_mem hlt, by rw [hval]; rfl⟩
  omega

/-- Counting identity for the neighbour expansion, without side conditions: the
length of the next frontier plus the number of unreached vertices is preserved. -/
theorem bfsNeighbours_count (ℓ : Nat) (ns : List Nat) :
    ∀ (next : List Nat) (D : Array (Option Nat)),
      (bfsNeighbours ℓ ns next D).1.length +
          (bfsNeighbours ℓ ns next D).2.toList.countP (fun o => o.isNone) =
        next.length + D.toList.countP (fun o => o.isNone) := by
  induction ns with
  | nil =>
    intro next D
    simp [bfsNeighbours]
  | cons w ws ih =>
    intro next D
    by_cases hw : D[w]? = some none
    · simp only [bfsNeighbours, hw, ↓reduceIte]
      rw [ih]
      have hcount := count_set_none D w (ℓ + 1) hw
      simp only [List.length_append, List.length_singleton]
      omega
    · simp only [bfsNeighbours, hw, ↓reduceIte]
      exact ih next D

/-- Expansion of a list of neighbours: each unreached neighbour gets distance
`ℓ + 1` and is appended to the next frontier. The statements below describe what
the expansion does to the next frontier and the distance array. -/
theorem bfsNeighbours_spec (ℓ : Nat) (ns : List Nat) :
    ∀ (next : List Nat) (D : Array (Option Nat)),
      (∀ x : Nat, ∀ v : Nat, D[x]? = some (some v) → v ≤ ℓ + 1) →
      (∀ x ∈ next, D[x]? = some (some (ℓ + 1))) →
      (∀ x ∈ next, x ∈ (bfsNeighbours ℓ ns next D).1) ∧
      (∀ x : Nat, ∀ v : Nat, D[x]? = some (some v) →
        (bfsNeighbours ℓ ns next D).2[x]? = some (some v)) ∧
      (∀ x ∈ (bfsNeighbours ℓ ns next D).1,
        (bfsNeighbours ℓ ns next D).2[x]? = some (some (ℓ + 1))) ∧
      (∀ x : Nat, ∀ v : Nat, D[x]? = some none →
        (bfsNeighbours ℓ ns next D).2[x]? = some (some v) →
          v = ℓ + 1 ∧ x ∈ ns ∧ x ∈ (bfsNeighbours ℓ ns next D).1) ∧
      (∀ w ∈ ns, w < D.size → ∃ v : Nat,
        (bfsNeighbours ℓ ns next D).2[w]? = some (some v) ∧ v ≤ ℓ + 1) ∧
      ((bfsNeighbours ℓ ns next D).1.length +
          (bfsNeighbours ℓ ns next D).2.toList.countP (fun o => o.isNone) =
        next.length + D.toList.countP (fun o => o.isNone)) ∧
      (bfsNeighbours ℓ ns next D).2.size = D.size := by
  induction ns with
  | nil =>
    intro next D _ hN
    simp only [bfsNeighbours]
    refine ⟨fun x hx => hx, fun x v h => h, fun x hx => hN x hx, ?_, ?_, ?_, ?_⟩
    · intro x v h1 h2
      rw [h1] at h2
      simp at h2
    · intro w hw
      simp at hw
    · simp
    · trivial
  | cons w ws ih =>
    intro next D hD hN
    by_cases hw : D[w]? = some none
    · have hsz : w < D.size := opt_lt_size D w none hw
      simp only [bfsNeighbours, hw, ↓reduceIte]
      have hD' : ∀ x : Nat, ∀ v : Nat,
          (D.setIfInBounds w (some (ℓ + 1)))[x]? = some (some v) → v ≤ ℓ + 1 := by
        intro x v h
        rcases set_cases D w x (some (ℓ + 1)) (some v) h with ⟨_, _, e⟩ | ⟨_, h'⟩
        · have := Option.some.inj e
          omega
        · exact hD x v h'
      have hN' : ∀ x ∈ next ++ [w],
          (D.setIfInBounds w (some (ℓ + 1)))[x]? = some (some (ℓ + 1)) := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · by_cases hwx : w = x
          · subst x
            rw [hN w hx] at hw
            cases hw
          · rw [set_other D w x _ hwx]
            exact hN x hx
        · rw [List.mem_singleton] at hx
          subst x
          exact set_self D w _ hsz
      obtain ⟨I1, I2, I3, I4, I5, I6, I7⟩ :=
        ih (next ++ [w]) (D.setIfInBounds w (some (ℓ + 1))) hD' hN'
      have hcount := count_set_none D w (ℓ + 1) hw
      refine ⟨?_, ?_, I3, ?_, ?_, ?_, ?_⟩
      · intro x hx
        exact I1 x (List.mem_append_left _ hx)
      · intro x v h
        have hxw : w ≠ x := by
          intro hwx
          subst x
          exact absurd (Option.some.inj (hw.symm.trans h)) (by simp)
        exact I2 x v (by rw [set_other D w x _ hxw]; exact h)
      · intro x v hx hv
        by_cases hwx : w = x
        · subst x
          have h1 := I2 w (ℓ + 1) (set_self D w _ hsz)
          rw [h1] at hv
          have hv' := Option.some.inj (Option.some.inj hv)
          exact ⟨hv'.symm, List.mem_cons_self, I1 w (List.mem_append_right _ (List.mem_singleton_self w))⟩
        · obtain ⟨e1, e2, e3⟩ := I4 x v (by rw [set_other D w x _ hwx]; exact hx) hv
          exact ⟨e1, List.mem_cons_of_mem _ e2, e3⟩
      · intro y hy hylt
        rcases List.mem_cons.mp hy with h1 | h1
        · refine ⟨ℓ + 1, ?_, Nat.le_refl _⟩
          rw [h1]
          exact I2 w (ℓ + 1) (set_self D w _ hsz)
        · exact I5 y h1 (by rw [Array.size_setIfInBounds]; exact hylt)
      · rw [I6]
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [I7, set_size]
    · simp only [bfsNeighbours, hw, ↓reduceIte]
      obtain ⟨I1, I2, I3, I4, I5, I6, I7⟩ := ih next D hD hN
      refine ⟨I1, I2, I3, ?_, ?_, I6, I7⟩
      · intro x v hx hv
        obtain ⟨e1, e2, e3⟩ := I4 x v hx hv
        exact ⟨e1, List.mem_cons_of_mem _ e2, e3⟩
      · intro y hy hylt
        rcases List.mem_cons.mp hy with h1 | h1
        · obtain ⟨b, hb⟩ := opt_some_of_lt D w (h1 ▸ hylt)
          cases b with
          | none => exact absurd hb hw
          | some v0 =>
            refine ⟨v0, ?_, hD w v0 hb⟩
            rw [h1]
            exact I2 w v0 hb
        · exact I5 y h1 hylt

/-- Breadth-first search from a frontier at level `ℓ`: the out-neighbours of the
frontier vertices are assigned distance `ℓ + 1`, and the search goes on with the
newly found vertices as the next frontier. Returns the final distance array. -/
def bfsLevels (g : Array (List Nat)) : List Nat → Nat → Array (Option Nat) →
    Array (Option Nat)
  | [], _, dist => dist
  | u :: F, ℓ, dist =>
    match h : bfsNeighbours ℓ ((u :: F).flatMap (fun x => g[x]?.getD [])) [] dist with
    | (next, dist') => bfsLevels g next (ℓ + 1) dist'
termination_by frontier _ dist => frontier.length + dist.toList.countP (fun o => o.isNone)
decreasing_by
  all_goals
    have hc := bfsNeighbours_count ℓ ((u :: F).flatMap (fun x => g[x]?.getD [])) [] dist
    simp_all

/-- Breadth-first distances from the source `s`: the array starts with `s` at
distance `0` and every other vertex unreached, and the search fills it in. -/
def bfs (g : Array (List Nat)) (s : Nat) : Array (Option Nat) :=
  bfsLevels g [s] 0 ((Array.replicate g.size none).setIfInBounds s (some 0))



/-- Invariant of the level-by-level search at level `ℓ` with frontier `F`: the
frontier vertices are at distance `ℓ` (when they are valid vertices); no recorded
distance exceeds `ℓ`; a vertex at distance below `ℓ` has all its out-neighbours
recorded within one more step; a vertex at distance `ℓ` belongs to the frontier;
recorded distances are realized by walks; and the array has one entry per
vertex. -/
def BfsInv (g : Array (List Nat)) (s : Nat) (F : List Nat) (ℓ : Nat)
    (D : Array (Option Nat)) : Prop :=
  (∀ x ∈ F, x < g.size → D[x]? = some (some ℓ)) ∧
  (∀ x : Nat, ∀ v : Nat, D[x]? = some (some v) → v ≤ ℓ) ∧
  (∀ x : Nat, ∀ v : Nat, D[x]? = some (some v) → v < ℓ →
    ∀ w ∈ g[x]?.getD [], w < g.size → ∃ v' : Nat, D[w]? = some (some v') ∧ v' ≤ v + 1) ∧
  (∀ x : Nat, ∀ v : Nat, D[x]? = some (some v) → v = ℓ → x ∈ F) ∧
  (∀ x : Nat, ∀ v : Nat, D[x]? = some (some v) → Walk g s x v) ∧
  D.size = g.size

/-- One level step preserves the invariant: the new frontier is the set of
vertices newly reached from the old frontier, at distance `ℓ + 1`. -/
theorem bfs_step (g : Array (List Nat)) (s u : Nat) (F : List Nat) (ℓ : Nat)
    (D : Array (Option Nat)) (hI : BfsInv g s (u :: F) ℓ D) :
    BfsInv g s (bfsNeighbours ℓ ((u :: F).flatMap (fun x => g[x]?.getD [])) [] D).1 (ℓ + 1)
      (bfsNeighbours ℓ ((u :: F).flatMap (fun x => g[x]?.getD [])) [] D).2 := by
  obtain ⟨I1, I2, I3, I4, I5, I6⟩ := hI
  have hD : ∀ x : Nat, ∀ v : Nat, D[x]? = some (some v) → v ≤ ℓ + 1 := fun x v h => by
    have := I2 x v h
    omega
  have hN : ∀ x ∈ ([] : List Nat), D[x]? = some (some (ℓ + 1)) :=
    fun x hx => absurd hx List.not_mem_nil
  obtain ⟨N1, N2, N3, N4, N5, N6, N7⟩ :=
    bfsNeighbours_spec ℓ ((u :: F).flatMap (fun x => g[x]?.getD [])) [] D hD hN
  generalize hRR : bfsNeighbours ℓ ((u :: F).flatMap (fun x => g[x]?.getD [])) [] D = R
    at N1 N2 N3 N4 N5 N6 N7 ⊢
  unfold BfsInv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx _
    exact N3 x hx
  · intro x v hx
    have hxD : x < D.size := by
      have := opt_lt_size R.2 x _ hx
      rw [N7] at this
      exact this
    obtain ⟨b, hb⟩ := opt_some_of_lt D x hxD
    cases b with
    | none =>
      obtain ⟨e, _, _⟩ := N4 x v hb hx
      omega
    | some v0 =>
      have h1 := N2 x v0 hb
      rw [h1] at hx
      have hv := Option.some.inj (Option.some.inj hx)
      have := I2 x v0 hb
      omega
  · intro x v hx hvl w hw hwlt
    have hxD : x < D.size := by
      have := opt_lt_size R.2 x _ hx
      rw [N7] at this
      exact this
    obtain ⟨b, hb⟩ := opt_some_of_lt D x hxD
    cases b with
    | none =>
      obtain ⟨e, _, _⟩ := N4 x v hb hx
      omega
    | some v0 =>
      have h1 := N2 x v0 hb
      rw [h1] at hx
      have hv := Option.some.inj (Option.some.inj hx)
      have hxv : D[x]? = some (some v) := by
        rw [← hv]
        exact hb
      by_cases hvl' : v < ℓ
      · obtain ⟨v', hv1, hv2⟩ := I3 x v hxv hvl' w hw hwlt
        exact ⟨v', N2 w v' hv1, hv2⟩
      · have hvℓ : v = ℓ := by omega
        have hxF : x ∈ u :: F := I4 x v hxv hvℓ
        have hwns : w ∈ (u :: F).flatMap (fun x => g[x]?.getD []) :=
          List.mem_flatMap.mpr ⟨x, hxF, hw⟩
        obtain ⟨v', hv1, hv2⟩ := N5 w hwns (by rw [I6]; exact hwlt)
        exact ⟨v', hv1, by omega⟩
  · intro x v hx hv
    have hxD : x < D.size := by
      have := opt_lt_size R.2 x _ hx
      rw [N7] at this
      exact this
    obtain ⟨b, hb⟩ := opt_some_of_lt D x hxD
    cases b with
    | none => exact (N4 x v hb hx).2.2
    | some v0 =>
      have h1 := N2 x v0 hb
      rw [h1] at hx
      have hv0 := Option.some.inj (Option.some.inj hx)
      have := I2 x v0 hb
      omega
  · intro x v hx
    have hxD : x < D.size := by
      have := opt_lt_size R.2 x _ hx
      rw [N7] at this
      exact this
    obtain ⟨b, hb⟩ := opt_some_of_lt D x hxD
    cases b with
    | none =>
      obtain ⟨e1, e2, _⟩ := N4 x v hb hx
      obtain ⟨y, hyF, hxy⟩ := List.mem_flatMap.mp e2
      have hylt : y < g.size := by
        rcases Nat.lt_or_ge y g.size with hlt | hge
        · exact hlt
        · have hnone : g[y]? = none := Array.getElem?_eq_none hge
          simp [hnone] at hxy
      have hyD := I1 y hyF hylt
      rw [e1]
      exact Walk.snoc (I5 y ℓ hyD) hxy
    | some v0 =>
      have h1 := N2 x v0 hb
      rw [h1] at hx
      have hv0 := Option.some.inj (Option.some.inj hx)
      rw [← hv0]
      exact I5 x v0 hb
  · exact N7.trans I6

/-- Main invariant argument: running the search from an invariant state gives a
distance array that keeps the recorded distances, is closed under out-neighbours
(within one more step), and is realized by walks. -/
theorem bfsLevels_spec (g : Array (List Nat)) (s : Nat) :
    ∀ (F : List Nat) (ℓ : Nat) (D : Array (Option Nat)), BfsInv g s F ℓ D →
      (∀ x : Nat, ∀ v : Nat, D[x]? = some (some v) →
        (bfsLevels g F ℓ D)[x]? = some (some v)) ∧
      (∀ x : Nat, ∀ v : Nat, (bfsLevels g F ℓ D)[x]? = some (some v) →
        ∀ w ∈ g[x]?.getD [], w < g.size →
          ∃ v' : Nat, (bfsLevels g F ℓ D)[w]? = some (some v') ∧ v' ≤ v + 1) ∧
      (∀ x : Nat, ∀ v : Nat, (bfsLevels g F ℓ D)[x]? = some (some v) → Walk g s x v) ∧
      (bfsLevels g F ℓ D).size = D.size := by
  intro F ℓ D
  induction F, ℓ, D using bfsLevels.induct g with
  | case1 ℓ D =>
    intro hI
    obtain ⟨I1, I2, I3, I4, I5, I6⟩ := hI
    simp only [bfsLevels]
    refine ⟨fun x v h => h, ?_, I5, trivial⟩
    intro x v hx w hw hwlt
    rcases Nat.lt_or_ge v ℓ with hlt | hge
    · exact I3 x v hx hlt w hw hwlt
    · have hveq : v = ℓ := by
        have := I2 x v hx
        omega
      have := I4 x v hx hveq
      simp at this
  | case2 u F ℓ D next dist' h ih =>
    intro hI
    have hstep := bfs_step g s u F ℓ D hI
    obtain ⟨I1, I2, I3, I4, I5, I6⟩ := hI
    have hD : ∀ x : Nat, ∀ v : Nat, D[x]? = some (some v) → v ≤ ℓ + 1 := fun x v hx => by
      have := I2 x v hx
      omega
    obtain ⟨M1, M2, M3, M4, M5, M6, M7⟩ :=
      bfsNeighbours_spec ℓ ((u :: F).flatMap (fun x => g[x]?.getD [])) [] D hD
        (fun x hx => absurd hx List.not_mem_nil)
    rw [h] at M2 M7
    dsimp only at M2 M7
    rw [h] at hstep
    dsimp only at hstep
    obtain ⟨A1, A2, A3, A4⟩ := ih hstep
    have heq : bfsLevels g (u :: F) ℓ D = bfsLevels g next (ℓ + 1) dist' := by
      simp only [bfsLevels, h]
    rw [heq]
    refine ⟨fun x v hx => A1 x v (M2 x v hx), A2, A3, ?_⟩
    rw [A4]
    exact M7

/-- The initial state of the search from `s` satisfies the invariant. -/
theorem bfs_init (g : Array (List Nat)) (s : Nat) :
    BfsInv g s [s] 0 ((Array.replicate g.size none).setIfInBounds s (some 0)) := by
  unfold BfsInv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hxlt
    rw [List.mem_singleton] at hx
    subst hx
    apply set_self
    simp [hxlt]
  · intro x v h
    rcases set_cases _ s x (some 0) (some v) h with ⟨_, _, e⟩ | ⟨_, h'⟩
    · have := Option.some.inj e
      omega
    · simp [Array.getElem?_replicate] at h'
  · intro x v h hlt
    omega
  · intro x v h hv
    rw [List.mem_singleton]
    rcases set_cases _ s x (some 0) (some v) h with ⟨e1, _, _⟩ | ⟨_, h'⟩
    · exact e1.symm
    · simp [Array.getElem?_replicate] at h'
  · intro x v h
    rcases set_cases _ s x (some 0) (some v) h with ⟨e1, _, e⟩ | ⟨_, h'⟩
    · have hv : v = 0 := (Option.some.inj e).symm
      subst e1
      subst hv
      exact Walk.nil
    · simp [Array.getElem?_replicate] at h'
  · simp

/-- The distance array of the search from `s`, with its invariant-based
properties: the initial entry is kept, the array is closed under out-neighbours
within one more step, and every recorded distance is realized by a walk. -/
theorem bfs_props (g : Array (List Nat)) (s : Nat) :
    (∀ x : Nat, ∀ v : Nat,
      ((Array.replicate g.size none).setIfInBounds s (some 0))[x]? = some (some v) →
        (bfs g s)[x]? = some (some v)) ∧
    (∀ x : Nat, ∀ v : Nat, (bfs g s)[x]? = some (some v) →
      ∀ w ∈ g[x]?.getD [], w < g.size →
        ∃ v' : Nat, (bfs g s)[w]? = some (some v') ∧ v' ≤ v + 1) ∧
    (∀ x : Nat, ∀ v : Nat, (bfs g s)[x]? = some (some v) → Walk g s x v) ∧
    (bfs g s).size = g.size := by
  have key := bfsLevels_spec g s [s] 0 _ (bfs_init g s)
  unfold bfs
  obtain ⟨K1, K2, K3, K4⟩ := key
  refine ⟨K1, K2, K3, ?_⟩
  rw [K4]
  simp

/-- The entry of the initial array at the source is distance zero. -/
theorem bfs_init_self (g : Array (List Nat)) (s : Nat) (h : s < g.size) :
    ((Array.replicate g.size none).setIfInBounds s (some 0))[s]? = some (some 0) :=
  set_self _ s (some 0) (by simp [h])

/-- Optimality, by induction on walks: every walk of length `m` to a valid vertex
`v` shows that `v` has a recorded distance at most `m`. -/
theorem bfs_opt (g : Array (List Nat)) (s : Nat) (m v : Nat) (hw : Walk g s v m) :
    v < g.size → ∃ d : Nat, d ≤ m ∧ (bfs g s)[v]? = some (some d) := by
  induction hw with
  | nil =>
    intro hlt
    exact ⟨0, Nat.le_refl 0, (bfs_props g s).1 s 0 (bfs_init_self g s hlt)⟩
  | @snoc u v k hu hv ih =>
    intro hvlt
    have hult : u < g.size := by
      rcases Nat.lt_or_ge u g.size with h | h
      · exact h
      · exfalso
        have hnone : g[u]? = none := Array.getElem?_eq_none h
        simp [hnone] at hv
    obtain ⟨d, hdk, hdu⟩ := ih hult
    obtain ⟨v', hv1, hv2⟩ := (bfs_props g s).2.1 u d hdu v hv hvlt
    exact ⟨v', by omega, hv1⟩

/-- The distance array of the search has one entry per vertex. -/
theorem bfs_size (g : Array (List Nat)) (s : Nat) : (bfs g s).size = g.size :=
  (bfs_props g s).2.2.2

/-- Soundness: a recorded distance `d` for `v` is realized by a walk of length `d`
from `s` to `v`. -/
theorem bfs_walk (g : Array (List Nat)) (s v d : Nat)
    (h : (bfs g s)[v]? = some (some d)) : Walk g s v d :=
  (bfs_props g s).2.2.1 v d h

/-- Optimality: if `v` has recorded distance `d`, then no walk from `s` to `v` is
shorter than `d`. -/
theorem bfs_shortest (g : Array (List Nat)) (s v d : Nat)
    (h : (bfs g s)[v]? = some (some d)) (m : Nat) (hw : Walk g s v m) : d ≤ m := by
  have hvlt : v < g.size := by
    rw [← bfs_size g s]
    exact opt_lt_size _ v _ h
  obtain ⟨d', hd', hdd⟩ := bfs_opt g s m v hw hvlt
  rw [h] at hdd
  have := Option.some.inj (Option.some.inj hdd)
  omega

/-- A vertex of the graph is left unreached (`some none`) exactly when there is no
walk from `s` to it. -/
theorem bfs_none_iff (g : Array (List Nat)) (s v : Nat) (hv : v < g.size) :
    (bfs g s)[v]? = some none ↔ ¬ ∃ m, Walk g s v m := by
  constructor
  · intro h hm
    obtain ⟨m, hm'⟩ := hm
    obtain ⟨d', _, hd'⟩ := bfs_opt g s m v hm' hv
    rw [h] at hd'
    cases hd'
  · intro hn
    have hvlt : v < (bfs g s).size := by
      rw [bfs_size]
      exact hv
    obtain ⟨z, hz⟩ := opt_some_of_lt (bfs g s) v hvlt
    cases z with
    | none => exact hz
    | some d => exact absurd ⟨d, (bfs_props g s).2.2.1 v d hz⟩ hn
