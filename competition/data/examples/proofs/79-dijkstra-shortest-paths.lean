/-
  Example 79: Dijkstra Shortest Paths (proofs)

  Single-source shortest path distances in a directed graph with natural-number
  edge weights. The graph has vertices 0, ..., n-1; entry u of the adjacency
  array lists the pairs (v, c) of edges u -> v with weight c.

  Dijkstra's algorithm keeps a tentative distance (an optional natural number,
  none meaning infinity) for every vertex and a list of unprocessed vertices. At
  each round it selects the unprocessed vertex with the smallest finite distance,
  removes it from the list, and relaxes its outgoing edges: a neighbour that is
  still unprocessed gets the smaller of its current distance and the selected
  distance plus the edge weight. The loop runs at most n rounds, and stops
  earlier when no unprocessed vertex has a finite distance.

  To be proven: every finite distance is the weight of an actual walk from the
  source; no walk from the source to a vertex is lighter than the computed
  distance of that vertex; and the vertices that have been processed (not in
  the returned list of unprocessed vertices) carry their final distance.
-/

/-- A weighted directed graph: entry u lists the pairs (v, c) of edges u -> v of weight c. -/
abbrev WGraph := Array (List (Nat × Nat))

/-- `WalkW g s t w`: there is a walk from s to t in g whose edge weights add up to w. -/
inductive WalkW (g : WGraph) (s : Nat) : Nat → Nat → Prop
  | nil : WalkW g s s 0
  | snoc (u v c W : Nat) : WalkW g s u W → (v, c) ∈ g.getD u [] → WalkW g s v (W + c)

/-- Among the unprocessed vertices with a finite distance, the one with the smallest distance, together with that distance. -/
def selectMin (dist : Array (Option Nat)) : List Nat → Option (Nat × Nat)
  | [] => none
  | v :: vs =>
    match dist.getD v none, selectMin dist vs with
    | none, best => best
    | some d, none => some (v, d)
    | some d, some (u, du) => if d < du then some (v, d) else some (u, du)

/-- Relax one edge (v, c) leaving a vertex at distance du: an unprocessed target v gets the better of its current distance and du + c. -/
def relaxOne (rem : List Nat) (du : Nat) (dist : Array (Option Nat)) (e : Nat × Nat) :
    Array (Option Nat) :=
  if rem.contains e.1 then
    match dist.getD e.1 none with
    | none => dist.setIfInBounds e.1 (some (du + e.2))
    | some d => dist.setIfInBounds e.1 (some (min d (du + e.2)))
  else dist

/-- Relax all outgoing edges of a processed vertex whose distance is du. -/
def relaxAll (rem : List Nat) (du : Nat) (es : List (Nat × Nat)) (dist : Array (Option Nat)) :
    Array (Option Nat) :=
  es.foldl (relaxOne rem du) dist

/-- The main loop: at most fuel rounds, each processing one vertex; returns the distances and the unprocessed vertices. -/
def dijkstraLoop (g : WGraph) : Nat → List Nat → Array (Option Nat) →
    Array (Option Nat) × List Nat
  | 0, rem, dist => (dist, rem)
  | fuel + 1, rem, dist =>
    match selectMin dist rem with
    | none => (dist, rem)
    | some (u, du) => dijkstraLoop g fuel (rem.erase u) (relaxAll (rem.erase u) du (g.getD u []) dist)

/-- Dijkstra's algorithm from source s: the distances (none for unreachable) and the unprocessed vertices. -/
def dijkstra (g : WGraph) (s : Nat) : Array (Option Nat) × List Nat :=
  dijkstraLoop g g.size (List.range g.size) ((Array.replicate g.size none).setIfInBounds s (some 0))


theorem selectMin_spec (dist : Array (Option Nat)) (rem : List Nat) :
    (selectMin dist rem = none → ∀ y ∈ rem, dist.getD y none = none) ∧
    (∀ u du, selectMin dist rem = some (u, du) → u ∈ rem ∧ dist.getD u none = some du ∧
      ∀ y ∈ rem, ∀ dy, dist.getD y none = some dy → du ≤ dy) := by
  induction rem with
  | nil => simp [selectMin]
  | cons v vs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases hv : dist.getD v none with
    | none =>
      simp only [selectMin, hv]
      constructor
      · intro h y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hv
        · exact ih1 h y hy'
      · intro u du h
        obtain ⟨h1, h2, h3⟩ := ih2 u du h
        refine ⟨List.mem_cons_of_mem _ h1, h2, ?_⟩
        intro y hy dy hdy
        rcases List.mem_cons.mp hy with rfl | hy'
        · rw [hv] at hdy
          cases hdy
        · exact h3 y hy' dy hdy
    | some dv =>
      cases hs : selectMin dist vs with
      | none =>
        have hall := ih1 hs
        simp only [selectMin, hv, hs]
        constructor
        · intro h; cases h
        · intro u du h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨List.mem_cons_self, hv, ?_⟩
          intro y hy dy hdy
          rcases List.mem_cons.mp hy with rfl | hy'
          · rw [hv] at hdy
            cases hdy
            exact Nat.le_refl _
          · rw [hall y hy'] at hdy
            cases hdy
      | some p =>
        obtain ⟨w, dw⟩ := p
        obtain ⟨h1, h2, h3⟩ := ih2 w dw hs
        simp only [selectMin, hv, hs]
        constructor
        · intro h; split at h <;> cases h
        · intro u du h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rename_i hlt
            refine ⟨List.mem_cons_self, hv, ?_⟩
            intro y hy dy hdy
            rcases List.mem_cons.mp hy with rfl | hy'
            · rw [hv] at hdy
              cases hdy
              exact Nat.le_refl _
            · exact Nat.le_trans (Nat.le_of_lt hlt) (h3 y hy' dy hdy)
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rename_i hlt
            refine ⟨List.mem_cons_of_mem _ h1, h2, ?_⟩
            intro y hy dy hdy
            rcases List.mem_cons.mp hy with rfl | hy'
            · rw [hv] at hdy
              cases hdy
              exact Nat.le_of_not_lt hlt
            · exact h3 y hy' dy hdy

/-- Reading a position after setIfInBounds (optional values). -/
theorem getD_setOpt (p : Array (Option Nat)) (i : Nat) (v : Option Nat) (x : Nat) :
    (p.setIfInBounds i v).getD x none =
      if i = x then (if i < p.size then v else none) else p.getD x none := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : i = x
  · subst h1
    by_cases h2 : i < p.size
    · simp [h2]
    · simp [h2]
  · simp [h1]

/-- A position holding a value lies inside the array. -/
theorem getD_some_lt (dist : Array (Option Nat)) (x d : Nat) (h : dist.getD x none = some d) :
    x < dist.size := by
  refine Nat.lt_of_not_ge fun hc => ?_
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hc] at h
  simp at h

theorem relaxOne_size (rem : List Nat) (du : Nat) (dist : Array (Option Nat)) (e : Nat × Nat) :
    (relaxOne rem du dist e).size = dist.size := by
  unfold relaxOne
  by_cases hm : rem.contains e.1 = true
  · simp only [hm, ite_true]
    cases dist.getD e.1 none <;> simp [Array.size_setIfInBounds]
  · simp only [hm, Bool.false_eq_true, ite_false]

theorem relaxOne_le (rem : List Nat) (du : Nat) (dist : Array (Option Nat)) (e : Nat × Nat)
    (x d : Nat) (h : dist.getD x none = some d) :
    ∃ d', (relaxOne rem du dist e).getD x none = some d' ∧ d' ≤ d := by
  unfold relaxOne
  by_cases hm : rem.contains e.1 = true
  · simp only [hm, ite_true]
    cases hv : dist.getD e.1 none with
    | none =>
      rw [getD_setOpt]
      by_cases hx : e.1 = x
      · rw [← hx, hv] at h
        cases h
      · rw [ite_eq_right hx]
        exact ⟨d, h, Nat.le_refl d⟩
    | some d0 =>
      have hlt : e.1 < dist.size := getD_some_lt dist e.1 d0 hv
      rw [getD_setOpt]
      by_cases hx : e.1 = x
      · rw [ite_eq_left hx, ite_eq_left hlt]
        rw [← hx, hv] at h
        have hd : d0 = d := Option.some.inj h
        subst hd
        exact ⟨min d0 (du + e.2), rfl, Nat.min_le_left _ _⟩
      · rw [ite_eq_right hx]
        exact ⟨d, h, Nat.le_refl d⟩
  · simp only [hm, Bool.false_eq_true, ite_false]
    exact ⟨d, h, Nat.le_refl d⟩

/-- An edge into an unprocessed target gives that target a finite distance at most du + c. -/
theorem relaxOne_target (rem : List Nat) (du : Nat) (dist : Array (Option Nat)) (e : Nat × Nat)
    (hm : rem.contains e.1 = true) (hlt : e.1 < dist.size) :
    ∃ d', (relaxOne rem du dist e).getD e.1 none = some d' ∧ d' ≤ du + e.2 := by
  unfold relaxOne
  simp only [hm, ite_true]
  cases hv : dist.getD e.1 none with
  | none =>
    rw [getD_setOpt, ite_eq_left rfl, ite_eq_left hlt]
    exact ⟨du + e.2, rfl, Nat.le_refl _⟩
  | some d0 =>
    rw [getD_setOpt, ite_eq_left rfl, ite_eq_left hlt]
    exact ⟨min d0 (du + e.2), rfl, Nat.min_le_right _ _⟩

/-- Relaxing one edge leaves every position other than its target unchanged when it is visited. -/
theorem relaxOne_visited (rem : List Nat) (du : Nat) (dist : Array (Option Nat)) (e : Nat × Nat)
    (x : Nat) (hx : x ∉ rem) :
    (relaxOne rem du dist e).getD x none = dist.getD x none := by
  unfold relaxOne
  by_cases hm : rem.contains e.1 = true
  · simp only [hm, ite_true]
    have hne : e.1 ≠ x := fun h => hx (h ▸ (List.contains_iff_mem.mp hm))
    cases dist.getD e.1 none with
    | none => rw [getD_setOpt, ite_eq_right hne]
    | some d0 => rw [getD_setOpt, ite_eq_right hne]
  · simp only [hm, Bool.false_eq_true, ite_false]

/-- Relaxing one edge keeps every finite distance at least du, the distance of the processed vertex. -/
theorem relaxOne_lower (rem : List Nat) (du : Nat) (dist : Array (Option Nat)) (e : Nat × Nat)
    (hL : ∀ y ∈ rem, ∀ d, dist.getD y none = some d → du ≤ d) :
    ∀ y ∈ rem, ∀ d, (relaxOne rem du dist e).getD y none = some d → du ≤ d := by
  intro y hy d hd
  unfold relaxOne at hd
  by_cases hm : rem.contains e.1 = true
  · simp only [hm, ite_true] at hd
    cases hv : dist.getD e.1 none with
    | none =>
      simp only [hv] at hd
      rw [getD_setOpt] at hd
      by_cases hyx : e.1 = y
      · rw [ite_eq_left hyx] at hd
        split at hd
        · simp only [Option.some.injEq] at hd
          rw [← hd]
          exact Nat.le_add_right _ _
        · cases hd
      · rw [ite_eq_right hyx] at hd
        exact hL y hy d hd
    | some d0 =>
      simp only [hv] at hd
      rw [getD_setOpt] at hd
      by_cases hyx : e.1 = y
      · rw [ite_eq_left hyx] at hd
        split at hd
        · simp only [Option.some.injEq] at hd
          have h0 : du ≤ d0 := hL e.1 (hyx ▸ hy) d0 hv
          rw [← hd]
          exact Nat.le_min.mpr ⟨h0, Nat.le_add_right _ _⟩
        · cases hd
      · rw [ite_eq_right hyx] at hd
        exact hL y hy d hd
  · simp only [hm, Bool.false_eq_true, ite_false] at hd
    exact hL y hy d hd

/-- Relaxing one edge keeps every value realized by a walk, when the processed vertex is reached by a walk. -/
theorem relaxOne_realized (g : WGraph) (s : Nat) (u du : Nat) (rem : List Nat)
    (dist : Array (Option Nat)) (e : Nat × Nat) (hu : WalkW g s u du) (he : e ∈ g.getD u [])
    (hP : ∀ v dv, dist.getD v none = some dv → WalkW g s v dv) :
    ∀ v dv, (relaxOne rem du dist e).getD v none = some dv → WalkW g s v dv := by
  intro v dv hd
  unfold relaxOne at hd
  by_cases hm : rem.contains e.1 = true
  · simp only [hm, ite_true] at hd
    cases hv : dist.getD e.1 none with
    | none =>
      simp only [hv] at hd
      rw [getD_setOpt] at hd
      by_cases hvx : e.1 = v
      · rw [ite_eq_left hvx] at hd
        split at hd
        · simp only [Option.some.injEq] at hd
          rw [← hvx, ← hd]
          exact WalkW.snoc u e.1 e.2 du hu he
        · cases hd
      · rw [ite_eq_right hvx] at hd
        exact hP v dv hd
    | some d0 =>
      simp only [hv] at hd
      rw [getD_setOpt] at hd
      by_cases hvx : e.1 = v
      · rw [ite_eq_left hvx] at hd
        split at hd
        · simp only [Option.some.injEq] at hd
          rcases Nat.le_total d0 (du + e.2) with hle | hle
          · rw [Nat.min_eq_left hle] at hd
            rw [← hvx, ← hd]
            exact hP e.1 d0 hv
          · rw [Nat.min_eq_right hle] at hd
            rw [← hvx, ← hd]
            exact WalkW.snoc u e.1 e.2 du hu he
        · cases hd
      · rw [ite_eq_right hvx] at hd
        exact hP v dv hd
  · simp only [hm, Bool.false_eq_true, ite_false] at hd
    exact hP v dv hd

theorem relaxAll_cons (rem : List Nat) (du : Nat) (e : Nat × Nat) (es : List (Nat × Nat))
    (dist : Array (Option Nat)) :
    relaxAll rem du (e :: es) dist = relaxAll rem du es (relaxOne rem du dist e) := rfl

theorem relaxAll_size (rem : List Nat) (du : Nat) (es : List (Nat × Nat)) (dist : Array (Option Nat)) :
    (relaxAll rem du es dist).size = dist.size := by
  induction es generalizing dist with
  | nil => rfl
  | cons e es ih => rw [relaxAll_cons, ih, relaxOne_size]

theorem relaxAll_le (rem : List Nat) (du : Nat) (x : Nat) (es : List (Nat × Nat)) :
    ∀ (dist : Array (Option Nat)) (d : Nat), dist.getD x none = some d →
      ∃ d', (relaxAll rem du es dist).getD x none = some d' ∧ d' ≤ d := by
  induction es with
  | nil => intro dist d h; exact ⟨d, h, Nat.le_refl d⟩
  | cons e es ih =>
    intro dist d h
    obtain ⟨d1, h1, hle1⟩ := relaxOne_le rem du dist e x d h
    obtain ⟨d2, h2, hle2⟩ := ih (relaxOne rem du dist e) d1 h1
    exact ⟨d2, by rw [relaxAll_cons]; exact h2, Nat.le_trans hle2 hle1⟩

theorem relaxAll_target (rem : List Nat) (du : Nat) (t c : Nat) (hm : rem.contains t = true)
    (es : List (Nat × Nat)) :
    ∀ (dist : Array (Option Nat)), t < dist.size → (t, c) ∈ es →
      ∃ d', (relaxAll rem du es dist).getD t none = some d' ∧ d' ≤ du + c := by
  induction es with
  | nil => intro dist _ h; exact absurd h List.not_mem_nil
  | cons e es ih =>
    intro dist hlt hmem
    rcases List.mem_cons.mp hmem with h | h
    · subst h
      obtain ⟨d1, h1, hle1⟩ := relaxOne_target rem du dist (t, c) hm hlt
      obtain ⟨d2, h2, hle2⟩ := relaxAll_le rem du t es (relaxOne rem du dist (t, c)) d1 h1
      exact ⟨d2, by rw [relaxAll_cons]; exact h2, Nat.le_trans hle2 hle1⟩
    · have hlt' : t < (relaxOne rem du dist e).size := by rw [relaxOne_size]; exact hlt
      obtain ⟨d', h', hle'⟩ := ih (relaxOne rem du dist e) hlt' h
      exact ⟨d', by rw [relaxAll_cons]; exact h', hle'⟩

theorem relaxAll_visited (rem : List Nat) (du : Nat) (x : Nat) (hx : x ∉ rem)
    (es : List (Nat × Nat)) :
    ∀ (dist : Array (Option Nat)), (relaxAll rem du es dist).getD x none = dist.getD x none := by
  induction es with
  | nil => intro dist; rfl
  | cons e es ih =>
    intro dist
    rw [relaxAll_cons, ih, relaxOne_visited rem du dist e x hx]

theorem relaxAll_lower (rem : List Nat) (du : Nat) (es : List (Nat × Nat)) :
    ∀ (dist : Array (Option Nat)), (∀ y ∈ rem, ∀ d, dist.getD y none = some d → du ≤ d) →
      ∀ y ∈ rem, ∀ d, (relaxAll rem du es dist).getD y none = some d → du ≤ d := by
  induction es with
  | nil => intro dist hL; exact hL
  | cons e es ih =>
    intro dist hL
    rw [relaxAll_cons]
    exact ih _ (relaxOne_lower rem du dist e hL)

theorem relaxAll_realized (g : WGraph) (s : Nat) (u du : Nat) (rem : List Nat)
    (es : List (Nat × Nat)) (hu : WalkW g s u du) (hes : ∀ e ∈ es, e ∈ g.getD u []) :
    ∀ (dist : Array (Option Nat)), (∀ v dv, dist.getD v none = some dv → WalkW g s v dv) →
      ∀ v dv, (relaxAll rem du es dist).getD v none = some dv → WalkW g s v dv := by
  induction es with
  | nil => intro dist hP; exact hP
  | cons e es ih =>
    intro dist hP
    rw [relaxAll_cons]
    exact ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) (relaxOne rem du dist e)
      (relaxOne_realized g s u du rem dist e hu (hes e List.mem_cons_self) hP)

/-- Invariant of the Dijkstra state (distances, unprocessed list): sizes agree, unprocessed vertices are in range, the source is finite with distance 0, processed vertices are finite, processed distances are ordered below unprocessed ones, processed vertices relax their edges, and every finite distance is realized by a walk. -/
def DInv (g : WGraph) (s : Nat) (rem : List Nat) (dist : Array (Option Nat)) : Prop :=
  dist.size = g.size ∧
  (∀ x ∈ rem, x < g.size) ∧
  (s < g.size → ∃ d, dist.getD s none = some d) ∧
  (∀ d, dist.getD s none = some d → d = 0) ∧
  (∀ x, x < g.size → x ∉ rem → ∃ d, dist.getD x none = some d) ∧
  (∀ x y dx dy, x ∉ rem → y ∈ rem → dist.getD x none = some dx →
      dist.getD y none = some dy → dx ≤ dy) ∧
  (∀ u du, u ∉ rem → dist.getD u none = some du → ∀ e ∈ g.getD u [],
      ∃ dt, dist.getD e.1 none = some dt ∧ dt ≤ du + e.2) ∧
  (∀ v dv, dist.getD v none = some dv → WalkW g s v dv)

theorem init_getD (g : WGraph) (s x : Nat) :
    ((Array.replicate g.size none).setIfInBounds s (some 0)).getD x none =
      if x = s ∧ s < g.size then some 0 else none := by
  rw [getD_setOpt]
  by_cases hxs : s = x
  · subst hxs
    by_cases hlt : s < g.size
    · simp [hlt]
    · simp [hlt]
  · rw [ite_eq_right hxs, ite_eq_right (show ¬ (x = s ∧ s < g.size) from fun h => hxs h.1.symm)]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl

theorem init_val (g : WGraph) (s x dx : Nat)
    (h : ((Array.replicate g.size none).setIfInBounds s (some 0)).getD x none = some dx) :
    x = s ∧ s < g.size ∧ dx = 0 := by
  rw [init_getD] at h
  split at h
  · rename_i hc
    have := Option.some.inj h
    exact ⟨hc.1, hc.2, this.symm⟩
  · cases h

theorem init_inv (g : WGraph) (s : Nat) :
    DInv g s (List.range g.size) ((Array.replicate g.size none).setIfInBounds s (some 0)) := by
  refine ⟨by simp, fun x hx => List.mem_range.mp hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hs
    exact ⟨0, by rw [init_getD]; simp [hs]⟩
  · intro d hd
    obtain ⟨_, _, h0⟩ := init_val g s s d hd
    exact h0
  · intro x hx hxn
    exact absurd (List.mem_range.mpr hx) hxn
  · intro x y dx dy hxn _ hdx _
    obtain ⟨hxs, hslt, _⟩ := init_val g s x dx hdx
    exact absurd (List.mem_range.mpr (hxs ▸ hslt)) hxn
  · intro u du hun hdu
    obtain ⟨hus, hslt, _⟩ := init_val g s u du hdu
    exact absurd (List.mem_range.mpr (hus ▸ hslt)) hun
  · intro v dv hdv
    obtain ⟨hvs, _, hdv0⟩ := init_val g s v dv hdv
    subst hvs
    subst hdv0
    exact WalkW.nil

/-- One round of Dijkstra preserves the invariant. -/
theorem inv_step (g : WGraph) (s : Nat) (hg : ∀ u v c, (v, c) ∈ g.getD u [] → v < g.size)
    (rem : List Nat) (dist : Array (Option Nat)) (hI : DInv g s rem dist)
    (u du : Nat) (hsel : selectMin dist rem = some (u, du)) :
    DInv g s (rem.erase u) (relaxAll (rem.erase u) du (g.getD u []) dist) := by
  obtain ⟨hsz, hRng, hS, hZ, hF, hO, hR, hP⟩ := hI
  obtain ⟨hu_mem, hu_dist, hmin⟩ := (selectMin_spec dist rem).2 u du hsel
  have hsub : ∀ x ∈ rem.erase u, x ∈ rem := fun x hx => List.mem_of_mem_erase hx
  have hL : ∀ y ∈ rem.erase u, ∀ d, dist.getD y none = some d → du ≤ d :=
    fun y hy d hd => hmin y (hsub y hy) d hd
  have hLow := relaxAll_lower (rem.erase u) du (g.getD u []) dist hL
  have hPu : WalkW g s u du := hP u du hu_dist
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [relaxAll_size]; exact hsz
  · intro x hx; exact hRng x (hsub x hx)
  · intro hs
    obtain ⟨d, hd⟩ := hS hs
    obtain ⟨d', h', _⟩ := relaxAll_le (rem.erase u) du s (g.getD u []) dist d hd
    exact ⟨d', h'⟩
  · intro d hd
    by_cases hsr : s ∈ rem.erase u
    · have hs_lt := hRng s (hsub s hsr)
      obtain ⟨d0, hd0⟩ := hS hs_lt
      have h0 := hZ d0 hd0
      obtain ⟨d', h', hle'⟩ := relaxAll_le (rem.erase u) du s (g.getD u []) dist d0 hd0
      rw [h'] at hd
      have : d' = d := Option.some.inj hd
      omega
    · rw [relaxAll_visited (rem.erase u) du s hsr] at hd
      exact hZ d hd
  · intro x hx hxn
    by_cases hxu : x = u
    · rw [relaxAll_visited (rem.erase u) du x hxn, hxu]
      exact ⟨du, hu_dist⟩
    · have hxr : x ∉ rem := fun h => hxn ((List.mem_erase_of_ne hxu).mpr h)
      obtain ⟨d, hd⟩ := hF x hx hxr
      rw [relaxAll_visited (rem.erase u) du x hxn]
      exact ⟨d, hd⟩
  · intro x y dx dy hxn hy hdx hdy
    have hdy' : du ≤ dy := hLow y hy dy hdy
    rw [relaxAll_visited (rem.erase u) du x hxn] at hdx
    have hdx_le : dx ≤ du := by
      by_cases hxu : x = u
      · rw [hxu, hu_dist] at hdx
        exact Nat.le_of_eq (Option.some.inj hdx).symm
      · have hxr : x ∉ rem := fun h => hxn ((List.mem_erase_of_ne hxu).mpr h)
        exact hO x u dx du hxr hu_mem hdx hu_dist
    exact Nat.le_trans hdx_le hdy'
  · intro u' du' hu'n hdu' e he
    by_cases hu'u : u' = u
    · rw [relaxAll_visited (rem.erase u) du u' hu'n, hu'u, hu_dist] at hdu'
      have hdu_eq : du = du' := Option.some.inj hdu'
      rw [hu'u] at he
      by_cases htr : e.1 ∈ rem.erase u
      · have hlt : e.1 < dist.size := by rw [hsz]; exact hg u e.1 e.2 he
        obtain ⟨d', h', hle'⟩ := relaxAll_target (rem.erase u) du e.1 e.2
          (List.contains_iff_mem.mpr htr) (g.getD u []) dist hlt he
        exact ⟨d', h', by rw [← hdu_eq]; exact hle'⟩
      · by_cases htu : e.1 = u
        · refine ⟨du, ?_, by omega⟩
          rw [relaxAll_visited (rem.erase u) du e.1 htr, htu, hu_dist]
        · have hxr : e.1 ∉ rem := fun h => htr ((List.mem_erase_of_ne htu).mpr h)
          obtain ⟨dt, hdt⟩ := hF e.1 (hg u e.1 e.2 he) hxr
          have hle := hO e.1 u dt du hxr hu_mem hdt hu_dist
          refine ⟨dt, ?_, by omega⟩
          rw [relaxAll_visited (rem.erase u) du e.1 htr]
          exact hdt
    · have hu'r : u' ∉ rem := fun h => hu'n ((List.mem_erase_of_ne hu'u).mpr h)
      rw [relaxAll_visited (rem.erase u) du u' hu'n] at hdu'
      obtain ⟨dt, hdt, hle⟩ := hR u' du' hu'r hdu' e he
      obtain ⟨d'', h'', hle''⟩ := relaxAll_le (rem.erase u) du e.1 (g.getD u []) dist dt hdt
      exact ⟨d'', h'', Nat.le_trans hle'' hle⟩
  · intro v dv hd
    exact relaxAll_realized g s u du (rem.erase u) (g.getD u []) hPu (fun e he => he) dist hP v dv hd

/-- The loop keeps the invariant, and when it stops, the unprocessed vertices have no finite distance. -/
theorem loop_inv (g : WGraph) (s : Nat) (hg : ∀ u v c, (v, c) ∈ g.getD u [] → v < g.size) :
    ∀ (fuel : Nat) (rem : List Nat) (dist : Array (Option Nat)),
      rem.length ≤ fuel → DInv g s rem dist →
      DInv g s (dijkstraLoop g fuel rem dist).2 (dijkstraLoop g fuel rem dist).1 ∧
      ∀ v ∈ (dijkstraLoop g fuel rem dist).2, (dijkstraLoop g fuel rem dist).1.getD v none = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem dist hlen hI
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [dijkstraLoop]
    exact ⟨hI, fun v hv => absurd hv List.not_mem_nil⟩
  | succ fuel ih =>
    intro rem dist hlen hI
    cases hsel : selectMin dist rem with
    | none =>
      simp only [dijkstraLoop, hsel]
      exact ⟨hI, (selectMin_spec dist rem).1 hsel⟩
    | some p =>
      obtain ⟨u, du⟩ := p
      simp only [dijkstraLoop, hsel]
      obtain ⟨hu_mem, _, _⟩ := (selectMin_spec dist rem).2 u du hsel
      have hlen' : (rem.erase u).length ≤ fuel := by
        rw [List.length_erase_of_mem hu_mem]
        omega
      exact ih _ _ hlen' (inv_step g s hg rem dist hI u du hsel)

/-- The loop keeps every finite distance realized by a walk (no bound on the graph is needed). -/
theorem loop_realized (g : WGraph) (s : Nat) : ∀ (fuel : Nat) (rem : List Nat) (dist : Array (Option Nat)),
    (∀ v dv, dist.getD v none = some dv → WalkW g s v dv) →
      ∀ v dv, (dijkstraLoop g fuel rem dist).1.getD v none = some dv → WalkW g s v dv := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem dist hP
    simp only [dijkstraLoop]
    exact hP
  | succ fuel ih =>
    intro rem dist hP
    cases hsel : selectMin dist rem with
    | none =>
      simp only [dijkstraLoop, hsel]
      exact hP
    | some p =>
      obtain ⟨u, du⟩ := p
      simp only [dijkstraLoop, hsel]
      obtain ⟨_, hu_dist, _⟩ := (selectMin_spec dist rem).2 u du hsel
      exact ih _ _ (relaxAll_realized g s u du (rem.erase u) (g.getD u []) (hP u du hu_dist)
        (fun e he => he) dist hP)

/-- The initial distances are realized by walks: only the source has a finite distance, and it is 0. -/
theorem init_P (g : WGraph) (s : Nat) :
    ∀ v dv, ((Array.replicate g.size none).setIfInBounds s (some 0)).getD v none = some dv →
      WalkW g s v dv := by
  intro v dv hdv
  obtain ⟨hvs, _, hd0⟩ := init_val g s v dv hdv
  subst hvs
  subst hd0
  exact WalkW.nil

/-- Every finite distance computed by Dijkstra is the weight of an actual walk from the source. -/
theorem dijkstra_realized (g : WGraph) (s v d : Nat)
    (h : (dijkstra g s).1.getD v none = some d) :
    WalkW g s v d := by
  unfold dijkstra at h
  exact loop_realized g s g.size _ _ (init_P g s) v d h

/-- No walk from the source to a vertex is lighter than the distance computed for that vertex. -/
theorem dijkstra_no_shorter (g : WGraph) (s : Nat) (hs : s < g.size)
    (hg : ∀ u v c, (v, c) ∈ g.getD u [] → v < g.size)
    (v d W : Nat) (h : (dijkstra g s).1.getD v none = some d) (hw : WalkW g s v W) :
    d ≤ W := by
  unfold dijkstra at h
  have key := loop_inv g s hg g.size (List.range g.size) _ (by simp) (init_inv g s)
  generalize dijkstraLoop g g.size (List.range g.size)
    ((Array.replicate g.size none).setIfInBounds s (some 0)) = fin at key h
  obtain ⟨⟨hsz, hRng, hS, hZ, hF, hO, hR, hP⟩, hI4⟩ := key
  have claim : ∀ t W', WalkW g s t W' → ∃ d', fin.1.getD t none = some d' ∧ d' ≤ W' := by
    intro t W' hw'
    induction hw' with
    | nil =>
      obtain ⟨d0, hd0⟩ := hS hs
      exact ⟨d0, hd0, by have := hZ d0 hd0; omega⟩
    | snoc u v' c W'' hw'' he ih =>
      obtain ⟨du, hdu, hle⟩ := ih
      have hu_nin : u ∉ fin.2 := fun hmem => by
        have := hI4 u hmem
        rw [this] at hdu
        cases hdu
      obtain ⟨dt, hdt, hle2⟩ := hR u du hu_nin hdu (v', c) he
      exact ⟨dt, hdt, by omega⟩
  obtain ⟨d', hd', hle'⟩ := claim v W hw
  rw [h] at hd'
  have : d = d' := Option.some.inj hd'
  omega

/-- A vertex with a computed distance has that distance realized by a walk, and no walk to it is lighter. -/
theorem dijkstra_processed_final (g : WGraph) (s : Nat) (hs : s < g.size)
    (hg : ∀ u v c, (v, c) ∈ g.getD u [] → v < g.size)
    (v d : Nat)
    (h : (dijkstra g s).1.getD v none = some d) :
    WalkW g s v d ∧ ∀ W, WalkW g s v W → d ≤ W :=
  ⟨dijkstra_realized g s v d h, fun W hw => dijkstra_no_shorter g s hs hg v d W h hw⟩
