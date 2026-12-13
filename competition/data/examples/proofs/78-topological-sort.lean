/-
  Example 78: Topological Sort (Kahn's algorithm, proofs)

  Same definitions and statements as the statements file, with complete proofs.
  The main work is in the loop `kahn`, which is proved correct by induction on
  the length of the remaining list. A successful run removes sources in order,
  so each vertex is output once and each edge goes forward in the output. A run
  that gets stuck leaves a nonempty set of vertices in which every vertex has an
  incoming edge from the set; following these incoming edges backwards must
  revisit a vertex (pigeonhole), which gives a cycle.

  A directed graph on the vertices 0, ..., n-1 is given by adjacency lists: the
  out-neighbours of vertex u are `g.getD u []`. Kahn's algorithm produces a
  topological order: it repeatedly removes a remaining vertex with no incoming
  edge from another remaining vertex (its in-degree among the remaining vertices
  is zero) and appends it to the output. If at some point vertices remain but
  every one of them has an incoming edge from a remaining vertex, the algorithm
  stops and reports failure.

  In-degrees are recomputed from the set of remaining vertices at each step, so
  the set of remaining vertices (a list that shrinks by one at each step) is the
  only state, and termination is by its length.

  To be proven: the output is a permutation of the vertices; for every edge u -> v
  the vertex u appears before v in the output; and the algorithm fails exactly
  when the graph contains a cycle, i.e. a nonempty path from a vertex to itself.
-/

/-- A directed graph on vertices 0, ..., size-1: entry u is the list of out-neighbours of u. -/
abbrev Graph := Array (List Nat)

/-- `NonEmptyPath g x y` holds when there is a path of one or more edges from x to y. -/
inductive NonEmptyPath (g : Graph) : Nat → Nat → Prop
  | edge (u v : Nat) : v ∈ g.getD u [] → NonEmptyPath g u v
  | step (u v w : Nat) : v ∈ g.getD u [] → NonEmptyPath g v w → NonEmptyPath g u w

/-- The graph has a cycle when some vertex is reached from itself by a nonempty path. -/
def HasCycle (g : Graph) : Prop :=
  ∃ v, NonEmptyPath g v v

/-- The number of remaining vertices that have an edge into v. -/
def inDegree (g : Graph) (rem : List Nat) (v : Nat) : Nat :=
  (rem.filter fun u => decide (v ∈ g.getD u [])).length

/-- The first remaining vertex with no incoming edge from the remaining vertices, if there is one. -/
def firstSource (g : Graph) (rem : List Nat) : Option Nat :=
  rem.find? fun v => inDegree g rem v == 0

/-- Kahn's loop on the remaining vertices: output a source and continue without it; fail if vertices remain but none is a source. -/
def kahn (g : Graph) (rem : List Nat) : Option (List Nat) :=
  match rem with
  | [] => some []
  | x :: xs =>
    match _h : firstSource g (x :: xs) with
    | none => none
    | some u => (kahn g ((x :: xs).erase u)).map (u :: ·)
termination_by rem.length
decreasing_by
  have hm := List.mem_of_find?_eq_some _h
  have hl := List.length_erase_of_mem hm
  simp only [List.length_cons] at hl ⊢
  omega

/-- Topological sort of a graph on vertices 0, ..., size-1, or none if the graph has a cycle. -/
def topoSort (g : Graph) : Option (List Nat) :=
  kahn g (List.range g.size)

/-- A zero in-degree means that no remaining vertex has an edge into v. -/
theorem inDegree_zero_iff (g : Graph) (rem : List Nat) (v : Nat) :
    inDegree g rem v = 0 ↔ ∀ u ∈ rem, v ∉ g.getD u [] := by
  unfold inDegree
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h u hu hv
    exact h u hu (decide_eq_true hv)
  · intro h u hu hv
    exact h u hu (of_decide_eq_true hv)

/-- The source chosen by firstSource is a remaining vertex with zero in-degree. -/
theorem firstSource_spec (g : Graph) (rem : List Nat) (u : Nat)
    (h : firstSource g rem = some u) :
    u ∈ rem ∧ inDegree g rem u = 0 := by
  unfold firstSource at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Unfolding kahn on a nonempty list that succeeds: a source is output followed by the result on the rest. -/
theorem kahn_cons_some (g : Graph) (a : Nat) (as out : List Nat)
    (h : kahn g (a :: as) = some out) :
    ∃ u out', firstSource g (a :: as) = some u ∧
      kahn g ((a :: as).erase u) = some out' ∧ out = u :: out' := by
  rw [kahn] at h
  split at h
  · simp at h
  · rename_i u hf
    cases hk : kahn g ((a :: as).erase u) with
    | none => simp [hk] at h
    | some out' =>
      simp only [hk, Option.map_some, Option.some.injEq] at h
      exact ⟨u, out', hf, hk, h.symm⟩

/-- Unfolding kahn on a nonempty list that fails: either no source exists, or the result on the rest fails. -/
theorem kahn_cons_none (g : Graph) (a : Nat) (as : List Nat)
    (h : kahn g (a :: as) = none) :
    firstSource g (a :: as) = none ∨
      ∃ u, firstSource g (a :: as) = some u ∧ kahn g ((a :: as).erase u) = none := by
  rw [kahn] at h
  split at h
  · rename_i hf
    exact Or.inl hf
  · rename_i u hf
    right
    refine ⟨u, hf, ?_⟩
    cases hk : kahn g ((a :: as).erase u) with
    | none => rfl
    | some out' => simp [hk] at h

/-- Kahn's loop outputs a permutation of the remaining vertices when it succeeds. -/
theorem kahn_perm (g : Graph) : ∀ (n : Nat) (rem out : List Nat),
    rem.length ≤ n → kahn g rem = some out → out.Perm rem := by
  intro n
  induction n with
  | zero =>
    intro rem out hlen h
    cases rem with
    | nil =>
      rw [kahn] at h
      simp only [Option.some.injEq] at h
      subst h
      exact List.Perm.refl _
    | cons a as => simp at hlen
  | succ n ih =>
    intro rem out hlen h
    cases rem with
    | nil =>
      rw [kahn] at h
      simp only [Option.some.injEq] at h
      subst h
      exact List.Perm.refl _
    | cons a as =>
      obtain ⟨u, out', hf, hk, hout⟩ := kahn_cons_some g a as out h
      have hu := (firstSource_spec g _ u hf).1
      have hl := List.length_erase_of_mem hu
      have hlen' : ((a :: as).erase u).length ≤ n := by
        simp only [List.length_cons] at hlen hl ⊢
        omega
      have hperm := ih _ out' hlen' hk
      subst hout
      exact (List.Perm.cons u hperm).trans (List.perm_cons_erase hu).symm

/-- Kahn's loop never outputs a vertex before all of its remaining in-neighbours. -/
theorem kahn_edges (g : Graph) : ∀ (n : Nat) (rem out : List Nat),
    rem.length ≤ n → kahn g rem = some out →
    ∀ u v, u ∈ rem → v ∈ rem → v ∈ g.getD u [] →
      ∃ i j : Nat, i < j ∧ out[i]? = some u ∧ out[j]? = some v := by
  intro n
  induction n with
  | zero =>
    intro rem out hlen h u v hu
    cases rem with
    | nil => exact absurd hu (List.not_mem_nil)
    | cons a as => simp at hlen
  | succ n ih =>
    intro rem out hlen h u v hu hv huv
    cases rem with
    | nil => exact absurd hu (List.not_mem_nil)
    | cons a as =>
      obtain ⟨u0, out', hf, hk, hout⟩ := kahn_cons_some g a as out h
      obtain ⟨hu0, hdeg⟩ := firstSource_spec g _ u0 hf
      have hnoself : ∀ w ∈ a :: as, u0 ∉ g.getD w [] := (inDegree_zero_iff g _ u0).mp hdeg
      have hl := List.length_erase_of_mem hu0
      have hlen' : ((a :: as).erase u0).length ≤ n := by
        simp only [List.length_cons] at hlen hl ⊢
        omega
      have hperm := kahn_perm g n _ out' hlen' hk
      subst hout
      by_cases hu' : u = u0
      · subst hu'
        have hvne : v ≠ u := by
          intro e
          subst e
          exact hnoself v hu huv
        have hvmem : v ∈ (a :: as).erase u := (List.mem_erase_of_ne hvne).mpr hv
        obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp (hperm.mem_iff.mpr hvmem)
        refine ⟨0, j' + 1, by omega, by simp, ?_⟩
        rw [List.getElem?_cons_succ]
        exact hj'
      · have hume : u ∈ (a :: as).erase u0 := (List.mem_erase_of_ne hu').mpr hu
        have hv0 : v ≠ u0 := by
          intro e
          subst e
          exact hnoself u hu huv
        have hvme : v ∈ (a :: as).erase u0 := (List.mem_erase_of_ne hv0).mpr hv
        obtain ⟨i', j', hij', hi', hj'⟩ := ih _ out' hlen' hk u v hume hvme huv
        refine ⟨i' + 1, j' + 1, by omega, ?_, ?_⟩
        · rw [List.getElem?_cons_succ]
          exact hi'
        · rw [List.getElem?_cons_succ]
          exact hj'

/-- When kahn fails, the vertices that remain at the point of failure form a nonempty set in which every vertex has an in-neighbour. -/
theorem kahn_none_closed (g : Graph) : ∀ (n : Nat) (rem : List Nat),
    rem.length ≤ n → kahn g rem = none →
    ∃ S : List Nat, S ≠ [] ∧ ∀ v ∈ S, ∃ u ∈ S, v ∈ g.getD u [] := by
  intro n
  induction n with
  | zero =>
    intro rem hlen h
    cases rem with
    | nil =>
      rw [kahn] at h
      simp at h
    | cons a as => simp at hlen
  | succ n ih =>
    intro rem hlen h
    cases rem with
    | nil =>
      rw [kahn] at h
      simp at h
    | cons a as =>
      rcases kahn_cons_none g a as h with hf | ⟨u0, hf, hk⟩
      · refine ⟨a :: as, List.cons_ne_nil _ _, ?_⟩
        intro v hv
        have hne : inDegree g (a :: as) v ≠ 0 := by
          intro h0
          have := List.find?_eq_none.mp hf v hv
          simp [h0] at this
        have hpos : 0 < (List.filter (fun u => decide (v ∈ g.getD u [])) (a :: as)).length := by
          unfold inDegree at hne
          omega
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
        rw [List.mem_filter] at hx
        exact ⟨x, hx.1, by simpa using hx.2⟩
      · have hu := (firstSource_spec g _ u0 hf).1
        have hl := List.length_erase_of_mem hu
        have hlen' : ((a :: as).erase u0).length ≤ n := by
          simp only [List.length_cons] at hlen hl ⊢
          omega
        exact ih _ hlen' hk

/-- The graph has a cycle when a nonempty set of vertices is closed under taking in-neighbours: pigeonhole on the backward chain. -/
theorem nodup_length_le_of_subset : ∀ (L S : List Nat),
    L.Nodup → (∀ x ∈ L, x ∈ S) → L.length ≤ S.length
  | [], S, _, _ => by simp
  | a :: L, S, hL, hsub => by
    have ha : a ∈ S := hsub a (List.mem_cons_self)
    have hnd := List.nodup_cons.mp hL
    have ih := nodup_length_le_of_subset L (S.erase a) hnd.2 (by
      intro x hx
      apply (List.mem_erase_of_ne ?_).mpr (hsub x (List.mem_cons_of_mem _ hx))
      intro e
      rw [e] at hx
      exact hnd.1 hx)
    rw [List.length_erase_of_mem ha] at ih
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- Iterates of a function: predIter pred s k applies pred k times to s. -/
def predIter (pred : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => s
  | k + 1 => pred (predIter pred s k)

/-- The first n+1 values of a function with values in a list of length n repeat: the function is not injective on 0..n. -/
theorem nodup_range_map (f : Nat → Nat) : ∀ m : Nat,
    (∀ i j : Nat, i < j → j ≤ m → f i ≠ f j) → ((List.range (m + 1)).map f).Nodup
  | 0, _ => by simp
  | m + 1, H => by
    have ih := nodup_range_map f m (fun i j hij hj => H i j hij (by omega))
    rw [List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    subst hb
    exact H i (m + 1) (by simp at hi; omega) (Nat.le_refl _)

/-- Pigeonhole for sequences: if every term of f lies in S, then two terms with indices at most the length of S coincide. -/
theorem pigeonhole_seq (S : List Nat) (f : Nat → Nat) (hf : ∀ k, f k ∈ S) :
    ∃ i j : Nat, i < j ∧ j ≤ S.length ∧ f i = f j := by
  refine Classical.byContradiction fun hcon => ?_
  have H : ∀ i j : Nat, i < j → j ≤ S.length → f i ≠ f j := by
    intro i j hij hj e
    exact hcon ⟨i, j, hij, hj, e⟩
  have hnd := nodup_range_map f S.length H
  have hsub : ∀ x ∈ (List.range (S.length + 1)).map f, x ∈ S := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hf k
  have hle := nodup_length_le_of_subset _ S hnd hsub
  simp only [List.length_map, List.length_range] at hle
  omega

/-- A nonempty set closed under in-neighbours contains a cycle. -/
theorem closed_gives_cycle (g : Graph) (S : List Nat) (s0 : Nat) (hs0 : s0 ∈ S)
    (hS : ∀ v ∈ S, ∃ u ∈ S, v ∈ g.getD u []) : HasCycle g := by
  have hex : ∀ v, ∃ u, v ∈ S → (u ∈ S ∧ v ∈ g.getD u []) := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨u, hu, huv⟩ := hS v hv
      exact ⟨u, fun _ => ⟨hu, huv⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  have hex' : ∃ pred : Nat → Nat, ∀ v, v ∈ S → (pred v ∈ S ∧ v ∈ g.getD (pred v) []) :=
    ⟨fun v => Classical.choose (hex v), fun v hv => Classical.choose_spec (hex v) hv⟩
  obtain ⟨pred, hpred⟩ := hex'
  have hf : ∀ k, predIter pred s0 k ∈ S := by
    intro k
    induction k with
    | zero => exact hs0
    | succ k ih => exact (hpred _ ih).1
  have hedge : ∀ k, predIter pred s0 k ∈ g.getD (predIter pred s0 (k + 1)) [] := by
    intro k
    exact (hpred _ (hf k)).2
  obtain ⟨i, j, hij, _, heq⟩ := pigeonhole_seq S (predIter pred s0) hf
  have chain : ∀ d k, NonEmptyPath g (predIter pred s0 (k + d + 1)) (predIter pred s0 k) := by
    intro d
    induction d with
    | zero =>
      intro k
      exact NonEmptyPath.edge _ _ (hedge k)
    | succ d ih =>
      intro k
      exact NonEmptyPath.step _ _ _ (hedge (k + d + 1)) (ih k)
  have hc := chain (j - i - 1) i
  have e : i + (j - i - 1) + 1 = j := by omega
  rw [e, ← heq] at hc
  exact ⟨_, hc⟩

/-- A position in a list lies inside the list when its entry is present. -/
theorem lt_length_of_getElem? {l : List Nat} {i a : Nat} (h : l[i]? = some a) :
    i < l.length := by
  rcases List.getElem?_eq_some_iff.mp h with ⟨hlt, _⟩
  exact hlt

/-- A successful run outputs every vertex exactly once. -/
theorem topoSort_perm (g : Graph) (out : List Nat) (h : topoSort g = some out) :
    out.Perm (List.range g.size) := by
  unfold topoSort at h
  exact kahn_perm g _ _ out (Nat.le_refl _) h

/-- In a successful run, every edge u -> v has u listed before v in the output. -/
theorem topoSort_edge_order (g : Graph) (hg : ∀ u v, v ∈ g.getD u [] → v < g.size)
    (out : List Nat) (h : topoSort g = some out) (u v : Nat) (huv : v ∈ g.getD u []) :
    ∃ i j : Nat, i < j ∧ out[i]? = some u ∧ out[j]? = some v := by
  have hu : u < g.size := by
    refine Nat.lt_of_not_ge fun hcon => ?_
    have hnil : g.getD u [] = [] := by
      simp [Array.getD, Nat.not_lt.mpr hcon]
    rw [hnil] at huv
    exact List.not_mem_nil huv
  have hv : v < g.size := hg u v huv
  unfold topoSort at h
  exact kahn_edges g _ _ out (Nat.le_refl _) h u v
    (List.mem_range.mpr hu) (List.mem_range.mpr hv) huv

/-- The topological sort fails exactly when the graph has a cycle. -/
theorem topoSort_none_iff (g : Graph) (hg : ∀ u v, v ∈ g.getD u [] → v < g.size) :
    topoSort g = none ↔ HasCycle g := by
  constructor
  · intro h
    unfold topoSort at h
    obtain ⟨S, hS, hcl⟩ := kahn_none_closed g _ _ (Nat.le_refl _) h
    cases S with
    | nil => exact absurd rfl hS
    | cons s0 rest => exact closed_gives_cycle g (s0 :: rest) s0 (List.mem_cons_self) hcl
  · rintro ⟨v, hv⟩
    cases hk : topoSort g with
    | none => rfl
    | some out =>
      exfalso
      have hperm : out.Perm (List.range g.size) := topoSort_perm g out hk
      have hnd : out.Nodup := hperm.nodup_iff.mpr List.nodup_range
      have hedge : ∀ u w, w ∈ g.getD u [] → ∃ i j : Nat, i < j ∧ out[i]? = some u ∧ out[j]? = some w :=
        fun u w huw => topoSort_edge_order g hg out hk u w huw
      have hpos : ∀ x y, NonEmptyPath g x y →
          ∃ i j : Nat, i < j ∧ out[i]? = some x ∧ out[j]? = some y := by
        intro x y hp
        induction hp with
        | edge u w hw => exact hedge u w hw
        | step u w z hw _ ih =>
          obtain ⟨i, j, hij, hi, hj⟩ := hedge u w hw
          obtain ⟨i', j', hij', hi', hj'⟩ := ih
          have hjlt : j < out.length := lt_length_of_getElem? hj
          have hi'lt : i' < out.length := lt_length_of_getElem? hi'
          have hjeq : j = i' := (hnd.getElem?_inj hjlt).mp (hj.trans hi'.symm)
          exact ⟨i, j', by omega, hi, hj'⟩
      obtain ⟨i, j, hij, hi, hj⟩ := hpos v v hv
      have hilt : i < out.length := lt_length_of_getElem? hi
      have hieq : i = j := (hnd.getElem?_inj hilt).mp (hi.trans hj.symm)
      omega
