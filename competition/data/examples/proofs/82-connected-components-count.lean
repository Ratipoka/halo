/-
  Example 82: Connected Components Count (proofs)

  The connected components of an undirected graph on the vertices 0, ..., n-1,
  given by adjacency lists. Components are computed with the union-find
  structure of example 80: every edge (u, v) of the graph is unioned, and the
  label of a vertex is the root of its set. Two vertices carry the same label
  exactly when they are connected by a path of edges. The number of components
  is the number of vertices that are their own label (the roots), which is also
  the number of distinct labels.

  The union-find definitions below (`ufFind`, `ufUnion`, `runUnions`, `ufState`)
  are the same as in example 80. The graph is `Array (List Nat)`; vertex v is
  adjacent to every u with v in the list of u.

  To be proven: two vertices receive the same label iff they are connected, where
  connectedness is the equivalence closure of adjacency; and the component count
  equals the number of distinct labels.
-/

/-- Follow parent pointers from x until reaching an element that is its own parent; the parent pointer always points to an index not larger than the element, so the recursion is on x. -/
def ufFind (p : Array Nat) (x : Nat) : Nat :=
  if p.getD x x < x then ufFind p (p.getD x x) else x
termination_by x
decreasing_by assumption

/-- Merge the sets of a and b: the root with the larger index is attached below the root with the smaller index. -/
def ufUnion (p : Array Nat) (a b : Nat) : Array Nat :=
  let ra := ufFind p a
  let rb := ufFind p b
  if ra < rb then p.setIfInBounds rb ra
  else if rb < ra then p.setIfInBounds ra rb
  else p

/-- Perform a sequence of unions, given as pairs (a, b), in order. -/
def runUnions : List (Nat × Nat) → Array Nat → Array Nat
  | [], p => p
  | (a, b) :: rest, p => runUnions rest (ufUnion p a b)

/-- The parent array after the given unions, starting from the singleton partition of 0, ..., n-1. -/
def ufState (pairs : List (Nat × Nat)) (n : Nat) : Array Nat :=
  runUnions pairs (Array.range n)

/-- A graph on vertices 0, ..., size-1: entry u is the list of neighbours of u. -/
abbrev Graph := Array (List Nat)

/-- The graph's edges as ordered pairs (u, v) with v a neighbour of u. -/
def graphPairs (g : Graph) : List (Nat × Nat) :=
  (List.range g.size).flatMap fun u => (g.getD u []).map fun v => (u, v)

/-- Two vertices are connected when they are equal, joined by an edge, or connected through a chain of such steps taken in either direction. -/
inductive Connected (g : Graph) : Nat → Nat → Prop
  | refl (x : Nat) : Connected g x x
  | edge (u v : Nat) : v ∈ g.getD u [] → Connected g u v
  | symm (u v : Nat) : Connected g u v → Connected g v u
  | trans (u v w : Nat) : Connected g u v → Connected g v w → Connected g u w

/-- Union-find state after uniting the endpoints of every edge of the graph. -/
def labelState (g : Graph) : Array Nat :=
  ufState (graphPairs g) g.size

/-- The component label of a vertex: the root of its set in the union-find state. -/
def labelOf (g : Graph) (x : Nat) : Nat :=
  ufFind (labelState g) x

/-- The number of components: the vertices among 0, ..., size-1 that are their own label. -/
def componentCount (g : Graph) : Nat :=
  ((List.range g.size).filter fun v => labelOf g v == v).length

/-- Equivalence closure of a list of pairs: x and y are joined if they are equal, or linked by a chain of pairs read in either direction. -/
inductive Joined : List (Nat × Nat) → Nat → Nat → Prop
  | refl (ps : List (Nat × Nat)) (x : Nat) : Joined ps x x
  | base (ps : List (Nat × Nat)) (a b : Nat) : (a, b) ∈ ps → Joined ps a b
  | symm (ps : List (Nat × Nat)) (a b : Nat) : Joined ps a b → Joined ps b a
  | trans (ps : List (Nat × Nat)) (a b c : Nat) : Joined ps a b → Joined ps b c → Joined ps a c

/-- Parent pointers never point above their own index. -/
def ParentLe (p : Array Nat) : Prop :=
  ∀ x, p.getD x x ≤ x

/-- Unfolding ufFind when the parent of x is smaller than x. -/
theorem ufFind_eq_of_lt (p : Array Nat) (x : Nat) (h : p.getD x x < x) :
    ufFind p x = ufFind p (p.getD x x) := by
  rw [ufFind, ite_eq_left h]

/-- Unfolding ufFind when x is its own parent or points upward. -/
theorem ufFind_eq_self (p : Array Nat) (x : Nat) (h : ¬ p.getD x x < x) :
    ufFind p x = x := by
  rw [ufFind, ite_eq_right h]

/-- Find never moves to a larger index. -/
theorem ufFind_le (p : Array Nat) (x : Nat) : ufFind p x ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : p.getD x x < x
    · rw [ufFind_eq_of_lt p x h]
      exact Nat.le_trans (ih _ h) (Nat.le_of_lt h)
    · exact Nat.le_of_eq (ufFind_eq_self p x h)

/-- The parent of the result of ufFind is the result itself. -/
theorem ufFind_root (p : Array Nat) (hp : ParentLe p) (x : Nat) :
    p.getD (ufFind p x) (ufFind p x) = ufFind p x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : p.getD x x < x
    · rw [ufFind_eq_of_lt p x h]
      exact ih _ h
    · rw [ufFind_eq_self p x h]
      have := hp x
      omega

/-- Reading a position of an array after setIfInBounds, with default x. -/
theorem getD_setIfInBounds_self (p : Array Nat) (i v x : Nat) :
    (p.setIfInBounds i v).getD x x =
      if i = x then (if i < p.size then v else x) else p.getD x x := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : i = x
  · subst h1
    by_cases h2 : i < p.size
    · simp [h2]
    · simp [h2]
  · simp [h1]

/-- Effect of attaching root M below the smaller root m on find. -/
theorem ufFind_set (p : Array Nat) (M m : Nat)
    (hM : p.getD M M = M) (hm : p.getD m m = m) (hlt : m < M) (hMs : M < p.size) (x : Nat) :
    ufFind (p.setIfInBounds M m) x = if ufFind p x = M then m else ufFind p x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hxM : x = M
    · rw [hxM]
      have hfM : ufFind p M = M := ufFind_eq_self p M (by rw [hM]; exact Nat.lt_irrefl M)
      have hpM : (p.setIfInBounds M m).getD M M = m := by
        rw [getD_setIfInBounds_self, ite_eq_left rfl, ite_eq_left hMs]
      have hpMlt : (p.setIfInBounds M m).getD M M < M := by
        rw [hpM]
        exact hlt
      have hpm : (p.setIfInBounds M m).getD m m = m := by
        rw [getD_setIfInBounds_self, ite_eq_right (show ¬ (M = m) by omega), hm]
      rw [ufFind_eq_of_lt _ _ hpMlt, hpM, ite_eq_left hfM]
      exact ufFind_eq_self _ _ (by rw [hpm]; exact Nat.lt_irrefl m)
    · have hgx : (p.setIfInBounds M m).getD x x = p.getD x x := by
        rw [getD_setIfInBounds_self, ite_eq_right (fun e => hxM e.symm)]
      by_cases h : p.getD x x < x
      · rw [ufFind_eq_of_lt _ _ (by rw [hgx]; exact h), hgx, ufFind_eq_of_lt p x h]
        exact ih _ h
      · rw [ufFind_eq_self _ _ (by rw [hgx]; exact h), ufFind_eq_self p x h, ite_eq_right hxM]

/-- Union keeps the size of the array. -/
theorem ufUnion_size (p : Array Nat) (a b : Nat) : (ufUnion p a b).size = p.size := by
  unfold ufUnion
  dsimp only
  by_cases h1 : ufFind p a < ufFind p b
  · rw [ite_eq_left h1, Array.size_setIfInBounds]
  · rw [ite_eq_right h1]
    by_cases h2 : ufFind p b < ufFind p a
    · rw [ite_eq_left h2, Array.size_setIfInBounds]
    · rw [ite_eq_right h2]

/-- Union keeps the parent bound. -/
theorem ufUnion_parentLe (p : Array Nat) (a b : Nat) (hp : ParentLe p) :
    ParentLe (ufUnion p a b) := by
  unfold ufUnion
  dsimp only
  by_cases h1 : ufFind p a < ufFind p b
  · rw [ite_eq_left h1]
    intro x
    rw [getD_setIfInBounds_self]
    have hx := hp x
    by_cases h3 : ufFind p b = x
    · rw [ite_eq_left h3]
      by_cases h4 : ufFind p b < p.size
      · rw [ite_eq_left h4]; omega
      · rw [ite_eq_right h4]; omega
    · rw [ite_eq_right h3]; exact hx
  · rw [ite_eq_right h1]
    by_cases h2 : ufFind p b < ufFind p a
    · rw [ite_eq_left h2]
      intro x
      rw [getD_setIfInBounds_self]
      have hx := hp x
      by_cases h3 : ufFind p a = x
      · rw [ite_eq_left h3]
        by_cases h4 : ufFind p a < p.size
        · rw [ite_eq_left h4]; omega
        · rw [ite_eq_right h4]; omega
      · rw [ite_eq_right h3]; exact hx
    · rw [ite_eq_right h2]; exact hp

/-- Union computes find as a function of the find values before the union. -/
theorem ufUnion_find (p : Array Nat) (a b x : Nat) (hp : ParentLe p)
    (ha : a < p.size) (hb : b < p.size) :
    ufFind (ufUnion p a b) x =
      if ufFind p x = max (ufFind p a) (ufFind p b) then min (ufFind p a) (ufFind p b)
      else ufFind p x := by
  have hra := ufFind_root p hp a
  have hrb := ufFind_root p hp b
  have hla := ufFind_le p a
  have hlb := ufFind_le p b
  unfold ufUnion
  dsimp only
  by_cases h1 : ufFind p a < ufFind p b
  · rw [ite_eq_left h1, Nat.max_eq_right (Nat.le_of_lt h1), Nat.min_eq_left (Nat.le_of_lt h1)]
    exact ufFind_set p _ _ hrb hra h1 (by omega) x
  · rw [ite_eq_right h1]
    by_cases h2 : ufFind p b < ufFind p a
    · rw [ite_eq_left h2, Nat.max_eq_left (Nat.le_of_lt h2), Nat.min_eq_right (Nat.le_of_lt h2)]
      exact ufFind_set p _ _ hra hrb h2 (by omega) x
    · rw [ite_eq_right h2]
      have heq : ufFind p a = ufFind p b := by omega
      rw [heq, Nat.max_self, Nat.min_self]
      by_cases h : ufFind p x = ufFind p b
      · rw [ite_eq_left h]
        exact h
      · rw [ite_eq_right h]

/-- Running unions keeps the size of the array. -/
theorem runUnions_size (ps : List (Nat × Nat)) (p : Array Nat) :
    (runUnions ps p).size = p.size := by
  induction ps generalizing p with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨a, b⟩ := e
    simp only [runUnions]
    rw [ih, ufUnion_size]

/-- Running unions keeps the parent bound. -/
theorem runUnions_parentLe (ps : List (Nat × Nat)) (p : Array Nat) (hp : ParentLe p) :
    ParentLe (runUnions ps p) := by
  induction ps generalizing p with
  | nil => exact hp
  | cons e rest ih =>
    obtain ⟨a, b⟩ := e
    simp only [runUnions]
    exact ih _ (ufUnion_parentLe p a b hp)

/-- The identity array has parent bound and every element is its own find. -/
theorem range_getD (n x : Nat) : (Array.range n).getD x x = x := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_range]
  split <;> simp_all

theorem ufFind_range (n x : Nat) : ufFind (Array.range n) x = x :=
  ufFind_eq_self _ _ (by rw [range_getD]; exact Nat.lt_irrefl x)

theorem range_parentLe (n : Nat) : ParentLe (Array.range n) := by
  intro x
  rw [range_getD]
  exact Nat.le_refl x

theorem ufState_size (pairs : List (Nat × Nat)) (n : Nat) :
    (ufState pairs n).size = n := by
  unfold ufState
  rw [runUnions_size, Array.size_range]

theorem ufState_parentLe (pairs : List (Nat × Nat)) (n : Nat) :
    ParentLe (ufState pairs n) :=
  runUnions_parentLe pairs _ (range_parentLe n)

/-- Equal find values are preserved by a union (a congruence property). -/
theorem ufUnion_congr (p : Array Nat) (c d x y : Nat) (hp : ParentLe p)
    (hc : c < p.size) (hd : d < p.size) (h : ufFind p x = ufFind p y) :
    ufFind (ufUnion p c d) x = ufFind (ufUnion p c d) y := by
  rw [ufUnion_find p c d x hp hc hd, ufUnion_find p c d y hp hc hd, h]

/-- Pairs of a union sequence are joined in the final array, once the sequence has been applied. -/
theorem runUnions_congr (ps : List (Nat × Nat)) (p : Array Nat) (hp : ParentLe p)
    (hr : ∀ e ∈ ps, e.1 < p.size ∧ e.2 < p.size) (x y : Nat)
    (h : ufFind p x = ufFind p y) :
    ufFind (runUnions ps p) x = ufFind (runUnions ps p) y := by
  induction ps generalizing p with
  | nil => simp only [runUnions]; exact h
  | cons e rest ih =>
    obtain ⟨c, d⟩ := e
    have hcd := hr (c, d) (List.mem_cons_self)
    simp only [runUnions]
    refine ih _ (ufUnion_parentLe p c d hp) ?_ ?_
    · intro e he
      rw [ufUnion_size]
      exact hr e (List.mem_cons_of_mem _ he)
    · exact ufUnion_congr p c d x y hp hcd.1 hcd.2 h

/-- After a union of c and d, c and d have equal find values. -/
theorem ufUnion_same_pair (p : Array Nat) (c d : Nat) (hp : ParentLe p)
    (hc : c < p.size) (hd : d < p.size) :
    ufFind (ufUnion p c d) c = ufFind (ufUnion p c d) d := by
  rw [ufUnion_find p c d c hp hc hd, ufUnion_find p c d d hp hc hd]
  rcases Nat.le_total (ufFind p c) (ufFind p d) with h | h
  · rw [Nat.max_eq_right h, Nat.min_eq_left h]
    simp
  · rw [Nat.max_eq_left h, Nat.min_eq_right h]
    simp

/-- Every pair of the sequence is an equal-find pair in the result. -/
theorem runUnions_mem_eq (ps : List (Nat × Nat)) (p : Array Nat) (hp : ParentLe p)
    (hr : ∀ e ∈ ps, e.1 < p.size ∧ e.2 < p.size) :
    ∀ e ∈ ps, ufFind (runUnions ps p) e.1 = ufFind (runUnions ps p) e.2 := by
  induction ps generalizing p with
  | nil => intro e he; exact absurd he List.not_mem_nil
  | cons f rest ih =>
    obtain ⟨c, d⟩ := f
    have hcd := hr (c, d) List.mem_cons_self
    have hp' := ufUnion_parentLe p c d hp
    have hr' : ∀ e ∈ rest, e.1 < (ufUnion p c d).size ∧ e.2 < (ufUnion p c d).size := by
      intro e he
      rw [ufUnion_size]
      exact hr e (List.mem_cons_of_mem _ he)
    intro e he
    simp only [runUnions]
    rcases List.mem_cons.mp he with rfl | he'
    · exact runUnions_congr rest (ufUnion p c d) hp' hr' c d
        (ufUnion_same_pair p c d hp hcd.1 hcd.2)
    · exact ih (ufUnion p c d) hp' hr' e he'

/-- Every element stays joined to its find value along a sequence of unions over the given pairs. -/
theorem runUnions_joined (pairs : List (Nat × Nat)) (ps : List (Nat × Nat)) (q : Array Nat)
    (hq : ParentLe q) (hr : ∀ e ∈ pairs, e.1 < q.size ∧ e.2 < q.size)
    (hsub : ∀ e ∈ ps, e ∈ pairs) (hinv : ∀ x, Joined pairs x (ufFind q x)) :
    ∀ x, Joined pairs x (ufFind (runUnions ps q) x) := by
  induction ps generalizing q with
  | nil => exact hinv
  | cons e rest ih =>
    obtain ⟨c, d⟩ := e
    have hcd : (c, d) ∈ pairs := hsub (c, d) List.mem_cons_self
    have hc := hr (c, d) hcd
    have hq' := ufUnion_parentLe q c d hq
    have hr' : ∀ e ∈ pairs, e.1 < (ufUnion q c d).size ∧ e.2 < (ufUnion q c d).size := by
      intro e he
      rw [ufUnion_size]
      exact hr e he
    have hJcd : Joined pairs (ufFind q c) (ufFind q d) :=
      Joined.trans _ _ _ _ (Joined.symm _ _ _ (hinv c))
        (Joined.trans _ _ _ _ (Joined.base _ _ _ hcd) (hinv d))
    have hinv' : ∀ x, Joined pairs x (ufFind (ufUnion q c d) x) := by
      intro x
      rw [ufUnion_find q c d x hq hc.1 hc.2]
      split
      · rename_i h
        have hmm : Joined pairs (max (ufFind q c) (ufFind q d))
            (min (ufFind q c) (ufFind q d)) := by
          rcases Nat.le_total (ufFind q c) (ufFind q d) with hle | hle
          · rw [Nat.max_eq_right hle, Nat.min_eq_left hle]
            exact Joined.symm _ _ _ hJcd
          · rw [Nat.max_eq_left hle, Nat.min_eq_right hle]
            exact hJcd
        have hx := hinv x
        rw [h] at hx
        exact Joined.trans _ _ _ _ hx hmm
      · exact hinv x
    simp only [runUnions]
    exact ih (ufUnion q c d) hq' hr' (fun f hf => hsub f (List.mem_cons_of_mem _ hf)) hinv'

/-- Arithmetic core of the union characterisation of same-set membership. -/
theorem class_iff_arith (fx fy ra rb : Nat) :
    (if fx = max ra rb then min ra rb else fx) = (if fy = max ra rb then min ra rb else fy) ↔
      (fx = fy ∨ ((fx = ra ∨ fx = rb) ∧ (fy = ra ∨ fy = rb))) := by
  rcases Nat.le_total ra rb with h | h
  · rw [Nat.max_eq_right h, Nat.min_eq_left h]
    by_cases hx : fx = rb <;> by_cases hy : fy = rb <;> simp [hx, hy] <;> omega
  · rw [Nat.max_eq_left h, Nat.min_eq_right h]
    by_cases hx : fx = ra <;> by_cases hy : fy = ra <;> simp [hx, hy] <;> omega
/-- An edge (v in the list of u) forces u to be a vertex of the graph. -/
theorem getD_lt_size (g : Graph) (u v : Nat) (h : v ∈ g.getD u []) : u < g.size := by
  refine Nat.lt_of_not_ge fun hcon => ?_
  have hnil : g.getD u [] = [] := by
    simp [Array.getD, Nat.not_lt.mpr hcon]
  rw [hnil] at h
  exact List.not_mem_nil h

/-- Membership in the edge list of the graph. -/
theorem mem_graphPairs (g : Graph) (a b : Nat) :
    (a, b) ∈ graphPairs g ↔ a < g.size ∧ b ∈ g.getD a [] := by
  unfold graphPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, v, hv, rfl, rfl⟩
    exact ⟨hu, hv⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl, rfl⟩

/-- Equivalence closure of any edge list with the given membership property is connectedness. -/
theorem joined_iff_connected_of (g : Graph) (ps : List (Nat × Nat))
    (hps : ∀ a b, (a, b) ∈ ps ↔ a < g.size ∧ b ∈ g.getD a []) (x y : Nat) :
    Joined ps x y ↔ Connected g x y := by
  constructor
  · intro h
    induction h with
    | refl z => exact Connected.refl z
    | base a b hab => exact Connected.edge a b ((hps a b).mp hab).2
    | symm a b _ ih => exact Connected.symm a b ih
    | trans a b c _ _ ih1 ih2 => exact Connected.trans a b c ih1 ih2
  · intro h
    induction h with
    | refl z => exact Joined.refl _ z
    | edge u v hv => exact Joined.base _ u v ((hps u v).mpr ⟨getD_lt_size g u v hv, hv⟩)
    | symm u v _ ih => exact Joined.symm _ u v ih
    | trans u v w _ _ ih1 ih2 => exact Joined.trans _ u v w ih1 ih2

/-- The equivalence closure of the graph's edges is connectedness. -/
theorem joined_iff_connected (g : Graph) (x y : Nat) :
    Joined (graphPairs g) x y ↔ Connected g x y :=
  joined_iff_connected_of g (graphPairs g) (mem_graphPairs g) x y

/-- A root is fixed by find: finding the root of an element again gives the root. -/
theorem root_idem (p : Array Nat) (hp : ParentLe p) (v : Nat) :
    ufFind p (ufFind p v) = ufFind p v := by
  have hr := ufFind_root p hp v
  apply ufFind_eq_self
  rw [hr]
  exact Nat.lt_irrefl _

/-- The distinct elements of any list form a list without repetitions. -/
theorem eraseDups_nodup : ∀ (n : Nat) (l : List Nat), l.length ≤ n → l.eraseDups.Nodup
  | 0, l, h => by
    cases l with
    | nil => simp
    | cons a t => simp at h
  | n + 1, [], _ => by simp
  | n + 1, a :: t, h => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨?_, eraseDups_nodup n _ ?_⟩
    · intro hmem
      rw [List.mem_eraseDups] at hmem
      simp at hmem
    · have h1 := List.length_filter_le (fun b => !b == a) t
      simp only [List.length_cons] at h
      omega

/-- After any sequence of unions, two elements are in the same set exactly when they are joined by the equivalence closure of the unioned pairs. -/
theorem ufFind_eq_iff_joined (pairs : List (Nat × Nat)) (n x y : Nat)
    (hp : ∀ e ∈ pairs, e.1 < n ∧ e.2 < n) :
    ufFind (ufState pairs n) x = ufFind (ufState pairs n) y ↔ Joined pairs x y := by
  have hr0 : ∀ e ∈ pairs, e.1 < (Array.range n).size ∧ e.2 < (Array.range n).size := by
    intro e he
    rw [Array.size_range]
    exact hp e he
  have hinv0 : ∀ z, Joined pairs z (ufFind (Array.range n) z) := by
    intro z
    rw [ufFind_range]
    exact Joined.refl _ z
  constructor
  · intro h
    have key := runUnions_joined pairs pairs (Array.range n) (range_parentLe n) hr0
      (fun e he => he) hinv0
    have k1 := key x
    have k2 := key y
    unfold ufState at h
    rw [h] at k1
    exact Joined.trans _ _ _ _ k1 (Joined.symm _ _ _ k2)
  · intro h
    unfold ufState
    induction h with
    | refl z => rfl
    | base a b hab => exact runUnions_mem_eq pairs _ (range_parentLe n) hr0 (a, b) hab
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Two vertices have the same label exactly when they are connected. -/
theorem labelOf_eq_iff_connected (g : Graph) (hg : ∀ u v, v ∈ g.getD u [] → v < g.size)
    (x y : Nat) :
    labelOf g x = labelOf g y ↔ Connected g x y := by
  rw [← joined_iff_connected g x y]
  have hp : ∀ e ∈ graphPairs g, e.1 < g.size ∧ e.2 < g.size := by
    intro e he
    obtain ⟨a, b⟩ := e
    have h := (mem_graphPairs g a b).mp he
    exact ⟨h.1, hg a b h.2⟩
  exact ufFind_eq_iff_joined (graphPairs g) g.size x y hp

/-- The number of components equals the number of distinct component labels. -/
theorem componentCount_eq_distinct_labels (g : Graph) :
    componentCount g = ((List.range g.size).map (labelOf g)).eraseDups.length := by
  unfold componentCount
  apply List.Perm.length_eq
  have hpar : ParentLe (labelState g) := ufState_parentLe _ _
  have hnd1 : ((List.range g.size).filter fun v => labelOf g v == v).Nodup :=
    List.Nodup.sublist List.filter_sublist List.nodup_range
  have hnd2 : ((List.range g.size).map (labelOf g)).eraseDups.Nodup :=
    eraseDups_nodup _ _ (Nat.le_refl _)
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro a
  rw [List.mem_filter, List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨hmem, hbeq⟩
    refine ⟨a, hmem, ?_⟩
    simpa using hbeq
  · rintro ⟨v, hv, hlab⟩
    subst hlab
    refine ⟨?_, ?_⟩
    · have hle : labelOf g v ≤ v := ufFind_le _ v
      have hvn : v < g.size := List.mem_range.mp hv
      exact List.mem_range.mpr (Nat.lt_of_le_of_lt hle hvn)
    · simp only [beq_iff_eq]
      exact root_idem (labelState g) hpar v
