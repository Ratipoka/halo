/-
  Example 81: Kruskal Minimum Spanning Tree (proofs)

  Kruskal's algorithm on an undirected weighted graph with vertices 0, ..., n-1.
  An edge is a triple (u, v, w): endpoints u and v, weight w. The algorithm sorts
  the edges by weight (insertion sort) and scans them in that order, keeping an
  edge exactly when its endpoints lie in different sets of a union-find structure
  (the structure of example 80: parent array, `ufFind` follows parents to a root,
  `ufUnion` attaches the larger root below the smaller one). Each kept edge is
  then merged into the union-find structure.

  To be proven: the kept edges form a forest, meaning that each kept edge joins
  two vertices not already connected by the kept edges before it; for a connected
  graph the kept edges connect all vertices; and for a connected graph the kept
  edges number exactly n - 1.

  Not formalized here: the guarantee that the total weight of the kept edges is
  minimal among all spanning trees. The sorting step that this guarantee relies on
  is implemented (see `sortByWeight`), but its optimality proof is not included.
-/

/-- Insert an edge into a list already sorted by weight, before the first edge of larger weight. -/
def insertByWeight (e : Nat × Nat × Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => [e]
  | f :: fs => if e.2.2 ≤ f.2.2 then e :: f :: fs else f :: insertByWeight e fs

/-- Sort a list of weighted edges by weight, by insertion. -/
def sortByWeight : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | e :: es => insertByWeight e (sortByWeight es)

/-- Follow parent pointers from x to the root of its set (parents never point above their own index). -/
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

/-- Kruskal's scan over the sorted edges: keep an edge when its endpoints are in different sets, and merge them. -/
def kruskalAux : List (Nat × Nat × Nat) → Array Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | (u, v, w) :: es, p =>
    if ufFind p u = ufFind p v then kruskalAux es p
    else (u, v, w) :: kruskalAux es (ufUnion p u v)

/-- Kruskal's algorithm on n vertices: sort the edges by weight and keep the edges that join different sets. -/
def kruskal (n : Nat) (edges : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  kruskalAux (sortByWeight edges) (Array.range n)

/-- Equivalence closure of a list of pairs: x and y are joined if they are equal, or linked by a chain of pairs read in either direction. -/
inductive Joined : List (Nat × Nat) → Nat → Nat → Prop
  | refl (ps : List (Nat × Nat)) (x : Nat) : Joined ps x x
  | base (ps : List (Nat × Nat)) (a b : Nat) : (a, b) ∈ ps → Joined ps a b
  | symm (ps : List (Nat × Nat)) (a b : Nat) : Joined ps a b → Joined ps b a
  | trans (ps : List (Nat × Nat)) (a b c : Nat) : Joined ps a b → Joined ps b c → Joined ps a c

/-- The endpoints of weighted edges, as pairs. -/
def endpoints (es : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  es.map fun e => (e.1, e.2.1)

/-- Perform a sequence of unions, given as pairs (a, b), in order. -/
def runUnions : List (Nat × Nat) → Array Nat → Array Nat
  | [], p => p
  | (a, b) :: rest, p => runUnions rest (ufUnion p a b)

/-- The parent array after the given unions, starting from the singleton partition of 0, ..., n-1. -/
def ufState (pairs : List (Nat × Nat)) (n : Nat) : Array Nat :=
  runUnions pairs (Array.range n)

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

theorem insertByWeight_perm (e : Nat × Nat × Nat) : ∀ (l : List (Nat × Nat × Nat)),
    (insertByWeight e l).Perm (e :: l)
  | [] => List.Perm.refl _
  | f :: fs => by
    rw [insertByWeight]
    by_cases h : e.2.2 ≤ f.2.2
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact (List.Perm.cons f (insertByWeight_perm e fs)).trans (List.Perm.swap e f fs)

theorem sortByWeight_perm : ∀ (es : List (Nat × Nat × Nat)), (sortByWeight es).Perm es
  | [] => List.Perm.refl _
  | e :: es => by
    rw [sortByWeight]
    exact (insertByWeight_perm e (sortByWeight es)).trans (List.Perm.cons e (sortByWeight_perm es))

theorem kruskalAux_sub : ∀ (es : List (Nat × Nat × Nat)) (p : Array Nat),
    ∀ x ∈ kruskalAux es p, x ∈ es
  | [], _, x, hx => by
    rw [kruskalAux] at hx
    exact absurd hx List.not_mem_nil
  | (u, v, w) :: es, p, x, hx => by
    rw [kruskalAux] at hx
    by_cases hr : ufFind p u = ufFind p v
    · rw [ite_eq_left hr] at hx
      exact List.mem_cons_of_mem _ (kruskalAux_sub es p x hx)
    · rw [ite_eq_right hr] at hx
      rcases List.mem_cons.mp hx with h | h
      · rw [h]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (kruskalAux_sub es _ x h)

theorem endpoints_range (es : List (Nat × Nat × Nat)) (p : Array Nat)
    (hr : ∀ f ∈ es, f.1 < p.size ∧ f.2.1 < p.size) :
    ∀ q ∈ endpoints (kruskalAux es p), q.1 < p.size ∧ q.2 < p.size := by
  intro q hq
  obtain ⟨f, hf, hfq⟩ := List.mem_map.mp hq
  have hfe := kruskalAux_sub es p f hf
  have := hr f hfe
  rw [← hfq]
  exact this

theorem runUnions_append_single : ∀ (acc : List (Nat × Nat)) (p : Array Nat) (a b : Nat),
    runUnions (acc ++ [(a, b)]) p = ufUnion (runUnions acc p) a b
  | [], _, _, _ => rfl
  | (c, d) :: rest, p, a, b => by
    simp only [List.cons_append, runUnions]
    exact runUnions_append_single rest (ufUnion p c d) a b

/-- Forest property for a scan starting from the unions of acc. -/
theorem kruskalAux_forest : ∀ (es : List (Nat × Nat × Nat)) (n : Nat) (acc : List (Nat × Nat)),
    (∀ q ∈ acc, q.1 < n ∧ q.2 < n) → (∀ e ∈ es, e.1 < n ∧ e.2.1 < n) →
    ∀ (P : List (Nat × Nat × Nat)) (e : Nat × Nat × Nat) (S : List (Nat × Nat × Nat)),
      kruskalAux es (runUnions acc (Array.range n)) = P ++ e :: S →
      ¬ Joined (acc ++ endpoints P) e.1 e.2.1
  | [], n, acc, _, _, P, e, S, h => by
    rw [kruskalAux] at h
    cases P <;> simp at h
  | (u, v, w) :: es, n, acc, hacc, hE, P, e, S, h => by
    have hu := hE (u, v, w) List.mem_cons_self
    have hE' : ∀ f ∈ es, f.1 < n ∧ f.2.1 < n := fun f hf => hE f (List.mem_cons_of_mem _ hf)
    rw [kruskalAux] at h
    by_cases hr : ufFind (runUnions acc (Array.range n)) u = ufFind (runUnions acc (Array.range n)) v
    · rw [ite_eq_left hr] at h
      exact kruskalAux_forest es n acc hacc hE' P e S h
    · rw [ite_eq_right hr] at h
      rw [← runUnions_append_single acc (Array.range n) u v] at h
      cases P with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, _⟩ := h
        intro hj
        simp only [endpoints, List.map_nil, List.append_nil] at hj
        exact hr ((ufFind_eq_iff_joined acc n u v hacc).mpr hj)
      | cons f P' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hK⟩ := h
        have hacc2 : ∀ q ∈ acc ++ [(u, v)], q.1 < n ∧ q.2 < n := by
          intro q hq
          rcases List.mem_append.mp hq with h1 | h1
          · exact hacc q h1
          · rw [List.mem_singleton.mp h1]
            exact hu
        have hthis := kruskalAux_forest es n (acc ++ [(u, v)]) hacc2 hE' P' e S hK
        have hlist : acc ++ endpoints ((u, v, w) :: P') = (acc ++ [(u, v)]) ++ endpoints P' := by
          simp [endpoints, List.append_assoc]
        intro hj
        exact hthis (hlist ▸ hj)


/-- Scanning edges keeps each scanned edge's endpoints in one set of the final structure. -/
theorem kruskalAux_ufeq : ∀ (es : List (Nat × Nat × Nat)) (p : Array Nat), ParentLe p →
    (∀ e ∈ es, e.1 < p.size ∧ e.2.1 < p.size) →
    ∀ e ∈ es, ufFind (runUnions (endpoints (kruskalAux es p)) p) e.1 =
      ufFind (runUnions (endpoints (kruskalAux es p)) p) e.2.1
  | [], _, _, _, e, he => absurd he List.not_mem_nil
  | (u, v, w) :: es, p, hp, hr, e, he => by
    have hr' : ∀ f ∈ es, f.1 < p.size ∧ f.2.1 < p.size := fun f hf => hr f (List.mem_cons_of_mem _ hf)
    have hu : u < p.size ∧ v < p.size := hr (u, v, w) List.mem_cons_self
    rw [kruskalAux]
    by_cases hrj : ufFind p u = ufFind p v
    · rw [ite_eq_left hrj]
      rcases List.mem_cons.mp he with rfl | he'
      · exact runUnions_congr (endpoints (kruskalAux es p)) p hp
          (fun q hq => endpoints_range es p hr' q hq) u v hrj
      · exact kruskalAux_ufeq es p hp hr' e he'
    · rw [ite_eq_right hrj]
      have hp' := ufUnion_parentLe p u v hp
      have hsz : ∀ f ∈ es, f.1 < (ufUnion p u v).size ∧ f.2.1 < (ufUnion p u v).size := by
        intro f hf
        rw [ufUnion_size]
        exact hr' f hf
      rcases List.mem_cons.mp he with rfl | he'
      · have hsame := ufUnion_same_pair p u v hp hu.1 hu.2
        simp only [endpoints, List.map_cons, runUnions]
        exact runUnions_congr (endpoints (kruskalAux es (ufUnion p u v))) (ufUnion p u v) hp'
          (fun q hq => endpoints_range es (ufUnion p u v) hsz q hq) u v hsame
      · exact kruskalAux_ufeq es (ufUnion p u v) hp' hsz e he'


/-- The number of roots (elements that are their own parent) among 0, ..., n-1. -/
def rootCount (p : Array Nat) (n : Nat) : Nat :=
  ((List.range n).filter fun x => ufFind p x == x).length

theorem rootCount_range (n : Nat) : rootCount (Array.range n) n = n := by
  unfold rootCount
  have h : (List.range n).filter (fun x => ufFind (Array.range n) x == x) = List.range n := by
    rw [List.filter_eq_self]
    intro x _
    simp [ufFind_range]
  rw [h, List.length_range]

theorem isRoot_find (p : Array Nat) (hp : ParentLe p) (x : Nat) :
    ufFind p (ufFind p x) = ufFind p x :=
  ufFind_eq_self p _ (by
    rw [ufFind_root p hp x]
    exact Nat.lt_irrefl _)

/-- A union of two different sets reduces the number of roots by one. -/
theorem rootCount_union (p : Array Nat) (n : Nat) (hp : ParentLe p) (hs : p.size = n)
    (a b : Nat) (ha : a < n) (hb : b < n) (hne : ufFind p a ≠ ufFind p b) :
    rootCount (ufUnion p a b) n + 1 = rootCount p n := by
  have hpa := ufFind_le p a
  have hpb := ufFind_le p b
  have hra := isRoot_find p hp a
  have hrb := isRoot_find p hp b
  have hMlt : min (ufFind p a) (ufFind p b) < max (ufFind p a) (ufFind p b) := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]
      exact h
    · rw [Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h)]
      exact h
  have hMn : max (ufFind p a) (ufFind p b) < n := by
    rcases Nat.le_total (ufFind p a) (ufFind p b) with h | h
    · rw [Nat.max_eq_right h]
      omega
    · rw [Nat.max_eq_left h]
      omega
  have hMroot : ufFind p (max (ufFind p a) (ufFind p b)) = max (ufFind p a) (ufFind p b) := by
    rcases Nat.le_total (ufFind p a) (ufFind p b) with h | h
    · rw [Nat.max_eq_right h]
      exact hrb
    · rw [Nat.max_eq_left h]
      exact hra
  have hmroot : ufFind p (min (ufFind p a) (ufFind p b)) = min (ufFind p a) (ufFind p b) := by
    rcases Nat.le_total (ufFind p a) (ufFind p b) with h | h
    · rw [Nat.min_eq_left h]
      exact hra
    · rw [Nat.min_eq_right h]
      exact hrb
  have hnd1 : ((List.range n).filter fun x => ufFind p x == x).Nodup :=
    List.Nodup.sublist List.filter_sublist List.nodup_range
  have hnd2 : ((List.range n).filter fun x => ufFind (ufUnion p a b) x == x).Nodup :=
    List.Nodup.sublist List.filter_sublist List.nodup_range
  have hMmem : max (ufFind p a) (ufFind p b) ∈ (List.range n).filter fun x => ufFind p x == x := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr hMn, by simpa using hMroot⟩
  have hperm : ((List.range n).filter fun x => ufFind (ufUnion p a b) x == x).Perm
      (((List.range n).filter fun x => ufFind p x == x).erase (max (ufFind p a) (ufFind p b))) := by
    rw [List.perm_ext_iff_of_nodup hnd2 (hnd1.erase _)]
    intro x
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    rw [hnd1.mem_erase_iff]
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    rw [ufUnion_find p a b x hp (by rw [hs]; exact ha) (by rw [hs]; exact hb)]
    by_cases hxM : ufFind p x = max (ufFind p a) (ufFind p b)
    · rw [ite_eq_left hxM]
      have hfalse : ¬ (min (ufFind p a) (ufFind p b) = x) := by
        intro h
        rw [← h, hmroot] at hxM
        omega
      constructor
      · rintro ⟨_, h⟩
        exact absurd h hfalse
      · rintro ⟨hne', _, hfx⟩
        exfalso
        rw [hxM] at hfx
        exact hne' hfx.symm
    · rw [ite_eq_right hxM]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun e => hxM ?_, h1, h2⟩
        rw [e]
        exact hMroot
      · rintro ⟨_, h1, h2⟩
        exact ⟨h1, h2⟩
  unfold rootCount
  have hpos := List.length_pos_of_mem hMmem
  rw [hperm.length_eq, List.length_erase_of_mem hMmem]
  omega

/-- Accepting or skipping edges: the roots plus the kept edges always add up to the root count of the start. -/
theorem rootCount_kruskal : ∀ (es : List (Nat × Nat × Nat)) (p : Array Nat) (n : Nat),
    ParentLe p → p.size = n → (∀ e ∈ es, e.1 < n ∧ e.2.1 < n) →
    rootCount (runUnions (endpoints (kruskalAux es p)) p) n + (kruskalAux es p).length =
      rootCount p n
  | [], p, n, _, _, _ => by
    simp [kruskalAux, endpoints, runUnions]
  | (u, v, w) :: es, p, n, hp, hs, hr => by
    have hu : u < n ∧ v < n := hr (u, v, w) List.mem_cons_self
    have hr' : ∀ f ∈ es, f.1 < n ∧ f.2.1 < n := fun f hf => hr f (List.mem_cons_of_mem _ hf)
    rw [kruskalAux]
    by_cases hrj : ufFind p u = ufFind p v
    · rw [ite_eq_left hrj]
      exact rootCount_kruskal es p n hp hs hr'
    · rw [ite_eq_right hrj]
      have hp' := ufUnion_parentLe p u v hp
      have hs' : (ufUnion p u v).size = n := by
        rw [ufUnion_size]
        exact hs
      have ih := rootCount_kruskal es (ufUnion p u v) n hp' hs' hr'
      have hru := rootCount_union p n hp hs u v hu.1 hu.2 hrj
      simp only [endpoints, List.map_cons, runUnions, List.length_cons] at ih ⊢
      omega

/-- Every element is joined to 0 in the final structure, for a connected graph. -/
theorem kruskal_joined_eq (n : Nat) (edges : List (Nat × Nat × Nat))
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n) :
    ∀ a b, Joined (endpoints edges) a b →
      ufFind (runUnions (endpoints (kruskalAux (sortByWeight edges) (Array.range n))) (Array.range n)) a =
        ufFind (runUnions (endpoints (kruskalAux (sortByWeight edges) (Array.range n))) (Array.range n)) b := by
  have hS : ∀ f ∈ sortByWeight edges, f.1 < n ∧ f.2.1 < n :=
    fun f hf => hE f ((sortByWeight_perm edges).mem_iff.mp hf)
  have hp0 : ∀ f ∈ sortByWeight edges, f.1 < (Array.range n).size ∧ f.2.1 < (Array.range n).size := by
    intro f hf
    rw [Array.size_range]
    exact hS f hf
  have hfe := kruskalAux_ufeq (sortByWeight edges) (Array.range n) (range_parentLe n) hp0
  intro a b hab
  induction hab with
  | refl z => rfl
  | base a b hmem =>
    obtain ⟨f, hf, hfab⟩ := List.mem_map.mp hmem
    have hfe' := hfe f ((sortByWeight_perm edges).mem_iff.mpr hf)
    have hfab' : (f.1, f.2.1) = (a, b) := hfab
    obtain ⟨h1, h2⟩ := Prod.mk.inj hfab'
    rw [← h1, ← h2]
    exact hfe'
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- A list without repetitions whose entries are all 0 and that contains 0 has exactly one element. -/
theorem nodup_zero_length : ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x = 0) → 0 ∈ L → L.length = 1
  | [], _, _, h0 => absurd h0 List.not_mem_nil
  | [a], _, _, _ => rfl
  | a :: b :: t, hnd, hall, _ => by
    exfalso
    have ha := hall a List.mem_cons_self
    have hb := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (List.nodup_cons.mp hnd).1 (by rw [ha, hb]; exact List.mem_cons_self)

theorem ufFind_zero_root (f : Array Nat) (hp : ParentLe f) : ufFind f 0 = 0 :=
  ufFind_eq_self f 0 (by
    have := hp 0
    omega)

/-- For a connected graph, the final structure has exactly one root. -/
theorem rootCount_connected (n : Nat) (edges : List (Nat × Nat × Nat))
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n)
    (hconn : ∀ x y, x < n → y < n → Joined (endpoints edges) x y) (hn : 0 < n) :
    rootCount (runUnions (endpoints (kruskalAux (sortByWeight edges) (Array.range n))) (Array.range n)) n = 1 := by
  have hpar : ParentLe (runUnions (endpoints (kruskalAux (sortByWeight edges) (Array.range n))) (Array.range n)) :=
    runUnions_parentLe _ _ (range_parentLe n)
  have hz := ufFind_zero_root _ hpar
  have hcon := kruskal_joined_eq n edges hE
  have hall : ∀ x, x < n → ufFind (runUnions (endpoints (kruskalAux (sortByWeight edges) (Array.range n))) (Array.range n)) x = 0 := by
    intro x hx
    exact (hcon 0 x (hconn 0 x hn hx)).symm.trans hz
  unfold rootCount
  apply nodup_zero_length
  · exact List.Nodup.sublist List.filter_sublist List.nodup_range
  · intro x hx
    rw [List.mem_filter, List.mem_range] at hx
    have h1 := hx.2
    simp only [beq_iff_eq] at h1
    rw [← h1, hall x hx.1]
  · rw [List.mem_filter, List.mem_range]
    refine ⟨hn, ?_⟩
    simp only [beq_iff_eq]
    exact hz


/-- The kept edges of Kruskal form a forest: each kept edge joins two vertices that are not joined by the kept edges before it. -/
theorem kruskal_forest (n : Nat) (edges : List (Nat × Nat × Nat))
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n) :
    ∀ (P : List (Nat × Nat × Nat)) (e : Nat × Nat × Nat) (S : List (Nat × Nat × Nat)),
      kruskal n edges = P ++ e :: S → ¬ Joined (endpoints P) e.1 e.2.1 := by
  intro P e S h
  have hE' : ∀ f ∈ sortByWeight edges, f.1 < n ∧ f.2.1 < n :=
    fun f hf => hE f ((sortByWeight_perm edges).mem_iff.mp hf)
  unfold kruskal at h
  have := kruskalAux_forest (sortByWeight edges) n [] (by simp) hE' P e S h
  simpa using this

/-- For a connected graph, the kept edges connect every pair of vertices. -/
theorem kruskal_connects (n : Nat) (edges : List (Nat × Nat × Nat))
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n)
    (hconn : ∀ x y, x < n → y < n → Joined (endpoints edges) x y) :
    ∀ x y, x < n → y < n → Joined (endpoints (kruskal n edges)) x y := by
  intro x y hx hy
  have hS : ∀ f ∈ sortByWeight edges, f.1 < n ∧ f.2.1 < n :=
    fun f hf => hE f ((sortByWeight_perm edges).mem_iff.mp hf)
  have hp0 : ∀ f ∈ sortByWeight edges, f.1 < (Array.range n).size ∧ f.2.1 < (Array.range n).size := by
    intro f hf
    rw [Array.size_range]
    exact hS f hf
  have hfe := kruskalAux_ufeq (sortByWeight edges) (Array.range n) (range_parentLe n) hp0
  have htr : ∀ a b, Joined (endpoints edges) a b →
      ufFind (runUnions (endpoints (kruskalAux (sortByWeight edges) (Array.range n))) (Array.range n)) a =
        ufFind (runUnions (endpoints (kruskalAux (sortByWeight edges) (Array.range n))) (Array.range n)) b := by
    intro a b hab
    induction hab with
    | refl z => rfl
    | base a b hmem =>
      obtain ⟨f, hf, hfab⟩ := List.mem_map.mp hmem
      have hfe' := hfe f ((sortByWeight_perm edges).mem_iff.mpr hf)
      have hfab' : (f.1, f.2.1) = (a, b) := hfab
      obtain ⟨h1, h2⟩ := Prod.mk.inj hfab'
      rw [← h1, ← h2]
      exact hfe'
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hK : ∀ q ∈ endpoints (kruskalAux (sortByWeight edges) (Array.range n)),
      q.1 < n ∧ q.2 < n := by
    intro q hq
    have := endpoints_range (sortByWeight edges) (Array.range n) hp0 q hq
    rw [Array.size_range] at this
    exact this
  have heq := htr x y (hconn x y hx hy)
  unfold kruskal
  exact (ufFind_eq_iff_joined (endpoints (kruskalAux (sortByWeight edges) (Array.range n))) n x y hK).mp heq

/-- For a connected graph on n ≥ 1 vertices, Kruskal keeps exactly n - 1 edges. -/
theorem kruskal_size (n : Nat) (edges : List (Nat × Nat × Nat))
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n)
    (hconn : ∀ x y, x < n → y < n → Joined (endpoints edges) x y) (hn : 0 < n) :
    (kruskal n edges).length = n - 1 := by
  have hS : ∀ f ∈ sortByWeight edges, f.1 < n ∧ f.2.1 < n :=
    fun f hf => hE f ((sortByWeight_perm edges).mem_iff.mp hf)
  have hrc := rootCount_kruskal (sortByWeight edges) (Array.range n) n (range_parentLe n)
    (by rw [Array.size_range]) hS
  rw [rootCount_range] at hrc
  have h1 := rootCount_connected n edges hE hconn hn
  unfold kruskal
  omega
