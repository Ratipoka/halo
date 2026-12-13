/-
  Example 80: Union-Find Structure (proofs)

  Disjoint sets over the vertices 0, ..., n-1, stored as an array of parent
  pointers. Initially every element is its own parent. `ufFind` follows parent
  pointers up to a root. `ufUnion a b` merges the sets of a and b by making the
  larger of the two roots a child of the smaller one, so that each parent index
  is at most the index of the element itself. Following parents therefore always
  decreases the index, which makes `ufFind` terminate without a fuel argument.

  A sequence of unions is applied to the initial array with `runUnions`.

  To be proven: every root is its own parent; after a union the two arguments
  are in the same set; a union merges exactly the two sets it is given and leaves
  all other pairs of elements separated; and "in the same set" after any sequence
  of unions is exactly the equivalence closure of the pairs that were unioned.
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
/-- The root of any element is its own parent in the structure produced by any sequence of unions. -/
theorem ufFind_root_parent (pairs : List (Nat × Nat)) (n x : Nat) :
    (ufState pairs n).getD (ufFind (ufState pairs n) x) (ufFind (ufState pairs n) x) =
      ufFind (ufState pairs n) x := ufFind_root _ (ufState_parentLe pairs n) x

/-- After a union of a and b, the elements a and b belong to the same set. -/
theorem ufUnion_same_set (pairs : List (Nat × Nat)) (n a b : Nat)
    (ha : a < n) (hb : b < n) :
    ufFind (ufUnion (ufState pairs n) a b) a =
      ufFind (ufUnion (ufState pairs n) a b) b := ufUnion_same_pair _ a b (ufState_parentLe pairs n)
    (by rw [ufState_size]; exact ha) (by rw [ufState_size]; exact hb)

/-- A union merges exactly the two sets it is given: after the union, x and y are in the same set if and only if they were already, or both lie in the sets of a and b. -/
theorem ufUnion_same_set_iff (pairs : List (Nat × Nat)) (n a b x y : Nat)
    (ha : a < n) (hb : b < n) :
    ufFind (ufUnion (ufState pairs n) a b) x = ufFind (ufUnion (ufState pairs n) a b) y ↔
      (ufFind (ufState pairs n) x = ufFind (ufState pairs n) y ∨
        ((ufFind (ufState pairs n) x = ufFind (ufState pairs n) a ∨
            ufFind (ufState pairs n) x = ufFind (ufState pairs n) b) ∧
          (ufFind (ufState pairs n) y = ufFind (ufState pairs n) a ∨
            ufFind (ufState pairs n) y = ufFind (ufState pairs n) b))) := by
  have hs : (ufState pairs n).size = n := ufState_size pairs n
  have hpar := ufState_parentLe pairs n
  rw [ufUnion_find _ a b x hpar (by rw [hs]; exact ha) (by rw [hs]; exact hb),
    ufUnion_find _ a b y hpar (by rw [hs]; exact ha) (by rw [hs]; exact hb)]
  exact class_iff_arith _ _ _ _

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
