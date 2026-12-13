/-
  Example 77: Cycle Detection with Three-Color DFS (proofs)

  Detects whether a directed graph on the vertices 0, ..., n-1 (adjacency lists
  `Array (List Nat)`) has a cycle, using depth-first search with three colors:
  white (not yet discovered), gray (on the current DFS path), and black (finished).

  The search is written as an explicit-stack DFS so that it is a single loop. The
  state is:
  * `unv`: the white vertices, not yet discovered;
  * `stack`: the gray vertices, as frames (v, pending) where `pending` lists the
    neighbours of v not yet examined; the top of the stack is the current vertex;
  * `fin`: the black vertices, most recently finished first.

  The loop examines the top frame's next neighbour w. If w is white, it becomes
  the new top frame. If w is gray (already on the stack), the DFS has found a
  back edge and reports a cycle. If w is black, the edge is skipped. When a frame
  has no pending neighbours left, its vertex becomes black. The search returns the
  flag together with the final list of finished vertices.

  To be proven: the flag is true exactly when there is a nonempty path from some
  vertex to itself.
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

/-- The vertices of the gray frames, from the top of the stack down. -/
def stackVerts (stack : List (Nat × List Nat)) : List Nat :=
  stack.map Prod.fst

/-- The total number of neighbours still pending over all gray frames. -/
def pendingTotal (stack : List (Nat × List Nat)) : Nat :=
  (stack.map fun f => f.2.length).sum

/-- Three-color DFS as a loop over the state (white vertices, gray frames, black vertices). Returns whether a back edge was found, and the final black vertices. -/
def dfs (g : Graph) (unv : List Nat) (stack : List (Nat × List Nat)) (fin : List Nat) :
    Bool × List Nat :=
  match stack, unv with
  | [], [] => (false, fin)
  | [], r :: rest0 => dfs g rest0 [(r, g.getD r [])] fin
  | (v, []) :: rest, u => dfs g u rest (v :: fin)
  | (v, w :: ws) :: rest, u =>
    if _h : w ∈ u then
      dfs g (u.erase w) ((w, g.getD w []) :: (v, ws) :: rest) fin
    else if w ∈ stackVerts ((v, w :: ws) :: rest) then
      (true, fin)
    else
      dfs g u ((v, ws) :: rest) fin
termination_by (unv.length, pendingTotal stack, stack.length)
decreasing_by
  all_goals first
    | (have hl := List.length_erase_of_mem _h
       have hp := List.length_pos_of_mem _h
       simp [Prod.lex_def, pendingTotal] <;> omega)
    | (simp [Prod.lex_def, pendingTotal] <;> omega)

/-- Detects a cycle: start with every vertex white and an empty stack and finished list. -/
def hasCycleDFS (g : Graph) : Bool :=
  (dfs g (List.range g.size) [] []).1


theorem path_snoc (g : Graph) {x y z : Nat} (h : NonEmptyPath g x y) (hz : z ∈ g.getD y []) :
    NonEmptyPath g x z := by
  induction h with
  | edge u v hv => exact NonEmptyPath.step u v z hv (NonEmptyPath.edge v z hz)
  | step u v w hv _ ih => exact NonEmptyPath.step u v z hv (ih hz)

/-- Consecutive frames of the stack are linked by edges (the upper vertex is a neighbour of the lower one), and pending neighbours are neighbours of their frame's vertex. -/
def StackOK (g : Graph) : List (Nat × List Nat) → Prop
  | [] => True
  | [(v, pend)] => ∀ w ∈ pend, w ∈ g.getD v []
  | (v, pend) :: (u, pu) :: rest =>
      (∀ w ∈ pend, w ∈ g.getD v []) ∧ v ∈ g.getD u [] ∧ StackOK g ((u, pu) :: rest)

theorem stackOK_tail (g : Graph) (f : Nat × List Nat) (rest : List (Nat × List Nat))
    (h : StackOK g (f :: rest)) : StackOK g rest := by
  obtain ⟨v, pend⟩ := f
  cases rest with
  | nil => trivial
  | cons f2 rest2 =>
    obtain ⟨u, pu⟩ := f2
    exact h.2.2

theorem stackOK_pend (g : Graph) (v : Nat) (pend : List Nat) (rest : List (Nat × List Nat))
    (hs : StackOK g ((v, pend) :: rest)) : ∀ w ∈ pend, w ∈ g.getD v [] := by
  cases rest with
  | nil => exact hs
  | cons f2 rest2 =>
    obtain ⟨u, pu⟩ := f2
    exact hs.1

theorem stack_reach (g : Graph) : ∀ (rest : List (Nat × List Nat)) (f : Nat × List Nat),
    StackOK g (f :: rest) → ∀ x ∈ stackVerts (f :: rest), x = f.1 ∨ NonEmptyPath g x f.1 := by
  intro rest
  induction rest with
  | nil =>
    intro f _ x hx
    simp [stackVerts] at hx
    exact Or.inl hx
  | cons f2 rest2 ih =>
    intro f hs x hx
    obtain ⟨v, pend⟩ := f
    simp only [stackVerts, List.map_cons, List.mem_cons] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · have hs2 : StackOK g (f2 :: rest2) := stackOK_tail g (v, pend) _ hs
      have hI := ih f2 hs2 x (by simpa [stackVerts] using hx)
      have hedge : v ∈ g.getD f2.1 [] := hs.2.1
      rcases hI with hI | hI
      · subst hI
        exact Or.inr (NonEmptyPath.edge _ _ hedge)
      · exact Or.inr (path_snoc g hI hedge)

/-- A gray vertex that is a pending neighbour of the top frame closes a cycle. -/
theorem cycle_of_mem (g : Graph) (v : Nat) (pend : List Nat) (rest : List (Nat × List Nat))
    (hs : StackOK g ((v, pend) :: rest)) (w : Nat) (hw : w ∈ pend)
    (hmem : w ∈ stackVerts ((v, pend) :: rest)) : HasCycle g := by
  have hwv : w ∈ g.getD v [] := stackOK_pend g v pend rest hs w hw
  rcases stack_reach g rest (v, pend) hs w hmem with h | h
  · subst h
    exact ⟨w, NonEmptyPath.edge w w hwv⟩
  · exact ⟨w, path_snoc g h hwv⟩

theorem stackOK_push (g : Graph) (v w : Nat) (ws : List Nat) (rest : List (Nat × List Nat))
    (hs : StackOK g ((v, w :: ws) :: rest)) :
    StackOK g ((w, g.getD w []) :: (v, ws) :: rest) := by
  cases rest with
  | nil =>
    refine ⟨fun x hx => hx, hs w List.mem_cons_self, fun x hx => hs x (List.mem_cons_of_mem _ hx)⟩
  | cons f2 rest2 =>
    obtain ⟨u, pu⟩ := f2
    exact ⟨fun x hx => hx, hs.1 w List.mem_cons_self,
      ⟨fun x hx => hs.1 x (List.mem_cons_of_mem _ hx), hs.2.1, hs.2.2⟩⟩

theorem stackOK_adv (g : Graph) (v w : Nat) (ws : List Nat) (rest : List (Nat × List Nat))
    (hs : StackOK g ((v, w :: ws) :: rest)) : StackOK g ((v, ws) :: rest) := by
  cases rest with
  | nil => exact fun x hx => hs x (List.mem_cons_of_mem _ hx)
  | cons f2 rest2 =>
    obtain ⟨u, pu⟩ := f2
    exact ⟨fun x hx => hs.1 x (List.mem_cons_of_mem _ hx), hs.2.1, hs.2.2⟩

/-- Soundness: a reported cycle is a real cycle. -/
theorem dfs_sound (g : Graph) (unv : List Nat) (stack : List (Nat × List Nat)) (fin : List Nat) :
    StackOK g stack → (dfs g unv stack fin).1 = true → HasCycle g :=
  match stack, unv with
  | [], [] => fun _ h => by
      rw [dfs] at h
      cases h
  | [], r :: rest0 => fun hs h => by
      rw [dfs] at h
      exact dfs_sound g rest0 [(r, g.getD r [])] fin (fun w hw => hw) h
  | (v, []) :: rest, u => fun hs h => by
      rw [dfs] at h
      exact dfs_sound g u rest (v :: fin) (stackOK_tail g _ _ hs) h
  | (v, w :: ws) :: rest, u => fun hs h => by
      by_cases hw : w ∈ u
      · rw [dfs, dite_eq_left hw] at h
        exact dfs_sound g (u.erase w) ((w, g.getD w []) :: (v, ws) :: rest) fin
          (stackOK_push g v w ws rest hs) h
      · by_cases hmem : w ∈ stackVerts ((v, w :: ws) :: rest)
        · exact cycle_of_mem g v (w :: ws) rest hs w List.mem_cons_self hmem
        · rw [dfs, dite_eq_right hw, ite_eq_right hmem] at h
          exact dfs_sound g u ((v, ws) :: rest) fin (stackOK_adv g v w ws rest hs) h
termination_by (unv.length, pendingTotal stack, stack.length)
decreasing_by
  all_goals first
    | (have hl := List.length_erase_of_mem ‹_›
       have hp := List.length_pos_of_mem ‹_›
       simp [Prod.lex_def, pendingTotal] <;> omega)
    | (simp [Prod.lex_def, pendingTotal] <;> omega)

/-- Processed neighbours of each frame: the neighbours of its vertex are a processed prefix followed by the pending ones, and each processed neighbour is finished or belongs to a frame above (listed in A). -/
def Pref (g : Graph) (fin : List Nat) : List Nat → List (Nat × List Nat) → Prop
  | _, [] => True
  | A, (v, pend) :: rest =>
      (∃ P, g.getD v [] = P ++ pend ∧ ∀ p ∈ P, p ∈ fin ∨ p ∈ A) ∧ Pref g fin (v :: A) rest

theorem Pref_transfer (g : Graph) (fin fin' : List Nat) :
    ∀ (st : List (Nat × List Nat)) (A A' : List Nat), Pref g fin A st →
      (∀ p, (p ∈ fin ∨ p ∈ A) → (p ∈ fin' ∨ p ∈ A')) → Pref g fin' A' st := by
  intro st
  induction st with
  | nil => intro A A' _ _; trivial
  | cons f rest ih =>
    intro A A' h hyp
    obtain ⟨v, pend⟩ := f
    obtain ⟨⟨P, hP, hPf⟩, hrest⟩ := h
    refine ⟨⟨P, hP, fun p hp => hyp p (hPf p hp)⟩, ?_⟩
    apply ih (v :: A) (v :: A') hrest
    intro p hp
    rcases hp with hp | hp
    · exact (hyp p (Or.inl hp)).imp_right (List.mem_cons_of_mem _)
    · rcases List.mem_cons.mp hp with h1 | h1
      · exact Or.inr (h1 ▸ List.mem_cons_self)
      · exact (hyp p (Or.inr h1)).imp_right (List.mem_cons_of_mem _)

/-- The invariant of the three-color loop: the three sets partition the vertices, the stack is a chain, processed neighbours of frames are finished or above them, and a finished vertex has all its neighbours finished before it. -/
def QInv (g : Graph) (unv : List Nat) (stack : List (Nat × List Nat)) (fin : List Nat) : Prop :=
  (∀ x, x < g.size → x ∈ unv ∨ x ∈ stackVerts stack ∨ x ∈ fin) ∧
  fin.Nodup ∧ (stackVerts stack).Nodup ∧ unv.Nodup ∧
  (∀ x, x ∈ unv → x ∉ stackVerts stack ∧ x ∉ fin) ∧
  (∀ x, x ∈ stackVerts stack → x ∉ fin) ∧
  StackOK g stack ∧ Pref g fin [] stack ∧
  (∀ x A B, fin = A ++ x :: B → ∀ w ∈ g.getD x [], w ∈ B)

theorem stackVerts_cons (f : Nat × List Nat) (rest : List (Nat × List Nat)) :
    stackVerts (f :: rest) = f.1 :: stackVerts rest := rfl

theorem qinv_root (g : Graph) (fin : List Nat) (r : Nat) (rest0 : List Nat)
    (hq : QInv g (r :: rest0) [] fin) :
    QInv g rest0 [(r, g.getD r [])] fin := by
  obtain ⟨Q0, Qfn, _, Qun, Qud, Qsd, _, _, Q4⟩ := hq
  have hnr := List.nodup_cons.mp Qun
  have hsv : stackVerts [(r, g.getD r [])] = [r] := rfl
  refine ⟨?_, Qfn, ?_, hnr.2, ?_, ?_, ?_, ?_, Q4⟩
  · intro x hx
    rcases Q0 x hx with h | h | h
    · rcases List.mem_cons.mp h with h1 | h1
      · exact Or.inr (Or.inl (by rw [hsv, h1]; exact List.mem_singleton_self r))
      · exact Or.inl h1
    · simp [stackVerts] at h
    · exact Or.inr (Or.inr h)
  · rw [hsv]
    simp
  · intro x hx
    refine ⟨?_, (Qud x (List.mem_cons_of_mem _ hx)).2⟩
    rw [hsv]
    intro h
    rw [List.mem_singleton] at h
    rw [h] at hx
    exact hnr.1 hx
  · intro x hx
    rw [hsv, List.mem_singleton] at hx
    rw [hx]
    exact (Qud r List.mem_cons_self).2
  · exact fun w hw => hw
  · exact ⟨⟨[], by simp, by simp⟩, trivial⟩

theorem qinv_pop (g : Graph) (unv : List Nat) (v : Nat) (rest : List (Nat × List Nat))
    (fin : List Nat) (hq : QInv g unv ((v, []) :: rest) fin) :
    QInv g unv rest (v :: fin) := by
  obtain ⟨Q0, Qfn, Qsn, Qun, Qud, Qsd, Qok, Qpref, Q4⟩ := hq
  have hsv : stackVerts ((v, []) :: rest) = v :: stackVerts rest := rfl
  rw [hsv] at Qsn Qud Qsd Q0
  have hvfin : v ∉ fin := (Qsd v List.mem_cons_self)
  have hnv := List.nodup_cons.mp Qsn
  refine ⟨?_, List.nodup_cons.mpr ⟨hvfin, Qfn⟩, hnv.2, Qun, ?_, ?_, stackOK_tail g _ _ Qok, ?_, ?_⟩
  · intro x hx
    rcases Q0 x hx with h | h | h
    · exact Or.inl h
    · rcases List.mem_cons.mp h with h1 | h1
      · exact Or.inr (Or.inr (h1 ▸ List.mem_cons_self))
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))
  · intro x hx
    refine ⟨fun h => (Qud x hx).1 (List.mem_cons_of_mem _ h), fun h => ?_⟩
    rcases List.mem_cons.mp h with h1 | h1
    · exact (Qud x hx).1 (List.mem_cons.mpr (Or.inl h1))
    · exact (Qud x hx).2 h1
  · intro x hx hxf
    rcases List.mem_cons.mp hxf with h1 | h1
    · exact hnv.1 (h1 ▸ hx)
    · exact Qsd x (List.mem_cons_of_mem _ hx) h1
  · have hpv : Pref g fin [v] rest := Qpref.2
    obtain ⟨⟨P, hP, hPf⟩, _⟩ := Qpref
    refine Pref_transfer g fin (v :: fin) rest [v] [] hpv ?_
    intro p hp
    rcases hp with hp | hp
    · exact Or.inl (List.mem_cons_of_mem _ hp)
    · have hpv : p = v := List.mem_singleton.mp hp
      exact Or.inl (hpv ▸ List.mem_cons_self)
  · intro x A B hAB w hw
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hAB
      obtain ⟨hvx, hfB⟩ := hAB
      subst hfB
      obtain ⟨⟨P, hP, hPf⟩, _⟩ := Qpref
      rw [← hvx] at hw
      rw [hP, List.append_nil] at hw
      rcases hPf w hw with h | h
      · exact h
      · exact absurd h (List.not_mem_nil)
    | cons a A' =>
      simp only [List.cons_append, List.cons.injEq] at hAB
      obtain ⟨rfl, hAB⟩ := hAB
      exact Q4 x A' B hAB w hw

theorem qinv_push (g : Graph) (unv : List Nat) (v w : Nat) (ws : List Nat)
    (rest : List (Nat × List Nat)) (fin : List Nat)
    (hq : QInv g unv ((v, w :: ws) :: rest) fin) (hw : w ∈ unv) :
    QInv g (unv.erase w) ((w, g.getD w []) :: (v, ws) :: rest) fin := by
  obtain ⟨Q0, Qfn, Qsn, Qun, Qud, Qsd, Qok, Qpref, Q4⟩ := hq
  have hsv : stackVerts ((v, w :: ws) :: rest) = v :: stackVerts rest := rfl
  rw [hsv] at Qsn Qud Qsd Q0
  have hwv : w ∉ v :: stackVerts rest := (Qud w hw).1
  have hwfin : w ∉ fin := (Qud w hw).2
  have hsv' : stackVerts ((w, g.getD w []) :: (v, ws) :: rest) = w :: (v :: stackVerts rest) := rfl
  refine ⟨?_, Qfn, ?_, Qun.erase w, ?_, ?_, stackOK_push g v w ws rest Qok, ?_, Q4⟩
  · intro x hx
    rw [hsv']
    rcases Q0 x hx with h | h | h
    · by_cases hxw : x = w
      · exact Or.inr (Or.inl (by rw [hxw]; exact List.mem_cons_self))
      · exact Or.inl ((List.mem_erase_of_ne hxw).mpr h)
    · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
    · exact Or.inr (Or.inr h)
  · rw [hsv']
    exact List.nodup_cons.mpr ⟨hwv, Qsn⟩
  · intro x hx
    have hxu : x ∈ unv := List.mem_of_mem_erase hx
    have hxw : x ≠ w := ((List.Nodup.mem_erase_iff Qun).mp hx).1
    refine ⟨?_, (Qud x hxu).2⟩
    rw [hsv']
    intro hmem
    rcases List.mem_cons.mp hmem with h1 | h1
    · exact hxw h1
    · exact (Qud x hxu).1 h1
  · intro x hx
    rw [hsv'] at hx
    rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1]
      exact hwfin
    · exact Qsd x h1
  · obtain ⟨⟨P, hP, hPf⟩, hrest⟩ := Qpref
    refine ⟨⟨[], by simp, by simp⟩, ?_⟩
    have hyp : ∀ p, (p ∈ fin ∨ p ∈ [v]) → (p ∈ fin ∨ p ∈ [v, w]) :=
      fun p hp => hp.imp id (fun h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
    have hpre : ∀ p ∈ P ++ [w], p ∈ fin ∨ p ∈ [w] := by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact (hPf p h).elim (fun h' => Or.inl h') (fun h' => absurd h' List.not_mem_nil)
      · have hpw : p = w := List.mem_singleton.mp h
        exact Or.inr (hpw ▸ List.mem_singleton_self w)
    exact ⟨⟨P ++ [w], by rw [hP]; simp, hpre⟩, Pref_transfer g fin fin rest [v] [v, w] hrest hyp⟩

theorem qinv_adv (g : Graph) (unv : List Nat) (v w : Nat) (ws : List Nat)
    (rest : List (Nat × List Nat)) (fin : List Nat)
    (hq : QInv g unv ((v, w :: ws) :: rest) fin) (hwf : w ∈ fin) :
    QInv g unv ((v, ws) :: rest) fin := by
  obtain ⟨Q0, Qfn, Qsn, Qun, Qud, Qsd, Qok, Qpref, Q4⟩ := hq
  have hsv : stackVerts ((v, w :: ws) :: rest) = v :: stackVerts rest := rfl
  rw [hsv] at Qsn Qud Qsd Q0
  obtain ⟨⟨P, hP, hPf⟩, hrest⟩ := Qpref
  refine ⟨Q0, Qfn, Qsn, Qun, Qud, Qsd, stackOK_adv g v w ws rest Qok, ?_, Q4⟩
  refine ⟨⟨P ++ [w], by rw [hP]; simp, ?_⟩, hrest⟩
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hPf p h
  · have hpw : p = w := List.mem_singleton.mp h
    rw [hpw]
    exact Or.inl hwf

theorem getD_lt_size (g : Graph) (u v : Nat) (h : v ∈ g.getD u []) : u < g.size := by
  refine Nat.lt_of_not_ge fun hcon => ?_
  have hnil : g.getD u [] = [] := by
    simp [Array.getD, Nat.not_lt.mpr hcon]
  rw [hnil] at h
  exact List.not_mem_nil h

theorem nonempty_lt (g : Graph) {x y : Nat} (h : NonEmptyPath g x y) : x < g.size := by
  induction h with
  | edge u v hv => exact getD_lt_size g u v hv
  | step u v w hv _ _ => exact getD_lt_size g u v hv

/-- Along a nonempty path that starts at a finished vertex x (in the list F), the end point is finished strictly earlier, i.e. lies in the older part of F. -/
theorem path_in_suffix (g : Graph) (F : List Nat)
    (hq4 : ∀ x A B, F = A ++ x :: B → ∀ w ∈ g.getD x [], w ∈ B) :
    ∀ x y, NonEmptyPath g x y → ∀ A B, F = A ++ x :: B → y ∈ B := by
  intro x y hp
  induction hp with
  | edge u v hv =>
    intro A B hF
    exact hq4 u A B hF v hv
  | step u v w hv _ ih =>
    intro A B hF
    have hvB := hq4 u A B hF v hv
    obtain ⟨s, t, hst⟩ := List.append_of_mem hvB
    have hF' : F = (A ++ u :: s) ++ v :: t := by
      rw [hF, hst]
      simp
    have hwt := ih (A ++ u :: s) t hF'
    rw [hst]
    exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hwt))

theorem qinv_init (g : Graph) : QInv g (List.range g.size) [] [] := by
  refine ⟨fun x hx => Or.inl (List.mem_range.mpr hx), List.nodup_nil, List.nodup_nil,
    List.nodup_range, ?_, ?_, trivial, trivial, ?_⟩
  · intro x _
    exact ⟨by simp [stackVerts], fun h => List.not_mem_nil h⟩
  · intro x hx
    simp [stackVerts] at hx
  · intro x A B hAB
    simp at hAB

/-- Completeness: if the search reports no cycle from an invariant state, then every vertex is finished, the finish order respects all edges, and the finished list has no repetitions. -/
theorem dfs_complete (g : Graph) (hg : ∀ u v, v ∈ g.getD u [] → v < g.size)
    (unv : List Nat) (stack : List (Nat × List Nat)) (fin : List Nat) :
    QInv g unv stack fin → (dfs g unv stack fin).1 = false →
      (∀ x, x < g.size → x ∈ (dfs g unv stack fin).2) ∧
      (∀ x A B, (dfs g unv stack fin).2 = A ++ x :: B → ∀ w ∈ g.getD x [], w ∈ B) ∧
      (dfs g unv stack fin).2.Nodup :=
  match stack, unv with
  | [], [] => fun hq _ => by
      rw [dfs]
      obtain ⟨Q0, Qfn, _, _, _, _, _, _, Q4⟩ := hq
      refine ⟨fun x hx => ?_, Q4, Qfn⟩
      rcases Q0 x hx with h1 | h1 | h1
      · exact absurd h1 List.not_mem_nil
      · simp [stackVerts] at h1
      · exact h1
  | [], r :: rest0 => fun hq h => by
      rw [dfs] at h ⊢
      exact dfs_complete g hg rest0 [(r, g.getD r [])] fin (qinv_root g fin r rest0 hq) h
  | (v, []) :: rest, u => fun hq h => by
      rw [dfs] at h ⊢
      exact dfs_complete g hg u rest (v :: fin) (qinv_pop g u v rest fin hq) h
  | (v, w :: ws) :: rest, u => fun hq h => by
      have hwv : w ∈ g.getD v [] := stackOK_pend g v (w :: ws) rest hq.2.2.2.2.2.2.1 w
        List.mem_cons_self
      by_cases hw : w ∈ u
      · rw [dfs, dite_eq_left hw] at h ⊢
        exact dfs_complete g hg (u.erase w) ((w, g.getD w []) :: (v, ws) :: rest) fin
          (qinv_push g u v w ws rest fin hq hw) h
      · by_cases hmem : w ∈ stackVerts ((v, w :: ws) :: rest)
        · rw [dfs, dite_eq_right hw, ite_eq_left hmem] at h
          simp at h
        · rw [dfs, dite_eq_right hw, ite_eq_right hmem] at h ⊢
          have hwsz : w < g.size := hg v w hwv
          have hwfin : w ∈ fin := by
            rcases hq.1 w hwsz with h1 | h1 | h1
            · exact absurd h1 hw
            · exact absurd h1 hmem
            · exact h1
          exact dfs_complete g hg u ((v, ws) :: rest) fin
            (qinv_adv g u v w ws rest fin hq hwfin) h

termination_by (unv.length, pendingTotal stack, stack.length)
decreasing_by
  all_goals first
    | (have hl := List.length_erase_of_mem ‹_›
       have hp := List.length_pos_of_mem ‹_›
       simp [Prod.lex_def, pendingTotal] <;> omega)
    | (simp [Prod.lex_def, pendingTotal] <;> omega)

/-- The three-color DFS reports a cycle exactly when the graph has a cycle. -/
theorem dfs_cycle_iff (g : Graph) (hg : ∀ u v, v ∈ g.getD u [] → v < g.size) :
    hasCycleDFS g = true ↔ HasCycle g := by
  constructor
  · intro h
    unfold hasCycleDFS at h
    exact dfs_sound g _ [] [] trivial h
  · rintro ⟨v, hv⟩
    unfold hasCycleDFS
    refine Classical.byContradiction fun hf => ?_
    have hfalse : (dfs g (List.range g.size) [] []).1 = false := by simpa using hf
    obtain ⟨hall, hq4, hnd⟩ := dfs_complete g hg _ [] [] (qinv_init g) hfalse
    have hvlt : v < g.size := nonempty_lt g hv
    obtain ⟨A, B, hAB⟩ := List.append_of_mem (hall v hvlt)
    have hvB := path_in_suffix g _ hq4 v v hv A B hAB
    rw [hAB] at hnd
    have hsub : (v :: B).Sublist (A ++ v :: B) := List.sublist_append_right A (v :: B)
    have hnd2 := hnd.sublist hsub
    exact (List.nodup_cons.mp hnd2).1 hvB
