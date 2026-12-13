/-
Depth-first search on a directed graph, with a visited array: complete proofs.

This file has the same definitions and theorem statements as the statements
file, now fully proved.

Termination: each recursive call either marks a new vertex, which lowers the
number of unvisited vertices, or keeps the visited array and pops one element
off the stack. The measure is therefore the pair (unvisited count, stack length)
ordered lexicographically.

Soundness and completeness go through invariants on the state (stack, visited):
soundness says that everything marked or on the stack is reachable; completeness
says that every visited vertex has all its out-neighbours visited or on the
stack. At the end the stack is empty, so the visited set is closed under
out-neighbours, and an induction on reachability finishes the proof.
-/

/-- A graph is well formed when every neighbour of every vertex is a valid vertex
index, that is, smaller than the number of vertices. -/
def WellFormed (g : Array (List Nat)) : Prop :=
  ∀ u (hu : u < g.size), ∀ v ∈ g[u], v < g.size

/-- Helper: a visited flag at a valid index is either true or false. -/
theorem visited_getElem_cases (vis : Array Bool) (v : Nat) (h : v < vis.size) :
    vis[v]? = some true ∨ vis[v]? = some false := by
  rw [Array.getElem?_eq_getElem h]
  cases vis[v] <;> simp

/-- Helper: a flag that is `some _` lies at a valid index. -/
theorem visited_lt_of_some (vis : Array Bool) (v : Nat) (b : Bool)
    (h : vis[v]? = some b) : v < vis.size := by
  rcases Nat.lt_or_ge v vis.size with hlt | hge
  · exact hlt
  · rw [Array.getElem?_eq_none hge] at h
    cases h

/-- Helper: marking a flag that was unvisited strictly lowers the count of
unvisited flags. -/
theorem countP_set_lt (vis : Array Bool) (v : Nat) (h : vis[v]? = some false) :
    (vis.setIfInBounds v true).toList.countP (fun b => !b) <
      vis.toList.countP (fun b => !b) := by
  have hv : v < vis.size := visited_lt_of_some vis v false h
  have hget : vis.toList[v]? = some false := by
    rw [Array.getElem?_toList]
    exact h
  have hlt : v < vis.toList.length := by
    simp only [Array.length_toList]
    exact hv
  have hval : vis.toList[v] = false := by
    rw [List.getElem?_eq_getElem hlt] at hget
    injection hget
  have hpos : 0 < vis.toList.countP (fun b => !b) := by
    rw [List.countP_pos_iff]
    exact ⟨vis.toList[v], List.getElem_mem hlt, by rw [hval]; rfl⟩
  rw [Array.toList_setIfInBounds, List.countP_set hlt]
  simp only [hval, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Helper: marking a valid index true keeps every true flag true. -/
theorem setTrue_mono (vis : Array Bool) (v x : Nat) (h : vis[x]? = some true) :
    (vis.setIfInBounds v true)[x]? = some true := by
  rw [Array.getElem?_setIfInBounds]
  by_cases hvx : v = x
  · subst hvx
    simp [visited_lt_of_some vis v true h]
  · simp only [hvx, ↓reduceIte]
    exact h

/-- Helper: after marking a valid index `v` true, it is true. -/
theorem setTrue_self (vis : Array Bool) (v : Nat) (hv : v < vis.size) :
    (vis.setIfInBounds v true)[v]? = some true := by
  simp [hv]

/-- One step-by-step run of depth-first search: the stack holds the vertices still
to explore, and the array holds the visited flags. -/
def dfsAux (g : Array (List Nat)) : List Nat → Array Bool → Array Bool
  | [], visited => visited
  | v :: rest, visited =>
    if visited[v]? = some false then
      dfsAux g ((g[v]?.getD []) ++ rest) (visited.setIfInBounds v true)
    else
      dfsAux g rest visited
termination_by stack visited => (visited.toList.countP (fun b => !b), stack.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (countP_set_lt _ _ (by assumption))
    | exact Prod.Lex.right _ (by simp)

/-- The visited array of a depth-first search from the source vertex `s`. -/
def dfs (g : Array (List Nat)) (s : Nat) : Array Bool :=
  dfsAux g [s] (Array.replicate g.size false)

/-- `Reachable g s v`: there is a path in `g` from `s` to `v`. -/
inductive Reachable (g : Array (List Nat)) (s : Nat) : Nat → Prop
  | refl : Reachable g s s
  | step {u v : Nat} : Reachable g s u → v ∈ g[u]?.getD [] → Reachable g s v

/-- Soundness of the search, as an invariant: if every stacked vertex and every
visited vertex is reachable, so is every vertex marked by the run. -/
theorem dfsAux_sound (g : Array (List Nat)) (s : Nat) :
    ∀ (stack : List Nat) (visited : Array Bool),
      (∀ x ∈ stack, Reachable g s x) →
      (∀ w : Nat, visited[w]? = some true → Reachable g s w) →
      ∀ w : Nat, (dfsAux g stack visited)[w]? = some true → Reachable g s w := by
  intro stack visited
  induction stack, visited using dfsAux.induct g with
  | case1 visited =>
    intro _ h2 w hw
    unfold dfsAux at hw
    exact h2 w hw
  | case2 v rest visited hvis ih =>
    intro h1 h2 w hw
    unfold dfsAux at hw
    simp only [hvis, ↓reduceIte] at hw
    refine ih ?_ ?_ w hw
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact Reachable.step (h1 v List.mem_cons_self) hx
      · exact h1 x (List.mem_cons_of_mem _ hx)
    · intro x hx
      by_cases hxv : v = x
      · subst hxv
        exact h1 v List.mem_cons_self
      · simp only [Array.getElem?_setIfInBounds, hxv, ↓reduceIte] at hx
        exact h2 x hx
  | case3 v rest visited hvis ih =>
    intro h1 h2 w hw
    unfold dfsAux at hw
    simp only [hvis, ↓reduceIte] at hw
    exact ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) h2 w hw

/-- Soundness: every vertex marked as visited by the search from `s` is reachable
from `s`. -/
theorem dfs_sound (g : Array (List Nat)) (s v : Nat)
    (h : (dfs g s)[v]? = some true) : Reachable g s v := by
  unfold dfs at h
  refine dfsAux_sound g s [s] (Array.replicate g.size false) ?_ ?_ v h
  · intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    exact Reachable.refl
  · intro w hw
    simp [Array.getElem?_replicate] at hw

/-- Completeness of the search, as an invariant. Every visited vertex has its
out-neighbours visited or on the stack, and all stacked vertices are valid. Then
the final visited array contains the visited and stacked vertices it started
with, and it is closed under out-neighbours. -/
theorem dfsAux_complete (g : Array (List Nat)) (hg : WellFormed g) :
    ∀ (stack : List Nat) (visited : Array Bool),
      visited.size = g.size →
      (∀ x ∈ stack, x < g.size) →
      (∀ u : Nat, visited[u]? = some true → ∀ w ∈ g[u]?.getD [],
        visited[w]? = some true ∨ w ∈ stack) →
      ((∀ x ∈ stack, (dfsAux g stack visited)[x]? = some true) ∧
       (∀ x : Nat, visited[x]? = some true → (dfsAux g stack visited)[x]? = some true) ∧
       (∀ u : Nat, (dfsAux g stack visited)[u]? = some true →
          ∀ w ∈ g[u]?.getD [], (dfsAux g stack visited)[w]? = some true)) := by
  intro stack visited
  induction stack, visited using dfsAux.induct g with
  | case1 visited =>
    intro _ _ hIa
    unfold dfsAux
    refine ⟨fun x hx => absurd hx List.not_mem_nil, fun x hx => hx, fun u hu w hw => ?_⟩
    rcases hIa u hu w hw with h | h
    · exact h
    · exact absurd h List.not_mem_nil
  | case2 v rest visited hvis ih =>
    intro hsz hst hIa
    have hv : v < g.size := hst v List.mem_cons_self
    have hsz' : (visited.setIfInBounds v true).size = g.size := by
      rw [Array.size_setIfInBounds, hsz]
    have hst' : ∀ x ∈ (g[v]?.getD []) ++ rest, x < g.size := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · have hx' : x ∈ g[v] := by
          rw [Array.getElem?_eq_getElem hv] at hx
          simpa using hx
        exact hg v hv x hx'
      · exact hst x (List.mem_cons_of_mem _ hx)
    have hIa' : ∀ u : Nat, (visited.setIfInBounds v true)[u]? = some true → ∀ w ∈ g[u]?.getD [],
        (visited.setIfInBounds v true)[w]? = some true ∨ w ∈ (g[v]?.getD []) ++ rest := by
      intro u hu w hw
      by_cases huv : v = u
      · subst huv
        right
        exact List.mem_append_left _ hw
      · have hu' : visited[u]? = some true := by
          simp only [Array.getElem?_setIfInBounds, huv, ↓reduceIte] at hu
          exact hu
        rcases hIa u hu' w hw with h | h
        · by_cases hvw : v = w
          · subst hvw
            left
            exact setTrue_self visited v (by rw [hsz]; exact hv)
          · left
            simp only [Array.getElem?_setIfInBounds, hvw, ↓reduceIte]
            exact h
        · rcases List.mem_cons.mp h with h1 | h1
          · left
            rw [h1]
            exact setTrue_self visited v (by rw [hsz]; exact hv)
          · right
            exact List.mem_append_right _ h1
    obtain ⟨c1, c2, c3⟩ := ih hsz' hst' hIa'
    unfold dfsAux
    simp only [hvis, ↓reduceIte]
    refine ⟨?_, ?_, c3⟩
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with h1 | h1
      · rw [h1]
        exact c2 v (setTrue_self visited v (by rw [hsz]; exact hv))
      · exact c1 x (List.mem_append_right _ h1)
    · intro x hx
      exact c2 x (setTrue_mono visited v x hx)
  | case3 v rest visited hvis ih =>
    intro hsz hst hIa
    have hv : v < g.size := hst v List.mem_cons_self
    have hvt : visited[v]? = some true := by
      rcases visited_getElem_cases visited v (by rw [hsz]; exact hv) with h | h
      · exact h
      · exact absurd h hvis
    have hIa' : ∀ u : Nat, visited[u]? = some true → ∀ w ∈ g[u]?.getD [],
        visited[w]? = some true ∨ w ∈ rest := by
      intro u hu w hw
      rcases hIa u hu w hw with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with h1 | h1
        · exact Or.inl (by rw [h1]; exact hvt)
        · exact Or.inr h1
    have hst' : ∀ x ∈ rest, x < g.size := fun x hx => hst x (List.mem_cons_of_mem _ hx)
    obtain ⟨c1, c2, c3⟩ := ih hsz hst' hIa'
    unfold dfsAux
    simp only [hvis, ↓reduceIte]
    refine ⟨?_, c2, c3⟩
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with h1 | h1
    · rw [h1]
      exact c2 v hvt
    · exact c1 x h1

/-- Completeness: in a well formed graph, every vertex reachable from a valid
source `s` is marked as visited by the search from `s`. -/
theorem dfs_complete (g : Array (List Nat)) (hg : WellFormed g) (s : Nat)
    (hs : s < g.size) (v : Nat) (hr : Reachable g s v) :
    (dfs g s)[v]? = some true := by
  have key := dfsAux_complete g hg [s] (Array.replicate g.size false)
    (by simp)
    (by
      intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]
      exact hs)
    (by
      intro u hu
      simp [Array.getElem?_replicate] at hu)
  obtain ⟨c1, c2, c3⟩ := key
  unfold dfs
  have hs' := c1 s (List.mem_singleton_self s)
  induction hr with
  | refl => exact hs'
  | step hu hw ih => exact c3 _ ih _ hw
