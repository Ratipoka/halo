/-!
# Lower bound search in a sorted array (complete proofs)

Same definitions and theorem statements as the statements file, now proved.

The window `[lo, hi)` carries two invariants: every position before `lo` holds an
element below the target, and every position from `hi` on holds an element at
least the target. Sortedness shows that each step keeps them true, and that the
answer, which is the left end of the empty window, lies between the two parts.

- `lowerBoundIn_le_hi` shows that the result never leaves the window.
- `lowerBoundIn_aux` shows the two invariants for the result itself.

Both are proved by induction on a bound `n` for the window size.
-/

/-- Lower bound search restricted to the window `[lo, hi)` of the array `a`. The middle
element of the window decides which half is searched next, and the left end of the
window is returned once the window is empty. -/
def lowerBoundIn (a : Array Nat) (target : Nat) (lo hi : Nat) (hhi : hi ≤ a.size) : Nat :=
  if h : lo < hi then
    if a[lo + (hi - lo) / 2] < target then
      lowerBoundIn a target (lo + (hi - lo) / 2 + 1) hi hhi
    else
      lowerBoundIn a target lo (lo + (hi - lo) / 2) (by omega)
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- The lower bound of `target` in the whole array `a`: the first index whose element
is at least `target`, or the size of the array if every element is smaller. -/
def lowerBound (a : Array Nat) (target : Nat) : Nat :=
  lowerBoundIn a target 0 a.size (Nat.le_refl _)

/-- The result of the search stays inside the window `[lo, hi)`, for any window
with `lo ≤ hi`. -/
theorem lowerBoundIn_le_hi (a : Array Nat) (target : Nat) (n : Nat) :
    ∀ (lo hi : Nat) (hhi : hi ≤ a.size), lo ≤ hi → hi - lo ≤ n →
      lowerBoundIn a target lo hi hhi ≤ hi := by
  induction n with
  | zero =>
    intro lo hi hhi hle hn
    rw [lowerBoundIn]
    simp only [show ¬ lo < hi by omega, ↓reduceDIte]
    omega
  | succ n ih =>
    intro lo hi hhi hle hn
    rw [lowerBoundIn]
    split
    · split
      · exact ih _ hi hhi (by omega) (by omega)
      · exact Nat.le_trans (ih lo _ (by omega) (by omega) (by omega)) (by omega)
    · omega

/-- Invariant-based correctness of the window search. If the window starts with
elements below the target and ends with elements at least the target, then the
result `r` of the search lies inside the window, every position before `r` holds an
element below the target, and every position from `r` on holds an element at least
the target. -/
theorem lowerBoundIn_aux (a : Array Nat)
    (hsorted : ∀ (i j : Nat) (hi : i < a.size) (hj : j < a.size), i < j → a[i] ≤ a[j])
    (target : Nat) (n : Nat) :
    ∀ (lo hi : Nat) (hhi : hi ≤ a.size), lo ≤ hi → hi - lo ≤ n →
      (∀ (k : Nat) (hk : k < a.size), k < lo → a[k] < target) →
      (∀ (k : Nat) (hk : k < a.size), hi ≤ k → target ≤ a[k]) →
      ∀ (r : Nat), lowerBoundIn a target lo hi hhi = r →
        r ≤ hi ∧ (∀ (k : Nat) (hk : k < a.size), k < r → a[k] < target) ∧
          (∀ (k : Nat) (hk : k < a.size), r ≤ k → target ≤ a[k]) := by
  induction n with
  | zero =>
    intro lo hi hhi hle hn hL hR r hr
    rw [lowerBoundIn] at hr
    simp only [show ¬ lo < hi by omega, ↓reduceDIte] at hr
    subst hr
    exact ⟨by omega, fun k hk hk' => hL k hk hk',
      fun k hk hk' => hR k hk (by omega)⟩
  | succ n ih =>
    intro lo hi hhi hle hn hL hR r hr
    rw [lowerBoundIn] at hr
    split at hr
    · rename_i hlt
      have hmid : lo + (hi - lo) / 2 < a.size := by omega
      split at hr
      · rename_i hlt2
        have hL' : ∀ (k : Nat) (hk : k < a.size), k < lo + (hi - lo) / 2 + 1 → a[k] < target := by
          intro k hk hk'
          rcases Nat.lt_or_ge k lo with hkl | hkl
          · exact hL k hk hkl
          · rcases Nat.lt_or_ge k (lo + (hi - lo) / 2) with hk2 | hk2
            · have := hsorted k (lo + (hi - lo) / 2) hk hmid hk2
              omega
            · have hkeq : k = lo + (hi - lo) / 2 := by omega
              subst hkeq
              exact hlt2
        exact ih (lo + (hi - lo) / 2 + 1) hi hhi (by omega) (by omega) hL' hR r hr
      · rename_i hnlt
        have hnlt' : ¬ a[lo + (hi - lo) / 2] < target := by simpa using hnlt
        have hR' : ∀ (k : Nat) (hk : k < a.size), lo + (hi - lo) / 2 ≤ k → target ≤ a[k] := by
          intro k hk hk'
          rcases Nat.eq_or_lt_of_le hk' with heq | hlt3
          · subst heq
            omega
          · have := hsorted (lo + (hi - lo) / 2) k hmid hk hlt3
            have hnlt'' : target ≤ a[lo + (hi - lo) / 2] := by omega
            omega
        obtain ⟨h1, h2, h3⟩ := ih lo (lo + (hi - lo) / 2) (by omega) (by omega) (by omega) hL hR' r hr
        exact ⟨by omega, h2, h3⟩
    · have hlo : lo = hi := by omega
      subst hr
      exact ⟨by omega, fun k hk hk' => hL k hk (by omega),
        fun k hk hk' => hR k hk (by omega)⟩

/-- In a sorted array, every element strictly before the lower bound is smaller than
the target. -/
theorem lowerBound_prefix_lt (a : Array Nat)
    (hsorted : ∀ (i j : Nat) (hi : i < a.size) (hj : j < a.size), i < j → a[i] ≤ a[j])
    (target : Nat) (j : Nat) (hj : j < lowerBound a target) (hja : j < a.size) :
    a[j] < target := by
  obtain ⟨_, h2, _⟩ := lowerBoundIn_aux a hsorted target a.size 0 a.size (Nat.le_refl _)
    (Nat.zero_le _) (by omega)
    (fun k hk hk' => absurd hk' (Nat.not_lt_zero k))
    (fun k hk hk' => absurd hk (Nat.not_lt.2 hk'))
    (lowerBound a target) rfl
  exact h2 j hja hj

/-- In a sorted array, every element from the lower bound onwards is at least the
target. -/
theorem lowerBound_suffix_ge (a : Array Nat)
    (hsorted : ∀ (i j : Nat) (hi : i < a.size) (hj : j < a.size), i < j → a[i] ≤ a[j])
    (target : Nat) (j : Nat) (hj : lowerBound a target ≤ j) (hja : j < a.size) :
    target ≤ a[j] := by
  obtain ⟨_, _, h3⟩ := lowerBoundIn_aux a hsorted target a.size 0 a.size (Nat.le_refl _)
    (Nat.zero_le _) (by omega)
    (fun k hk hk' => absurd hk' (Nat.not_lt_zero k))
    (fun k hk hk' => absurd hk (Nat.not_lt.2 hk'))
    (lowerBound a target) rfl
  exact h3 j hja hj

/-- The lower bound never exceeds the size of the array. -/
theorem lowerBound_le_size (a : Array Nat) (target : Nat) :
    lowerBound a target ≤ a.size :=
  lowerBoundIn_le_hi a target a.size 0 a.size (Nat.le_refl _) (Nat.zero_le _) (by omega)
