/-!
# Binary search in a sorted array (complete proofs)

Same definitions and theorem statements as the statements file, now proved.

- Returned indices: by induction on the window size, a result `some i` is only
  produced at a position where the stored element equals the target.
- Absence: the proof keeps two invariants on the window `[lo, hi)`: every
  position before `lo` holds a value smaller than the target, and every position
  from `hi` on holds a value larger than the target. Sortedness shows that these
  invariants are preserved by each step. When the window is empty, the two
  invariants together cover the whole array, so the target does not occur.
- Termination: both recursive calls shrink the window, which the
  `decreasing_by` proofs check with `omega`.
-/

/-- Binary search in the window `[lo, hi)` of the array `a`, for the value `target`.
The proof `hhi` guarantees that the window lies inside the array. The result is
the index of a position holding `target`, or `none` if the window does not contain
it. -/
def binarySearchIn (a : Array Nat) (target : Nat) (lo hi : Nat) (hhi : hi ≤ a.size) :
    Option Nat :=
  if h : lo < hi then
    if a[lo + (hi - lo) / 2] < target then
      binarySearchIn a target (lo + (hi - lo) / 2 + 1) hi hhi
    else if a[lo + (hi - lo) / 2] = target then
      some (lo + (hi - lo) / 2)
    else
      binarySearchIn a target lo (lo + (hi - lo) / 2) (by omega)
  else none
termination_by hi - lo
decreasing_by all_goals omega

/-- Search for `target` in the whole of the sorted array `a`. -/
def binarySearch (a : Array Nat) (target : Nat) : Option Nat :=
  binarySearchIn a target 0 a.size (Nat.le_refl _)

/-- The midpoint of a non-empty window `[lo, hi)` lies inside the window, so the
search never reads outside it and the computation of the midpoint cannot overflow. -/
theorem midpoint_in_window (lo hi : Nat) (h : lo < hi) :
    lo ≤ lo + (hi - lo) / 2 ∧ lo + (hi - lo) / 2 < hi := by
  constructor <;> omega

/-- A search in a window returns `some i` only at a position holding the target. -/
theorem binarySearchIn_some_aux (a : Array Nat) (target : Nat) (n : Nat) :
    ∀ (lo hi : Nat) (hhi : hi ≤ a.size), hi - lo ≤ n →
      ∀ (i : Nat), binarySearchIn a target lo hi hhi = some i → ∃ hi' : i < a.size, a[i] = target := by
  induction n with
  | zero =>
    intro lo hi hhi hn i h
    rw [binarySearchIn] at h
    split at h
    · exfalso
      omega
    · cases h
  | succ n ih =>
    intro lo hi hhi hn i h
    rw [binarySearchIn] at h
    split at h
    · rename_i hlt
      have hmid : lo + (hi - lo) / 2 < a.size := by omega
      split at h
      · exact ih (lo + (hi - lo) / 2 + 1) hi hhi (by omega) i h
      · split at h
        · rename_i heq
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨hmid, heq⟩
        · exact ih lo (lo + (hi - lo) / 2) (by omega) (by omega) i h
    · cases h

/-- The window is empty, so the two invariants already cover every position of the
array: positions before `lo` hold values below the target, and positions from `hi`
on hold values above it. -/
theorem terminal_not_target (a : Array Nat) (target lo hi : Nat)
    (hle : hi ≤ lo)
    (hL : ∀ (k : Nat) (hk : k < a.size), k < lo → a[k] < target)
    (hR : ∀ (k : Nat) (hk : k < a.size), hi ≤ k → target < a[k]) :
    ∀ (k : Nat) (hk : k < a.size), a[k] ≠ target := by
  intro k hk
  by_cases hkl : k < lo
  · have := hL k hk hkl
    omega
  · have := hR k hk (by omega)
    omega

/-- Under sortedness and the two window invariants, a search that returns `none`
finds no position holding the target. -/
theorem binarySearchIn_none_aux (a : Array Nat)
    (hsorted : ∀ (i j : Nat) (hi : i < a.size) (hj : j < a.size), i < j → a[i] ≤ a[j])
    (target : Nat) (n : Nat) :
    ∀ (lo hi : Nat) (hhi : hi ≤ a.size), hi - lo ≤ n →
      (∀ (k : Nat) (hk : k < a.size), k < lo → a[k] < target) →
      (∀ (k : Nat) (hk : k < a.size), hi ≤ k → target < a[k]) →
      binarySearchIn a target lo hi hhi = none →
      ∀ (k : Nat) (hk : k < a.size), a[k] ≠ target := by
  induction n with
  | zero =>
    intro lo hi hhi hn hL hR h
    exact terminal_not_target a target lo hi (by omega) hL hR
  | succ n ih =>
    intro lo hi hhi hn hL hR h
    rw [binarySearchIn] at h
    split at h
    · rename_i hlt
      have hmid : lo + (hi - lo) / 2 < a.size := by omega
      split at h
      · rename_i hlt2
        refine ih (lo + (hi - lo) / 2 + 1) hi hhi (by omega) ?_ hR h
        intro k hk hk'
        rcases Nat.lt_or_ge k (lo + (hi - lo) / 2) with hk2 | hk2
        · have := hsorted k (lo + (hi - lo) / 2) hk hmid hk2
          omega
        · have hkeq : k = lo + (hi - lo) / 2 := by omega
          subst hkeq
          exact hlt2
      · split at h
        · cases h
        · rename_i hnlt hne
          have hgt : target < a[lo + (hi - lo) / 2] := by
            have hne' : a[lo + (hi - lo) / 2] ≠ target := by simpa using hne
            have hnlt' : ¬ a[lo + (hi - lo) / 2] < target := by simpa using hnlt
            omega
          refine ih lo (lo + (hi - lo) / 2) (by omega) (by omega) hL ?_ h
          intro k hk hk'
          rcases Nat.eq_or_lt_of_le hk' with heq | hlt3
          · subst heq
            exact hgt
          · have := hsorted (lo + (hi - lo) / 2) k hmid hk hlt3
            omega
    · have hle : hi ≤ lo := by omega
      exact terminal_not_target a target lo hi hle hL hR

/-- If the search returns an index `i`, then `i` is a valid index of the array and
the element stored there is the target. -/
theorem binarySearch_some (a : Array Nat) (target : Nat) (i : Nat)
    (h : binarySearch a target = some i) :
    ∃ hi : i < a.size, a[i] = target :=
  binarySearchIn_some_aux a target a.size 0 a.size (Nat.le_refl _) (by omega) i h

/-- If the array is sorted and the search returns `none`, then the target does not
occur anywhere in the array. -/
theorem binarySearch_none (a : Array Nat)
    (hsorted : ∀ (i j : Nat) (hi : i < a.size) (hj : j < a.size), i < j → a[i] ≤ a[j])
    (target : Nat) (h : binarySearch a target = none) :
    ∀ (i : Nat) (hi : i < a.size), a[i] ≠ target :=
  binarySearchIn_none_aux a hsorted target a.size 0 a.size (Nat.le_refl _) (by omega)
    (fun k hk hk' => absurd hk' (by omega))
    (fun k hk hk' => absurd hk' (by omega))
    h
