/-!
# Integer square root by binary search (complete proofs)

Same definitions and theorem statements as the statements file, now proved.

The bisection keeps the invariant `lo < hi`, `lo * lo ≤ n` and `n < hi * hi`
through every step, which the proof of `isqrt_spec` checks by induction on the
window size `hi - lo`. When the window has size one, `hi = lo + 1`, and the
invariant gives exactly `lo * lo ≤ n < (lo + 1) * (lo + 1)`.

The arithmetic on products is handled by rewriting and by treating products as
opaque atoms for `omega`, never by `omega` on two variable factors directly.
-/

/-- One bisection step of the integer square root of `n` on the window with left end `lo`
and right end `hi`: the middle point is tested against `n`, and the half that keeps the
answer is searched next. Once the two ends are adjacent, the left end is returned. -/
def isqrtIn (n lo hi : Nat) : Nat :=
  if h : lo + 1 < hi then
    if (lo + hi) / 2 * ((lo + hi) / 2) ≤ n then isqrtIn n ((lo + hi) / 2) hi
    else isqrtIn n lo ((lo + hi) / 2)
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- The integer square root of `n`, computed by bisection over the window from `0` to
`n + 1`. -/
def isqrt (n : Nat) : Nat :=
  isqrtIn n 0 (n + 1)

/-- The bisection invariant implies the required bounds on its result. -/
theorem isqrtIn_spec_aux (n : Nat) (k : Nat) :
    ∀ (lo hi : Nat), hi - lo ≤ k → lo < hi → lo * lo ≤ n → n < hi * hi →
      isqrtIn n lo hi * isqrtIn n lo hi ≤ n ∧
        n < (isqrtIn n lo hi + 1) * (isqrtIn n lo hi + 1) := by
  induction k with
  | zero =>
    intro lo hi hk hlt hlo hhi
    rw [isqrtIn]
    simp only [show ¬ lo + 1 < hi by omega, ↓reduceDIte]
    have hh : hi = lo + 1 := by omega
    subst hh
    exact ⟨hlo, hhi⟩
  | succ k ih =>
    intro lo hi hk hlt hlo hhi
    rw [isqrtIn]
    split
    · rename_i hwin
      split
      · rename_i hmid
        exact ih _ hi (by omega) (by omega) hmid hhi
      · rename_i hmid
        have hn : n < ((lo + hi) / 2) * ((lo + hi) / 2) := Nat.lt_of_not_le hmid
        exact ih lo _ (by omega) (by omega) hlo hn
    · have hh : hi = lo + 1 := by omega
      subst hh
      exact ⟨hlo, hhi⟩

/-- The integer square root `r = isqrt n` satisfies `r * r ≤ n < (r + 1) * (r + 1)`. -/
theorem isqrt_spec (n : Nat) :
    isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  have hbase : n < (n + 1) * (n + 1) := by
    have h0 : (n + 1) * (n + 1) = n * n + n + n + 1 := by
      simp [Nat.add_mul, Nat.mul_add]
      omega
    rw [h0]
    have := Nat.zero_le (n * n)
    omega
  exact isqrtIn_spec_aux n (n + 1) 0 (n + 1) (by omega) (by omega)
    (Nat.zero_le _) hbase
