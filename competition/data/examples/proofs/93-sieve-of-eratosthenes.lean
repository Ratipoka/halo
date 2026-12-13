/-!
# Sieve of Eratosthenes

The sieve computes all primes up to a bound `n`. It keeps a boolean array with
one entry per number `0, 1, ..., n`, all initially `true`. Then, for each `p` from
`2` upward, if the entry of `p` is still `true` the multiples of `p` starting
at `p * p` are switched to `false`. At the end, the numbers whose entry is still
`true` are the primes up to `n`.

Two helper functions do the work: `crossOut` switches off an arithmetic
progression of positions, and `sieveLoop` runs the outer loop over `p`.

The theorems state that the output of `sieve n` is exactly the set of primes up
to `n`, and that it is strictly increasing.
-/

/-- A natural number `p` is prime when it is at least `2` and its only divisors
are `1` and `p`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Switch to `false` the positions `j`, `j + p`, `j + 2 * p`, ... of the array
(as long as they are inside the array). -/
def crossOut (arr : Array Bool) (p j : Nat) : Array Bool :=
  if _h : 0 < p ∧ j < arr.size then
    crossOut (arr.set! j false) p (j + p)
  else
    arr
termination_by arr.size - j
decreasing_by
  simp only [Array.size_set!]
  omega

/-- The outer loop of the sieve: for each `p` from the value `p` up to `n`, if
position `p` is still `true` then its multiples from `p * p` on are switched off. -/
def sieveLoop (n : Nat) (arr : Array Bool) (p : Nat) : Array Bool :=
  if _h : p ≤ n then
    let arr' := if arr.getD p false then crossOut arr p (p * p) else arr
    sieveLoop n arr' (p + 1)
  else
    arr
termination_by n + 1 - p
decreasing_by
  simp
  omega

/-- The primes up to `n` in increasing order, computed with the sieve. -/
def sieve (n : Nat) : List Nat :=
  let arr0 := ((Array.replicate (n + 1) true).set! 0 false).set! 1 false
  let arr := sieveLoop n arr0 2
  (List.range (n + 1)).filter (fun k => arr.getD k false)


/-- Writing a value at position `i` changes only that position. -/
theorem getD_set_bool (arr : Array Bool) (i : Nat) (x : Bool) (j : Nat) (d : Bool) :
    (arr.set! i x).getD j d = if i = j ∧ j < arr.size then x else arr.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds]
  by_cases h1 : i = j <;> by_cases h2 : j < arr.size <;> simp [h1, h2]

/-- The array of `n + 1` copies of `true` has `true` exactly below `n + 1`. -/
theorem getD_replicate_bool (n k : Nat) :
    (Array.replicate n true).getD k false = decide (k < n) := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  by_cases h : k < n <;> simp [h]

/-- Specification of `crossOut`: positions of the progression `j + t * p` become
`false`, and all other positions are unchanged. -/
theorem crossOut_spec (p : Nat) (hp : 0 < p) : ∀ (N : Nat) (arr : Array Bool) (j : Nat),
    arr.size - j ≤ N →
    (crossOut arr p j).size = arr.size ∧
    ∀ k, k < arr.size →
      ((∀ t, k ≠ j + t * p) → (crossOut arr p j).getD k false = arr.getD k false) ∧
      ((∃ t, k = j + t * p) → (crossOut arr p j).getD k false = false) := by
  intro N
  induction N with
  | zero =>
    intro arr j hN
    have hj : ¬ (0 < p ∧ j < arr.size) := fun h => by have := h.2; omega
    rw [crossOut, dite_eq_right hj]
    refine ⟨rfl, fun k hk => ⟨fun _ => rfl, ?_⟩⟩
    rintro ⟨t, ht⟩
    have : j ≤ j + t * p := Nat.le_add_right j (t * p)
    omega
  | succ N ih =>
    intro arr j hN
    by_cases hj : j < arr.size
    · have hc : 0 < p ∧ j < arr.size := ⟨hp, hj⟩
      rw [crossOut, dite_eq_left hc]
      have hsz : (arr.set! j false).size = arr.size := Array.size_set! arr j false
      obtain ⟨hs, hg⟩ := ih (arr.set! j false) (j + p) (by omega)
      refine ⟨by rw [hs, hsz], fun k hk => ?_⟩
      obtain ⟨hg1, hg2⟩ := hg k (by rw [hsz]; exact hk)
      constructor
      · intro hnot
        have hkj : k ≠ j := fun h => hnot 0 (by simp [h])
        have hnot' : ∀ t, k ≠ (j + p) + t * p := fun t ht' =>
          hnot (t + 1) (by rw [Nat.succ_mul]; omega)
        have hne : ¬ (j = k ∧ k < arr.size) := fun h => hkj h.1.symm
        rw [hg1 hnot', getD_set_bool, ite_eq_right hne]
      · rintro ⟨t, ht⟩
        cases t with
        | zero =>
          have hkj : k = j := by simpa using ht
          have hnot' : ∀ t, k ≠ (j + p) + t * p := fun t ht' => by
            have := Nat.le_add_right ((j + p)) (t * p)
            omega
          have hy : j = k ∧ k < arr.size := ⟨hkj.symm, hk⟩
          rw [hg1 hnot', getD_set_bool, ite_eq_left hy]
        | succ t' =>
          rw [Nat.succ_mul] at ht
          exact hg2 ⟨t', by omega⟩
    · have hc : ¬ (0 < p ∧ j < arr.size) := fun h => hj h.2
      rw [crossOut, dite_eq_right hc]
      refine ⟨rfl, fun k hk => ⟨fun _ => rfl, ?_⟩⟩
      rintro ⟨t, ht⟩
      have : j ≤ j + t * p := Nat.le_add_right j (t * p)
      omega

/-- Invariant of the outer loop when it is about to examine `p`: the array has one
entry per number up to `n`, and the entry of `k` is `true` exactly when `k` is at
least `2` and has no divisor `q` with `2 ≤ q < p` other than itself. -/
def SieveInv (n p : Nat) (arr : Array Bool) : Prop :=
  arr.size = n + 1 ∧
    ∀ k, k ≤ n → (arr.getD k false = true ↔
      (2 ≤ k ∧ ∀ q, 2 ≤ q → q < p → q ∣ k → q = k))

/-- Examining `p` (with `2 ≤ p ≤ n`) keeps the invariant at `p + 1`. -/
theorem sieve_step (n p : Nat) (arr : Array Bool) (hp2 : 2 ≤ p) (hpn : p ≤ n)
    (hI : SieveInv n p arr) :
    SieveInv n (p + 1) (if arr.getD p false = true then crossOut arr p (p * p) else arr) := by
  obtain ⟨hsz, hk⟩ := hI
  by_cases hb : arr.getD p false = true
  · rw [ite_eq_left hb]
    obtain ⟨hcsz, hcg⟩ := crossOut_spec p (by omega) arr.size arr (p * p) (Nat.sub_le _ _)
    refine ⟨hcsz.trans hsz, fun k hkn => ?_⟩
    obtain ⟨hnot, hyes⟩ := hcg k (by omega)
    by_cases hM : ∃ t, k = p * p + t * p
    · obtain ⟨t, ht⟩ := hM
      have hdvd : p ∣ k := ⟨p + t, by rw [ht, Nat.mul_add, Nat.mul_comm t p]⟩
      have hpp : p * p ≥ 2 * p := Nat.mul_le_mul_right p hp2
      have hne : p ≠ k := by omega
      rw [hyes ⟨t, ht⟩]
      constructor
      · intro h
        exact absurd h (by simp)
      · intro hq
        exact absurd (hq.2 p hp2 (by omega) hdvd) hne
    · have hnot' : ∀ t, k ≠ p * p + t * p := fun t ht => hM ⟨t, ht⟩
      rw [hnot hnot']
      constructor
      · intro h
        obtain ⟨h2, hq⟩ := (hk k hkn).1 h
        refine ⟨h2, fun q hq2 hqp hqd => ?_⟩
        by_cases hqlt : q < p
        · exact hq q hq2 hqlt hqd
        · have hqp' : q = p := by omega
          subst hqp'
          obtain ⟨m, hm⟩ := hqd
          by_cases hm1 : m = 0
          · subst hm1
            omega
          by_cases hm2 : m = 1
          · subst hm2
            simp at hm
            omega
          by_cases hmp : m < q
          · exact absurd (hq m (by omega) hmp ⟨q, by rw [hm, Nat.mul_comm]⟩) (by
              have : q * 2 ≤ q * m := Nat.mul_le_mul_left q (by omega)
              omega)
          · obtain ⟨d, hd⟩ : ∃ d, m = q + d := ⟨m - q, by omega⟩
            exact absurd ⟨d, by rw [hm, hd, Nat.mul_add, Nat.mul_comm q d]⟩ hM
      · intro hq
        exact (hk k hkn).2 ⟨hq.1, fun q h1 h2 h3 => hq.2 q h1 (by omega) h3⟩
  · rw [ite_eq_right hb]
    refine ⟨hsz, fun k hkn => ?_⟩
    have hpnot : ¬ (2 ≤ p ∧ ∀ q, 2 ≤ q → q < p → q ∣ p → q = p) :=
      fun h => hb ((hk p hpn).2 h)
    have hcomp : ∃ c, 2 ≤ c ∧ c < p ∧ c ∣ p := by
      refine Classical.byContradiction (fun hc => hpnot ⟨hp2, fun q h1 h2 h3 => ?_⟩)
      exact absurd ⟨q, h1, h2, h3⟩ hc
    obtain ⟨c, hc2, hcp, hcd⟩ := hcomp
    constructor
    · intro h
      obtain ⟨h2, hq⟩ := (hk k hkn).1 h
      refine ⟨h2, fun q hq2 hqp hqd => ?_⟩
      by_cases hqlt : q < p
      · exact hq q hq2 hqlt hqd
      · have hqp' : q = p := by omega
        subst hqp'
        refine Classical.byContradiction (fun hne => ?_)
        obtain ⟨m, hm⟩ := hqd
        have hk0 : k ≠ 0 := by omega
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · subst h0
            simp at hm
            omega
          · exact h0
        have hle : q * 1 ≤ q * m := Nat.mul_le_mul_left q hm1
        rw [Nat.mul_one] at hle
        have hcdk : c ∣ k := Nat.dvd_trans hcd ⟨m, hm⟩
        have := hq c hc2 hcp hcdk
        omega
    · intro hq
      exact (hk k hkn).2 ⟨hq.1, fun q h1 h2 h3 => hq.2 q h1 (by omega) h3⟩

/-- The outer loop keeps the invariant, and ends with the invariant at a value
of `p` that is at least `n + 1`. -/
theorem sieveLoop_inv (n : Nat) : ∀ (N : Nat) (arr : Array Bool) (p : Nat),
    n + 1 - p ≤ N → 2 ≤ p → SieveInv n p arr →
    SieveInv n (max p (n + 1)) (sieveLoop n arr p) := by
  intro N
  induction N with
  | zero =>
    intro arr p hN hp2 hI
    have hp : ¬ p ≤ n := by omega
    rw [sieveLoop, dite_eq_right hp]
    have e : max p (n + 1) = p := by omega
    rw [e]
    exact hI
  | succ N ih =>
    intro arr p hN hp2 hI
    by_cases hp : p ≤ n
    · rw [sieveLoop, dite_eq_left hp]
      have e : max (p + 1) (n + 1) = max p (n + 1) := by omega
      have := ih _ (p + 1) (by omega) (by omega) (sieve_step n p arr hp2 hp hI)
      rw [e] at this
      exact this
    · rw [sieveLoop, dite_eq_right hp]
      have e : max p (n + 1) = p := by omega
      rw [e]
      exact hI

/-- The array that the sieve starts from: all positions true except `0` and `1`. -/
def initArr (n : Nat) : Array Bool :=
  ((Array.replicate (n + 1) true).set! 0 false).set! 1 false

/-- The initial array satisfies the invariant for `p = 2`. -/
theorem init_inv (n : Nat) : SieveInv n 2 (initArr n) := by
  refine ⟨by simp [initArr], fun k hk => ?_⟩
  have hval : (initArr n).getD k false = true ↔ 2 ≤ k := by
    unfold initArr
    rw [getD_set_bool, getD_set_bool, getD_replicate_bool]
    simp only [Array.size_set!, Array.size_replicate]
    by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> simp [h0, h1] <;> omega
  rw [hval]
  constructor
  · intro h
    exact ⟨h, fun q h1 h2 _ => absurd h2 (by omega)⟩
  · intro h
    exact h.1

/-- The sieve array after the loop: for `k ≤ n`, the entry is `true` exactly when
`k` is prime. -/
theorem sieve_array (n : Nat) :
    SieveInv n (max 2 (n + 1)) (sieveLoop n (initArr n) 2) :=
  sieveLoop_inv n (n + 1 - 2) (initArr n) 2 (by omega) (by omega) (init_inv n)

/-- Final characterization of the array entries below `n + 1`. -/
theorem entry_iff_prime (n p : Nat) (arr : Array Bool) (hI : SieveInv n p arr)
    (hp : n + 1 ≤ p) (k : Nat) (hk : k ≤ n) :
    arr.getD k false = true ↔ IsPrimeNat k := by
  obtain ⟨_, hg⟩ := hI
  rw [hg k hk]
  constructor
  · rintro ⟨h2, hq⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases hd0 : d = 0
    · subst hd0
      have := Nat.eq_zero_of_zero_dvd hd
      omega
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · have hdk : d ≤ k := Nat.le_of_dvd (by omega) hd
      exact Or.inr (hq d (by omega) (by omega) hd)
  · rintro ⟨h2, hd⟩
    refine ⟨h2, fun q hq2 hqp hqd => ?_⟩
    rcases hd q hqd with h | h
    · omega
    · exact h

/-- A number belongs to the output of the sieve exactly when it is prime and does
not exceed the bound. -/
theorem mem_sieve (n p : Nat) : p ∈ sieve n ↔ (IsPrimeNat p ∧ p ≤ n) := by
  have hI := sieve_array n
  unfold initArr at hI
  unfold sieve
  simp only [List.mem_filter, List.mem_range]
  by_cases hpn : p ≤ n
  · rw [entry_iff_prime n _ _ hI (by omega) p hpn]
    constructor
    · intro h
      exact ⟨h.2, hpn⟩
    · intro h
      exact ⟨by omega, h.1⟩
  · constructor
    · intro h
      omega
    · intro h
      omega

/-- The output of the sieve is strictly increasing. -/
theorem sieve_sorted (n : Nat) : List.Pairwise (· < ·) (sieve n) := by
  unfold sieve
  exact List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range
