/-!
# String pattern matching: naive search and Knuth-Morris-Pratt

Texts and patterns are lists of characters. A pattern `pat` occurs in a text
`text` at position `i` when the characters of `pat` appear in `text` starting at
index `i`. The task is to list all the positions where the pattern occurs.

Two algorithms are given:

* `naiveSearch` tests every position of the text directly.
* `kmpSearch` is the Knuth-Morris-Pratt algorithm. It first computes the failure
  table of the pattern: entry `i` is the length of the longest proper border of
  the prefix `pat[0..i]`, that is the longest proper prefix of that prefix which is
  also a suffix of it. The table lets the search continue after a mismatch without
  going back in the text: it falls back to the next shorter border.

In the code, the character of a list at an index `i` is read with `getD`, with a
default character `' '` used outside the list; all the indices used are in range.
The failure table is `failureTable`, and `kmpSearch` requires a non-empty pattern.

The theorems state:

* the naive search reports exactly the positions where the pattern occurs,
* the failure table satisfies its definition: each entry is the length of the
  longest proper border of the corresponding prefix,
* the Knuth-Morris-Pratt search returns the same list of positions as the naive
  search, for every non-empty pattern.

This file contains the same definitions and theorem statements as the statements
file, now fully proved.
-/

/-- The positions of the text where the pattern occurs, found by trying every position
and comparing the pattern with the text from that position on. -/
def naiveSearch (pat text : List Char) : List Nat :=
  (List.range (text.length + 1)).filter (fun i => pat.isPrefixOf (text.drop i))

/-- Follow the failure links from the length `k`: each step goes to the next shorter
border, until a length `k` is reached such that either `k = 0` or the pattern
character at index `k` is the character `c`. The number `fuel` bounds the number of
steps. -/
def fallbackC (pat : List Char) (tbl : List Nat) (c : Char) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
    if k = 0 then 0
    else if pat.getD k ' ' = c then k
    else fallbackC pat tbl c fuel (tbl.getD (k - 1) 0)

/-- Compute the failure table one entry at a time. The table `tbl` already holds the
entries for the prefixes of length `1, ..., tbl.length`, and each step appends the
entry of the next prefix. The number `fuel` is the number of entries still to add. -/
def failureAux (pat : List Char) : Nat → List Nat → List Nat
  | 0, tbl => tbl
  | fuel + 1, tbl =>
    let i := tbl.length
    let k := fallbackC pat tbl (pat.getD i ' ') i (tbl.getD (i - 1) 0)
    failureAux pat fuel (tbl ++ [if pat.getD k ' ' = pat.getD i ' ' then k + 1 else 0])

/-- The failure table of a pattern: entry `i` is the length of the longest proper border
of the prefix `pat[0..i]`. -/
def failureTable (pat : List Char) : List Nat :=
  failureAux pat (pat.length - 1) [0]

/-- One transition of the automaton: from the matched length `j`, read the text
character `c` and return the new matched length. The result is `pat.length` exactly
when the whole pattern has just been matched. -/
def kmpNext (pat : List Char) (tbl : List Nat) (c : Char) (j : Nat) : Nat :=
  let k := fallbackC pat tbl c pat.length j
  if pat.getD k ' ' = c then k + 1 else k

/-- The search loop. `text` is the part of the text still to read, `p` is the number of
characters already read, `j` is the current matched length, and `acc` collects the
positions found so far, most recent first. -/
def kmpAux (pat : List Char) (tbl : List Nat) : List Char → Nat → Nat → List Nat → List Nat
  | [], _, _, acc => acc.reverse
  | c :: rest, p, j, acc =>
    let j' := kmpNext pat tbl c j
    if j' = pat.length then
      kmpAux pat tbl rest (p + 1) (tbl.getD (pat.length - 1) 0) ((p + 1 - pat.length) :: acc)
    else
      kmpAux pat tbl rest (p + 1) j' acc

/-- The Knuth-Morris-Pratt search: the positions of the text where the (non-empty)
pattern occurs, in increasing order. -/
def kmpSearch (pat text : List Char) : List Nat :=
  kmpAux pat (failureTable pat) text 0 0 []

/-- `SM P T p k`: the first `k` characters of `P` are the last `k` characters of the
first `p` characters of `T`. -/
def SM (P T : List Char) (p k : Nat) : Prop :=
  k ≤ p ∧ ∀ t, t < k → P.getD t ' ' = T.getD (p - k + t) ' '

/-- The table `tbl` is correct for the prefixes of lengths `1, ..., n`. -/
def GoodTbl (P : List Char) (tbl : List Nat) (n : Nat) : Prop :=
  ∀ q, q < n → tbl.getD q 0 < q + 1 ∧ SM P P (q + 1) (tbl.getD q 0) ∧
    ∀ k, k < q + 1 → SM P P (q + 1) k → k ≤ tbl.getD q 0

theorem sm_zero (P T : List Char) (p : Nat) : SM P T p 0 :=
  ⟨Nat.zero_le _, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩

/-- A border of a border is a border: transitivity of `SM`. -/
theorem sm_trans (P T : List Char) (p k k2 : Nat) (hk : SM P T p k) (hb : SM P P k k2)
    (hk2 : k2 ≤ k) : SM P T p k2 := by
  refine ⟨by have := hk.1; omega, fun t ht => ?_⟩
  rw [hb.2 t ht, hk.2 (k - k2 + t) (by omega)]
  congr 1
  have := hk.1
  omega

/-- A shorter match of `T` ending at `p` is a border of a longer one. -/
theorem sm_shift (P T : List Char) (p k k2 : Nat) (hk : SM P T p k) (hk2 : SM P T p k2)
    (hlt : k2 < k) : SM P P k k2 := by
  refine ⟨by omega, fun t ht => ?_⟩
  rw [hk2.2 t ht, hk.2 (k - k2 + t) (by omega)]
  congr 1
  have := hk.1
  omega

/-- Extending a match by one character. -/
theorem sm_succ (P T : List Char) (p k : Nat) (hk : SM P T p k)
    (hc : P.getD k ' ' = T.getD p ' ') : SM P T (p + 1) (k + 1) := by
  refine ⟨by have := hk.1; omega, fun t ht => ?_⟩
  rcases Nat.lt_or_ge t k with h | h
  · rw [hk.2 t h]
    congr 1
    have := hk.1
    omega
  · have : t = k := by omega
    subst this
    rw [hc]
    congr 1
    have := hk.1
    omega

/-- Following the failure links from a valid starting length: the result is a valid
match length, it satisfies the stopping rule, and it is at least every candidate
length whose next pattern character is `c`. -/
theorem fallback_spec (P T : List Char) (tbl : List Nat) (n p : Nat) (c : Char)
    (hG : GoodTbl P tbl n) : ∀ (fuel k : Nat), k ≤ fuel → k ≤ n → SM P T p k →
      fallbackC P tbl c fuel k ≤ k ∧ SM P T p (fallbackC P tbl c fuel k) ∧
        (fallbackC P tbl c fuel k = 0 ∨ P.getD (fallbackC P tbl c fuel k) ' ' = c) ∧
        ∀ k2, 0 < k2 → k2 ≤ k → SM P T p k2 → P.getD k2 ' ' = c →
          k2 ≤ fallbackC P tbl c fuel k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk _ hsm
    have hk0 : k = 0 := by omega
    subst hk0
    have e : fallbackC P tbl c 0 0 = 0 := rfl
    rw [e]
    exact ⟨Nat.le_refl _, hsm, Or.inl rfl, fun k2 h1 h2 _ _ => absurd h2 (by omega)⟩
  | succ f ih =>
    intro k hk hkn hsm
    by_cases h0 : k = 0
    · subst h0
      have e : fallbackC P tbl c (f + 1) 0 = 0 := by
        rw [fallbackC, ite_eq_left rfl]
      rw [e]
      exact ⟨Nat.le_refl _, hsm, Or.inl rfl, fun k2 h1 h2 _ _ => absurd h2 (by omega)⟩
    by_cases hc : P.getD k ' ' = c
    · have e : fallbackC P tbl c (f + 1) k = k := by
        rw [fallbackC, ite_eq_right h0, ite_eq_left hc]
      rw [e]
      exact ⟨Nat.le_refl _, hsm, Or.inr hc, fun k2 _ h2 _ _ => h2⟩
    · have e : fallbackC P tbl c (f + 1) k = fallbackC P tbl c f (tbl.getD (k - 1) 0) := by
        rw [fallbackC, ite_eq_right h0, ite_eq_right hc]
      rw [e]
      obtain ⟨hq1, hq2, hq3⟩ := hG (k - 1) (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at hq1 hq2 hq3
      have hsk' : SM P T p (tbl.getD (k - 1) 0) := sm_trans P T p k _ hsm hq2 (by omega)
      obtain ⟨i1, i2, i3, i4⟩ := ih (tbl.getD (k - 1) 0) (by omega) (by omega) hsk'
      refine ⟨by omega, i2, i3, fun k2 h1 h2 h3 h4 => ?_⟩
      by_cases hk2 : k2 = k
      · subst hk2
        exact absurd h4 hc
      · have hsh : SM P P k k2 := sm_shift P T p k k2 hsm h3 (by omega)
        have hle := hq3 k2 (by omega) hsh
        exact i4 k2 h1 hle h3 h4

/-- Appending the next entry of the failure table keeps the table correct. The entry is
computed from `r`, the result of following the failure links from the previous entry. -/
theorem good_step (P : List Char) (tbl : List Nat) (i r : Nat) (hi : tbl.length = i)
    (hi1 : 1 ≤ i) (hG : GoodTbl P tbl i)
    (hr : r = fallbackC P tbl (P.getD i ' ') i (tbl.getD (i - 1) 0)) :
    GoodTbl P (tbl ++ [if P.getD r ' ' = P.getD i ' ' then r + 1 else 0]) (i + 1) := by
  obtain ⟨hq1, hq2, hq3⟩ := hG (i - 1) (by omega)
  have hi' : i - 1 + 1 = i := by omega
  rw [hi'] at hq1 hq2 hq3
  have hfs := fallback_spec P P tbl i i (P.getD i ' ') hG i (tbl.getD (i - 1) 0)
    (by omega) (by omega) hq2
  rw [← hr] at hfs
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hfs
  have hcand : ∀ k, 1 ≤ k → k ≤ i → SM P P (i + 1) k →
      P.getD (k - 1) ' ' = P.getD i ' ' ∧ SM P P i (k - 1) ∧ k - 1 ≤ tbl.getD (i - 1) 0 := by
    intro k hk1 hki hsm
    have hch : P.getD (k - 1) ' ' = P.getD i ' ' := by
      rw [hsm.2 (k - 1) (by omega)]
      congr 1
      have := hsm.1
      omega
    have hs : SM P P i (k - 1) := by
      refine ⟨by omega, fun t ht => ?_⟩
      rw [hsm.2 t (by omega)]
      congr 1
      have := hsm.1
      omega
    exact ⟨hch, hs, hq3 (k - 1) (by omega) hs⟩
  intro q hq
  rcases Nat.lt_or_ge q i with hqi | hqi
  · obtain ⟨a1, a2, a3⟩ := hG q hqi
    have e : (tbl ++ [if P.getD r ' ' = P.getD i ' ' then r + 1 else 0]).getD q 0 =
        tbl.getD q 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show q < tbl.length by omega)]
    rw [e]
    exact ⟨a1, a2, a3⟩
  · have hqi' : q = i := by omega
    rw [hqi']
    have hv : (tbl ++ [if P.getD r ' ' = P.getD i ' ' then r + 1 else 0]).getD i 0 =
        (if P.getD r ' ' = P.getD i ' ' then r + 1 else 0) := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hv]
    by_cases hstop : P.getD r ' ' = P.getD i ' '
    · rw [ite_eq_left hstop]
      refine ⟨by omega, sm_succ P P i r hr2 hstop, ?_⟩
      intro k hk hsm
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · omega
      obtain ⟨hch, hs, hle⟩ := hcand k hpos (by omega) hsm
      rcases Nat.eq_zero_or_pos (k - 1) with h1 | h1
      · omega
      have := hr4 (k - 1) h1 (by omega) hs hch
      omega
    · rw [ite_eq_right hstop]
      refine ⟨by omega, sm_zero P P (i + 1), ?_⟩
      intro k hk hsm
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · omega
      exfalso
      obtain ⟨hch, hs, hle⟩ := hcand k hpos (by omega) hsm
      have hr0 : r = 0 := by
        rcases hr3 with h | h
        · exact h
        · exact absurd h hstop
      rcases Nat.eq_zero_or_pos (k - 1) with h1 | h1
      · apply hstop
        have hpr : P.getD r ' ' = P.getD (k - 1) ' ' := by rw [hr0, h1]
        exact hpr.trans hch
      · have := hr4 (k - 1) h1 (by omega) hs hch
        omega

/-- The failure table computed by the loop is correct for all its entries. -/
theorem failure_good (P : List Char) : ∀ (fuel : Nat) (tbl : List Nat) (n : Nat),
    tbl ≠ [] → tbl.length = n → GoodTbl P tbl n →
    GoodTbl P (failureAux P fuel tbl) (n + fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro tbl n _ _ hG
    simpa [failureAux] using hG
  | succ f ih =>
    intro tbl n hne hn hG
    subst hn
    have hpos : 1 ≤ tbl.length := by
      cases tbl with
      | nil => exact absurd rfl hne
      | cons a l => simp
    have hstep := good_step P tbl tbl.length _ rfl hpos hG rfl
    have e : failureAux P (f + 1) tbl =
        failureAux P f (tbl ++ [if P.getD (fallbackC P tbl (P.getD tbl.length ' ') tbl.length
          (tbl.getD (tbl.length - 1) 0)) ' ' = P.getD tbl.length ' ' then
            fallbackC P tbl (P.getD tbl.length ' ') tbl.length (tbl.getD (tbl.length - 1) 0) + 1
            else 0]) := rfl
    rw [e]
    have key := ih _ (tbl.length + 1) (by simp) (by simp) hstep
    have hlen : tbl.length + 1 + f = tbl.length + (f + 1) := by omega
    rw [hlen] at key
    exact key

/-- The failure table of a non-empty pattern is correct. -/
theorem failureTable_good (pat : List Char) (hne : pat ≠ []) :
    GoodTbl pat (failureTable pat) pat.length := by
  have hbase : GoodTbl pat [0] 1 := by
    intro q hq
    have hq0 : q = 0 := by omega
    subst hq0
    have e : ([0] : List Nat).getD 0 0 = 0 := rfl
    rw [e]
    refine ⟨by omega, sm_zero pat pat 1, fun k hk _ => by omega⟩
  have hlen : pat.length - 1 + 1 = pat.length := by
    have : pat.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
    omega
  have := failure_good pat (pat.length - 1) [0] 1 (by simp) rfl hbase
  rw [show 1 + (pat.length - 1) = pat.length by
    have : pat.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
    omega] at this
  exact this

/-- Each entry of the failure table is the length of the longest proper border of the
corresponding prefix: it is a proper border, and no longer proper border exists. -/
theorem failure_spec (pat : List Char) (i : Nat) (hi : i < pat.length) :
    (failureTable pat).getD i 0 < i + 1 ∧
      (∀ t, t < (failureTable pat).getD i 0 →
        pat.getD t ' ' = pat.getD (i + 1 - (failureTable pat).getD i 0 + t) ' ') ∧
      (∀ k, k < i + 1 → (∀ t, t < k → pat.getD t ' ' = pat.getD (i + 1 - k + t) ' ') →
        k ≤ (failureTable pat).getD i 0) := by
  have hne : pat ≠ [] := fun h => by simp [h] at hi
  obtain ⟨h1, h2, h3⟩ := failureTable_good pat hne i hi
  exact ⟨h1, h2.2, fun k hk hsm => h3 k hk ⟨by omega, hsm⟩⟩

/-- The pattern occurs at position `s` exactly when its characters match the text there. -/
def MatchAt (P T : List Char) (s : Nat) : Prop :=
  ∀ t, t < P.length → P.getD t ' ' = T.getD (s + t) ' '

/-- Loop invariant: `j` is below the pattern length, it is a match ending before `p`, and
it is at least every shorter match ending before `p` that is shorter than the pattern. -/
def KInv (P T : List Char) (p j : Nat) : Prop :=
  j < P.length ∧ SM P T p j ∧ ∀ k, k < P.length → SM P T p k → k ≤ j

theorem sm_match (P T : List Char) (s : Nat) :
    MatchAt P T s ↔ SM P T (s + P.length) P.length := by
  unfold MatchAt SM
  constructor
  · intro h
    refine ⟨by omega, fun t ht => ?_⟩
    rw [h t ht]
    congr 1
    omega
  · intro h t ht
    rw [h.2 t ht]
    congr 1
    omega

/-- Reading one more text character: the new match is a shorter match one step back. -/
theorem kmp_shift_char (P T : List Char) (p k : Nat) (hsm : SM P T (p + 1) k) (hk : 1 ≤ k) :
    P.getD (k - 1) ' ' = T.getD p ' ' ∧ SM P T p (k - 1) := by
  have hk1 := hsm.1
  constructor
  · rw [hsm.2 (k - 1) (by omega)]
    congr 1
    omega
  · refine ⟨by omega, fun t ht => ?_⟩
    rw [hsm.2 t (by omega)]
    congr 1
    omega

/-- One transition of the automaton keeps the invariant. -/
theorem kmp_step (P T : List Char) (tbl : List Nat) (p j : Nat)
    (hG : GoodTbl P tbl P.length) (hI : KInv P T p j) (_hp : p < T.length) :
    SM P T (p + 1) (kmpNext P tbl (T.getD p ' ') j) ∧
    kmpNext P tbl (T.getD p ' ') j ≤ P.length ∧
    (∀ k, k < P.length + 1 → SM P T (p + 1) k → k ≤ kmpNext P tbl (T.getD p ' ') j) := by
  obtain ⟨hj, hsm, hmax⟩ := hI
  have hfs := fallback_spec P T tbl P.length p (T.getD p ' ') hG P.length j
    (by omega) (by omega) hsm
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hfs
  have hk : kmpNext P tbl (T.getD p ' ') j =
      if P.getD (fallbackC P tbl (T.getD p ' ') P.length j) ' ' = T.getD p ' ' then
        fallbackC P tbl (T.getD p ' ') P.length j + 1
      else fallbackC P tbl (T.getD p ' ') P.length j := rfl
  rw [hk]
  generalize fallbackC P tbl (T.getD p ' ') P.length j = r at hr1 hr2 hr3 hr4 ⊢
  by_cases hstop : P.getD r ' ' = T.getD p ' '
  · rw [ite_eq_left hstop]
    refine ⟨sm_succ P T p r hr2 hstop, by omega, ?_⟩
    intro k hk1 hsm'
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · omega
    obtain ⟨hch, hs⟩ := kmp_shift_char P T p k hsm' hpos
    rcases Nat.eq_zero_or_pos (k - 1) with h1 | h1
    · omega
    have := hr4 (k - 1) h1 (by have := hmax (k - 1) (by omega) hs; omega) hs hch
    omega
  · rw [ite_eq_right hstop]
    have hr0 : r = 0 := by
      rcases hr3 with h | h
      · exact h
      · exact absurd h hstop
    refine ⟨by rw [hr0]; exact sm_zero P T (p + 1), by omega, ?_⟩
    intro k hk1 hsm'
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · omega
    exfalso
    obtain ⟨hch, hs⟩ := kmp_shift_char P T p k hsm' hpos
    rcases Nat.eq_zero_or_pos (k - 1) with h1 | h1
    · apply hstop
      have hpr : P.getD r ' ' = P.getD (k - 1) ' ' := by rw [hr0, h1]
      exact hpr.trans hch
    · have := hr4 (k - 1) h1 (by have := hmax (k - 1) (by omega) hs; omega) hs hch
      omega

/-- After a full match the automaton falls back to the longest proper border. -/
theorem kmp_reset (P T : List Char) (tbl : List Nat) (p : Nat)
    (hG : GoodTbl P tbl P.length) (hm : 0 < P.length) (hsm : SM P T (p + 1) P.length) :
    KInv P T (p + 1) (tbl.getD (P.length - 1) 0) := by
  obtain ⟨hq1, hq2, hq3⟩ := hG (P.length - 1) (by omega)
  have hm' : P.length - 1 + 1 = P.length := by omega
  rw [hm'] at hq1 hq2 hq3
  refine ⟨by omega, sm_trans P T (p + 1) P.length _ hsm hq2 (by omega), ?_⟩
  intro k hk hk'
  exact hq3 k hk (sm_shift P T (p + 1) P.length k hsm hk' hk)

/-- A text suffix of the form `pat ++ u` is exactly a match of the pattern. -/
theorem prefix_drop_iff (P T : List Char) (s : Nat) (hm : 0 < P.length) :
    P <+: T.drop s ↔ s + P.length ≤ T.length ∧ MatchAt P T s := by
  constructor
  · rintro ⟨u, hu⟩
    have hlen := congrArg List.length hu
    simp only [List.length_append, List.length_drop] at hlen
    refine ⟨by omega, fun t ht => ?_⟩
    have h1 := congrArg (fun l => l.getD t ' ') hu
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ht,
      List.getElem?_drop] at h1
    simpa [List.getD_eq_getElem?_getD] using h1
  · rintro ⟨hle, hm2⟩
    refine ⟨(T.drop s).drop P.length, ?_⟩
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i P.length with hi | hi
    · have hiT : s + i < T.length := by omega
      rw [List.getElem?_append_left hi, List.getElem?_drop]
      have h := hm2 i hi
      simp only [List.getD_eq_getElem?_getD] at h
      rw [List.getElem?_eq_getElem (by omega : i < P.length),
        List.getElem?_eq_getElem hiT] at *
      simp only [Option.getD_some] at h
      rw [h]
    · rw [List.getElem?_append_right hi]
      simp only [List.getElem?_drop]
      congr 1
      omega

/-- The naive search reports the positions where the pattern occurs. -/
theorem naive_mem_iff (P T : List Char) (hm : 0 < P.length) (s : Nat) :
    s ∈ naiveSearch P T ↔ s + P.length ≤ T.length ∧ MatchAt P T s := by
  unfold naiveSearch
  rw [List.mem_filter, List.mem_range, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨_, h⟩
    exact (prefix_drop_iff P T s hm).mp h
  · intro h
    exact ⟨by have := h.1; omega, (prefix_drop_iff P T s hm).mpr h⟩

/-- Two strictly increasing lists with the same elements are equal. -/
theorem eq_of_lt_mem : ∀ (l1 l2 : List Nat), l1.Pairwise (fun a b => a < b) →
    l2.Pairwise (fun a b => a < b) → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ hm
    cases l2 with
    | nil => rfl
    | cons b t => exact absurd ((hm b).mpr List.mem_cons_self) (List.not_mem_nil)
  | cons a l1' ih =>
    intro l2 h1 h2 hm
    cases l2 with
    | nil => exact absurd ((hm a).mp List.mem_cons_self) (List.not_mem_nil)
    | cons b l2' =>
      have ha := (hm a).mp List.mem_cons_self
      have hb := (hm b).mpr List.mem_cons_self
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        rcases Nat.lt_trichotomy a b with h | h | h
        · exfalso
          rcases List.mem_cons.mp ha with h' | h'
          · omega
          · have := h2.1 a h'
            omega
        · exact h
        · exfalso
          rcases List.mem_cons.mp hb with h' | h'
          · omega
          · have := h1.1 b h'
            omega
      subst hab
      congr 1
      apply ih l2' h1.2 h2.2
      intro x
      constructor
      · intro hx
        have hx' := (hm x).mp (List.mem_cons_of_mem _ hx)
        rcases List.mem_cons.mp hx' with h | h
        · exfalso
          have := h1.1 x hx
          omega
        · exact h
      · intro hx
        have hx' := (hm x).mpr (List.mem_cons_of_mem _ hx)
        rcases List.mem_cons.mp hx' with h | h
        · exfalso
          have := h2.1 x hx
          omega
        · exact h

/-- The matches reported by the search are exactly the matches ending at or after the
current position. -/
theorem kmp_mem (P T : List Char) (tbl : List Nat) (hG : GoodTbl P tbl P.length)
    (hm : 0 < P.length) : ∀ (R : List Char) (p j : Nat) (acc : List Nat), R = T.drop p →
    KInv P T p j → ∀ s, (s ∈ kmpAux P tbl R p j acc ↔ s ∈ acc ∨
      (p + 1 ≤ s + P.length ∧ s + P.length ≤ T.length ∧ MatchAt P T s)) := by
  intro R
  induction R with
  | nil =>
    intro p j acc hR _ s
    have hpn : T.length ≤ p := by
      have := congrArg List.length hR
      simp only [List.length_nil, List.length_drop] at this
      omega
    simp only [kmpAux, List.mem_reverse]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1, h2, _⟩)
      · exact h
      · omega
  | cons c rest ih =>
    intro p j acc hR hI s
    have hp : p < T.length := by
      have := congrArg List.length hR
      simp only [List.length_cons, List.length_drop] at this
      omega
    have hc : T.getD p ' ' = c := by
      have h0 := congrArg (fun l => l.getD 0 ' ') hR
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at h0
      simpa [List.getD_eq_getElem?_getD] using h0.symm
    have hR' : rest = T.drop (p + 1) := by
      have h1 := congrArg List.tail hR
      rw [List.tail_cons, List.tail_drop] at h1
      exact h1
    obtain ⟨hsmv, hvle, hvmax⟩ := kmp_step P T tbl p j hG hI hp
    rw [hc] at hsmv hvle hvmax
    simp only [kmpAux]
    generalize hv : kmpNext P tbl c j = v at hsmv hvle hvmax ⊢
    by_cases hvm : v = P.length
    · rw [ite_eq_left hvm]
      have hsmm : SM P T (p + 1) P.length := by rw [← hvm]; exact hsmv
      have hreset := kmp_reset P T tbl p hG hm hsmm
      have hmat : MatchAt P T (p + 1 - P.length) := by
        rw [sm_match, show p + 1 - P.length + P.length = p + 1 by have := hsmm.1; omega]
        exact hsmm
      have hmle := hsmm.1
      rw [ih (p + 1) _ _ hR' hreset s]
      simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨h1, h2, h3⟩)
        · subst h
          exact Or.inr ⟨by omega, by omega, hmat⟩
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h2, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl (Or.inr h)
        · by_cases heq : s + P.length = p + 1
          · exact Or.inl (Or.inl (by omega))
          · exact Or.inr ⟨by omega, h2, h3⟩
    · rw [ite_eq_right hvm]
      have hvlt : v < P.length := Nat.lt_of_le_of_ne hvle hvm
      have hI' : KInv P T (p + 1) v :=
        ⟨hvlt, hsmv, fun k hk hsmk => hvmax k (by omega) hsmk⟩
      rw [ih (p + 1) v acc hR' hI' s]
      constructor
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h2, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · by_cases heq : s + P.length = p + 1
          · exfalso
            have hsm' := (sm_match P T s).mp h3
            rw [heq] at hsm'
            have := hvmax P.length (by omega) hsm'
            omega
          · exact Or.inr ⟨by omega, h2, h3⟩

/-- The positions reported by the search come out in increasing order. -/
theorem kmp_sorted (P T : List Char) (tbl : List Nat) (hG : GoodTbl P tbl P.length)
    (hm : 0 < P.length) : ∀ (R : List Char) (p j : Nat) (acc : List Nat), R = T.drop p →
    KInv P T p j → (∀ x ∈ acc, x + P.length ≤ p) → acc.Pairwise (fun a b => a > b) →
    (kmpAux P tbl R p j acc).Pairwise (fun a b => a < b) := by
  intro R
  induction R with
  | nil =>
    intro p j acc _ _ _ hacc
    simp only [kmpAux]
    rw [List.pairwise_reverse]
    exact hacc
  | cons c rest ih =>
    intro p j acc hR hI hacc hsorted
    have hp : p < T.length := by
      have := congrArg List.length hR
      simp only [List.length_cons, List.length_drop] at this
      omega
    have hc : T.getD p ' ' = c := by
      have h0 := congrArg (fun l => l.getD 0 ' ') hR
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at h0
      simpa [List.getD_eq_getElem?_getD] using h0.symm
    have hR' : rest = T.drop (p + 1) := by
      have h1 := congrArg List.tail hR
      rw [List.tail_cons, List.tail_drop] at h1
      exact h1
    obtain ⟨hsmv, hvle, hvmax⟩ := kmp_step P T tbl p j hG hI hp
    rw [hc] at hsmv hvle hvmax
    simp only [kmpAux]
    generalize hv : kmpNext P tbl c j = v at hsmv hvle hvmax ⊢
    by_cases hvm : v = P.length
    · rw [ite_eq_left hvm]
      have hsmm : SM P T (p + 1) P.length := by rw [← hvm]; exact hsmv
      have hreset := kmp_reset P T tbl p hG hm hsmm
      have hmle := hsmm.1
      apply ih (p + 1) _ _ hR' hreset
      · intro x hx
        rcases List.mem_cons.mp hx with h | h
        · omega
        · have := hacc x h
          omega
      · rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, hsorted⟩
        have := hacc x hx
        show p + 1 - P.length > x
        omega
    · rw [ite_eq_right hvm]
      have hvlt : v < P.length := Nat.lt_of_le_of_ne hvle hvm
      have hI' : KInv P T (p + 1) v :=
        ⟨hvlt, hsmv, fun k hk hsmk => hvmax k (by omega) hsmk⟩
      apply ih (p + 1) v acc hR' hI'
      · intro x hx
        have := hacc x hx
        omega
      · exact hsorted

/-- The Knuth-Morris-Pratt search returns the same positions as the naive search. -/
theorem kmp_eq_naive (pat text : List Char) (hpat : pat ≠ []) :
    kmpSearch pat text = naiveSearch pat text := by
  have hm : 0 < pat.length := by
    rcases Nat.eq_zero_or_pos pat.length with h | h
    · exact absurd (List.eq_nil_of_length_eq_zero h) hpat
    · exact h
  have hG := failureTable_good pat hpat
  have hI0 : KInv pat text 0 0 :=
    ⟨hm, sm_zero pat text 0, fun k _ hsm => by have := hsm.1; omega⟩
  have hS := kmp_sorted pat text (failureTable pat) hG hm text 0 0 [] (by simp) hI0
    (by simp) (by simp)
  have hM := kmp_mem pat text (failureTable pat) hG hm text 0 0 [] (by simp) hI0
  unfold kmpSearch
  apply eq_of_lt_mem
  · exact hS
  · unfold naiveSearch
    exact List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range
  · intro x
    rw [hM x, naive_mem_iff pat text hm x]
    constructor
    · rintro (h | ⟨_, h2, h3⟩)
      · exact absurd h List.not_mem_nil
      · exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩
      exact Or.inr ⟨by omega, h2, h3⟩

/-- A position is reported by the naive search exactly when the pattern occurs there. -/
theorem naive_spec (pat text : List Char) (i : Nat) (hi : i ≤ text.length) :
    i ∈ naiveSearch pat text ↔ pat <+: text.drop i := by
  unfold naiveSearch
  rw [List.mem_filter, List.mem_range, List.isPrefixOf_iff_prefix]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
