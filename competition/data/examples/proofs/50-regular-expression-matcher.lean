/-!
# Regular expression matcher based on Brzozowski derivatives

Regular expressions over characters are matched without building automata. The
Brzozowski derivative `deriv c r` is a regular expression for the words `w` such
that `c :: w` is in the language of `r`. A word `c₁ c₂ … cₙ` is matched by `r`
exactly when the nullable test succeeds after taking the derivatives with respect
to `c₁`, then `c₂`, and so on.

Besides `char`, `concat`, `union` and `star`, two constants are needed for the
derivatives to be closed: `empty` (no word) and `eps` (only the empty word).

The language of a regex is given by the inductive predicate `Matches`.

To be proven:
* the matcher `matchRe` returns `true` exactly on the words of the language of `r`,
* the derivative of `r` with respect to `c` accepts `w` if and only if `r`
  accepts `c :: w`.
-/

/-- Regular expressions over characters. `empty` denotes the empty language, `eps`
the language containing only the empty word, `char c` the single-character
word `c`; `concat`, `union` and `star` are concatenation, alternation and
Kleene star. -/
inductive Regex where
  | empty
  | eps
  | char : Char → Regex
  | concat : Regex → Regex → Regex
  | union : Regex → Regex → Regex
  | star : Regex → Regex

/-- The language of regular expressions: `Matches r w` holds when the word `w` is
in the language of `r`. -/
inductive Matches : Regex → List Char → Prop where
  | eps : Matches .eps []
  | char (c : Char) : Matches (.char c) [c]
  | concat {r s : Regex} {u v : List Char} :
      Matches r u → Matches s v → Matches (.concat r s) (u ++ v)
  | unionLeft {r s : Regex} {w : List Char} : Matches r w → Matches (.union r s) w
  | unionRight {r s : Regex} {w : List Char} : Matches s w → Matches (.union r s) w
  | starNil {r : Regex} : Matches (.star r) []
  | starCons {r : Regex} {u v : List Char} :
      Matches r u → Matches (.star r) v → Matches (.star r) (u ++ v)

/-- Whether the language of the regex contains the empty word. -/
def nullable : Regex → Bool
  | .empty => false
  | .eps => true
  | .char _ => false
  | .concat r s => nullable r && nullable s
  | .union r s => nullable r || nullable s
  | .star _ => true

/-- The Brzozowski derivative of `r` with respect to the character `c`: a regex for
the words that become members of the language of `r` once `c` is put in front. -/
def deriv (c : Char) : Regex → Regex
  | .empty => .empty
  | .eps => .empty
  | .char d => if c = d then .eps else .empty
  | .concat r s =>
    if nullable r then .union (.concat (deriv c r) s) (deriv c s)
    else .concat (deriv c r) s
  | .union r s => .union (deriv c r) (deriv c s)
  | .star r => .concat (deriv c r) (.star r)

/-- The matcher: take the derivative with respect to each character in turn, then
test whether the final regex accepts the empty word. -/
def matchRe (r : Regex) : List Char → Bool
  | [] => nullable r
  | c :: cs => matchRe (deriv c r) cs

/-- Inversion for concatenation: a word matched by `concat r s` splits into a part
matched by `r` and a part matched by `s`. -/
theorem concat_inv {r s : Regex} {w : List Char} (h : Matches (.concat r s) w) :
    ∃ u v, w = u ++ v ∧ Matches r u ∧ Matches s v := by
  cases h with
  | concat hu hv => exact ⟨_, _, rfl, hu, hv⟩

/-- A regex is nullable exactly when it accepts the empty word. -/
theorem nullable_iff (r : Regex) : nullable r = true ↔ Matches r [] := by
  induction r with
  | empty =>
    constructor
    · intro h
      simp [nullable] at h
    · intro h
      cases h
  | eps => exact ⟨fun _ => Matches.eps, fun _ => rfl⟩
  | char d =>
    constructor
    · intro h
      simp [nullable] at h
    · intro h
      cases h
  | concat r s ihr ihs =>
    simp only [nullable, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      simpa using Matches.concat (ihr.mp h1) (ihs.mp h2)
    · intro h
      obtain ⟨u, v, heq, hu, hv⟩ := concat_inv h
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp heq.symm
      exact ⟨ihr.mpr hu, ihs.mpr hv⟩
  | union r s ihr ihs =>
    simp only [nullable, Bool.or_eq_true]
    constructor
    · rintro (h | h)
      · exact Matches.unionLeft (ihr.mp h)
      · exact Matches.unionRight (ihs.mp h)
    · intro h
      cases h with
      | unionLeft h1 => exact Or.inl (ihr.mpr h1)
      | unionRight h2 => exact Or.inr (ihs.mpr h2)
  | star r _ =>
    exact ⟨fun _ => Matches.starNil, fun _ => rfl⟩

/-- The derivative of `r` with respect to `c` accepts `w` exactly when `r` accepts
`c :: w`. -/
theorem deriv_correct (c : Char) (r : Regex) (w : List Char) :
    Matches (deriv c r) w ↔ Matches r (c :: w) := by
  induction r generalizing w with
  | empty =>
    simp only [deriv]
    constructor
    · intro h
      cases h
    · intro h
      cases h
  | eps =>
    simp only [deriv]
    constructor
    · intro h
      cases h
    · intro h
      cases h
  | char d =>
    simp only [deriv]
    by_cases hcd : c = d
    · subst hcd
      simp only [↓reduceIte]
      constructor
      · intro h
        cases h
        exact Matches.char c
      · intro h
        cases h
        exact Matches.eps
    · simp only [hcd, ↓reduceIte]
      constructor
      · intro h
        cases h
      · intro h
        cases h
        simp_all
  | concat r s ihr ihs =>
    simp only [deriv]
    by_cases hn : nullable r = true
    · simp only [hn, ↓reduceIte]
      constructor
      · intro h
        cases h with
        | unionLeft h1 =>
          obtain ⟨u, v, rfl, hu, hv⟩ := concat_inv h1
          simpa using Matches.concat ((ihr u).mp hu) hv
        | unionRight h2 =>
          simpa using Matches.concat ((nullable_iff r).mp hn) ((ihs w).mp h2)
      · intro h
        obtain ⟨u, v, heq, hu, hv⟩ := concat_inv h
        cases u with
        | nil =>
          simp only [List.nil_append] at heq
          subst heq
          exact Matches.unionRight ((ihs w).mpr hv)
        | cons d u' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact Matches.unionLeft (Matches.concat ((ihr u').mpr hu) hv)
    · simp only [hn]
      constructor
      · intro h
        obtain ⟨u, v, rfl, hu, hv⟩ := concat_inv h
        simpa using Matches.concat ((ihr u).mp hu) hv
      · intro h
        obtain ⟨u, v, heq, hu, hv⟩ := concat_inv h
        cases u with
        | nil => exact absurd ((nullable_iff r).mpr hu) hn
        | cons d u' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact Matches.concat ((ihr u').mpr hu) hv
  | union r s ihr ihs =>
    simp only [deriv]
    constructor
    · intro h
      cases h with
      | unionLeft h1 => exact Matches.unionLeft ((ihr w).mp h1)
      | unionRight h2 => exact Matches.unionRight ((ihs w).mp h2)
    · intro h
      cases h with
      | unionLeft h1 => exact Matches.unionLeft ((ihr w).mpr h1)
      | unionRight h2 => exact Matches.unionRight ((ihs w).mpr h2)
  | star r ihr =>
    simp only [deriv]
    constructor
    · intro h
      obtain ⟨u, v, rfl, hu, hv⟩ := concat_inv h
      simpa using Matches.starCons ((ihr u).mp hu) hv
    · intro h
      have key : ∀ x u, Matches x u → x = .star r →
          ∀ w', u = c :: w' → Matches (.concat (deriv c r) (.star r)) w' := by
        intro x u hx
        induction hx with
        | eps => intro hx'; cases hx'
        | char _ => intro hx'; cases hx'
        | concat _ _ => intro hx'; cases hx'
        | unionLeft _ => intro hx'; cases hx'
        | unionRight _ => intro hx'; cases hx'
        | starNil => intro _ w' hu; cases hu
        | @starCons r' s1 s2 hr hs _ ih_s =>
          intro hx' w' hu
          obtain rfl := Regex.star.inj hx'
          cases s1 with
          | nil =>
            simp only [List.nil_append] at hu
            exact ih_s rfl w' hu
          | cons d s1' =>
            simp only [List.cons_append, List.cons.injEq] at hu
            obtain ⟨rfl, rfl⟩ := hu
            exact Matches.concat ((ihr s1').mpr hr) hs
      exact key _ _ h rfl w rfl

/-- The matcher accepts a word exactly when the word belongs to the language of the
regex. -/
theorem matchRe_correct (r : Regex) (w : List Char) :
    matchRe r w = true ↔ Matches r w := by
  induction w generalizing r with
  | nil => exact nullable_iff r
  | cons c cs ih =>
    simp only [matchRe]
    exact (ih (deriv c r)).trans (deriv_correct c r cs)
