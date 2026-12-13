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

/-- The matcher accepts a word exactly when the word belongs to the language of the
regex. -/
theorem matchRe_correct (r : Regex) (w : List Char) :
    matchRe r w = true ↔ Matches r w := by sorry

/-- The derivative of `r` with respect to `c` accepts `w` exactly when `r` accepts
`c :: w`. -/
theorem deriv_correct (c : Char) (r : Regex) (w : List Char) :
    Matches (deriv c r) w ↔ Matches r (c :: w) := by sorry
