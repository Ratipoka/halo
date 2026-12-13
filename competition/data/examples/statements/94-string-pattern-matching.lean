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

Every theorem is left as `sorry`; the complete development is in the matching
proofs file.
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

/-- A position is reported by the naive search exactly when the pattern occurs there. -/
theorem naive_spec (pat text : List Char) (i : Nat) (hi : i ≤ text.length) :
    i ∈ naiveSearch pat text ↔ pat <+: text.drop i :=
  by sorry

/-- Each entry of the failure table is the length of the longest proper border of the
corresponding prefix: it is a proper border, and no longer proper border exists. -/
theorem failure_spec (pat : List Char) (i : Nat) (hi : i < pat.length) :
    (failureTable pat).getD i 0 < i + 1 ∧
      (∀ t, t < (failureTable pat).getD i 0 →
        pat.getD t ' ' = pat.getD (i + 1 - (failureTable pat).getD i 0 + t) ' ') ∧
      (∀ k, k < i + 1 → (∀ t, t < k → pat.getD t ' ' = pat.getD (i + 1 - k + t) ' ') →
        k ≤ (failureTable pat).getD i 0) :=
  by sorry

/-- The Knuth-Morris-Pratt search returns the same positions as the naive search. -/
theorem kmp_eq_naive (pat text : List Char) (hpat : pat ≠ []) :
    kmpSearch pat text = naiveSearch pat text :=
  by sorry
