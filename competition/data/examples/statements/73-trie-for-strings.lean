/-
A trie (prefix tree) for words made of characters.

A trie stores a set of words so that words sharing a prefix share the nodes for
that prefix. Each node records whether the path from the root to it spells a
stored word, and gives, for every character, the subtrie reached by following
that character (or nothing if there is none). Here a word is a `List Char`.

`Trie.insert` adds a word, `Trie.member` tests whether a word is stored, and
`Trie.ofWords` builds a trie from a list of words. The theorems ask us to check
that inserting a word makes it a member, that inserting a word does not change
the answer for any other word, that the empty trie contains nothing, and that
the words of `Trie.ofWords ws` are exactly the words of `ws`. Every theorem
below is left as `sorry`; the complete development is in the matching proofs
file.
-/

/-- A trie over characters: the boolean says whether the path from the root to
this node spells a stored word, and the function gives the child reached by a
character, if there is one. -/
inductive Trie where
  | node : Bool → (Char → Option Trie) → Trie

/-- The trie that stores no word. -/
def Trie.empty : Trie :=
  .node false (fun _ => none)

/-- Adds a word to a trie, creating the missing nodes along its path and marking
the node at the end of the path as the end of a stored word. -/
def Trie.insert : Trie → List Char → Trie
  | .node _ f, [] => .node true f
  | .node b f, c :: w =>
    .node b (fun d => if d = c then some (Trie.insert ((f c).getD Trie.empty) w) else f d)

/-- Tests whether a word is stored in a trie. -/
def Trie.member : Trie → List Char → Bool
  | .node b _, [] => b
  | .node _ f, c :: w =>
    match f c with
    | none => false
    | some t => t.member w

/-- The trie storing exactly the words of a list, built by inserting them one
after the other. -/
def Trie.ofWords : List (List Char) → Trie
  | [] => Trie.empty
  | w :: ws => (Trie.ofWords ws).insert w

/-- Nothing is a member of the empty trie. -/
theorem Trie.member_empty (w : List Char) : Trie.empty.member w = false := sorry

/-- A word is a member of the trie obtained by inserting it. -/
theorem Trie.member_insert_self (t : Trie) (w : List Char) :
    (t.insert w).member w = true := sorry

/-- Inserting a word does not change the membership answer for any other word. -/
theorem Trie.member_insert_ne (t : Trie) (w v : List Char) (h : v ≠ w) :
    (t.insert w).member v = t.member v := sorry

/-- The words of `Trie.ofWords ws` are exactly the words of the list `ws`. -/
theorem Trie.member_ofWords (ws : List (List Char)) (v : List Char) :
    (Trie.ofWords ws).member v = true ↔ v ∈ ws := sorry
