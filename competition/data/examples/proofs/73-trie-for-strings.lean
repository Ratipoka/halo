/-
A trie (prefix tree) for words made of characters: complete proofs.

This file has the same definitions and theorem statements as the statements
file, now fully proved. Every proof goes by induction on the word, generalizing
the trie (and, when needed, the other word), and then by case analysis on the
characters. Since the children are given by a function, the recursion of
`insert` and `member` is structural on the word.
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
theorem Trie.member_empty (w : List Char) : Trie.empty.member w = false := by
  cases w <;> simp [Trie.empty, Trie.member]

/-- A word is a member of the trie obtained by inserting it. -/
theorem Trie.member_insert_self (t : Trie) (w : List Char) :
    (t.insert w).member w = true := by
  induction w generalizing t with
  | nil =>
    cases t
    simp [Trie.insert, Trie.member]
  | cons c w ih =>
    cases t with
    | node b f =>
      simp [Trie.insert, Trie.member, ih]

/-- Inserting a word does not change the membership answer for any other word. -/
theorem Trie.member_insert_ne (t : Trie) (w v : List Char) (h : v ≠ w) :
    (t.insert w).member v = t.member v := by
  induction w generalizing t v with
  | nil =>
    cases t with
    | node b f =>
      cases v with
      | nil => exact absurd rfl h
      | cons d v' => simp [Trie.insert, Trie.member]
  | cons c w ih =>
    cases t with
    | node b f =>
      cases v with
      | nil => simp [Trie.insert, Trie.member]
      | cons d v' =>
        by_cases hd : d = c
        · subst hd
          have hv : v' ≠ w := fun e => h (by rw [e])
          cases hfc : f d with
          | none =>
            simp [Trie.insert, Trie.member, hfc, ih Trie.empty v' hv, Trie.member_empty]
          | some t' =>
            simp [Trie.insert, Trie.member, hfc, ih t' v' hv]
        · simp [Trie.insert, Trie.member, hd]

/-- The words of `Trie.ofWords ws` are exactly the words of the list `ws`. -/
theorem Trie.member_ofWords (ws : List (List Char)) (v : List Char) :
    (Trie.ofWords ws).member v = true ↔ v ∈ ws := by
  induction ws with
  | nil => simp [Trie.ofWords, Trie.member_empty]
  | cons w ws ih =>
    by_cases hv : v = w
    · subst hv
      simp [Trie.ofWords, Trie.member_insert_self]
    · rw [Trie.ofWords, Trie.member_insert_ne _ w v hv, ih]
      simp [hv]
