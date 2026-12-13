/-
Huffman coding of characters: building the code tree, encoding and decoding.

A code tree is a full binary tree: an internal node has two children, and a leaf
carries a character together with its frequency (weight). The code of a character
is the sequence of left (`false`) and right (`true`) moves from the root to a
leaf carrying that character.

`buildHuffman` is Huffman's algorithm: it repeatedly merges the two trees of
smallest weight into a new tree whose weight is the sum, until one tree remains.
The initial forest is the list of single leaves, kept sorted by weight.
`HTree.encode` concatenates the codes of the characters of a message, and
`HTree.decode` reads bits, walking down the tree from the root and emitting a
character at each leaf.

The theorems ask us to check the round trip (decoding an encoded message gives
back the message, for any message whose characters are leaves of the tree), that
the code is prefix-free, and that the tree built by Huffman's algorithm has
minimal weighted path length, that is, the sum over the leaves of the weight
times the depth is no larger than for any tree with the same leaves. Every
theorem below is left as `sorry`, and so is the termination argument of
`buildHuffman`; the complete development is in the matching proofs file.
-/

/-- A full binary code tree: a leaf carries a character and its weight, and an
internal node has a left and a right subtree. -/
inductive HTree where
  | leaf : Char → Nat → HTree
  | node : HTree → HTree → HTree

/-- The weight of a tree: the sum of the weights of its leaves. -/
def HTree.weight : HTree → Nat
  | .leaf _ w => w
  | .node l r => l.weight + r.weight

/-- The leaves of a tree, as (character, weight) pairs, from left to right. -/
def HTree.leaves : HTree → List (Char × Nat)
  | .leaf c w => [(c, w)]
  | .node l r => l.leaves ++ r.leaves

/-- The weighted depth sum of a tree whose root is at depth `d`: the sum over the
leaves of the leaf weight times the depth of the leaf. -/
def HTree.depthSum : Nat → HTree → Nat
  | d, .leaf _ w => w * d
  | d, .node l r => l.depthSum (d + 1) + r.depthSum (d + 1)

/-- The weighted path length of a tree, with the root at depth zero. -/
def HTree.wpl (t : HTree) : Nat :=
  t.depthSum 0

/-- Whether a tree is an internal node (a tree with at least two leaves). -/
def HTree.isNode : HTree → Bool
  | .leaf _ _ => false
  | .node _ _ => true

/-- Inserts a tree into a forest sorted by weight, before the first tree of larger
weight. -/
def insertByWeight (t : HTree) : List HTree → List HTree
  | [] => [t]
  | u :: us => if t.weight ≤ u.weight then t :: u :: us else u :: insertByWeight t us

/-- Huffman's merging loop: the two lightest trees are joined under a new node, which
is inserted back into the forest, until a single tree remains. An empty forest gives
a dummy leaf. -/
def buildHuffman : List HTree → HTree
  | [] => .leaf ' ' 0
  | [t] => t
  | t1 :: t2 :: rest => buildHuffman (insertByWeight (.node t1 t2) rest)
termination_by ts => ts.length
decreasing_by sorry

/-- The Huffman code tree of a table of (character, frequency) pairs. -/
def huffman (freqs : List (Char × Nat)) : HTree :=
  buildHuffman (freqs.foldr (fun p acc => insertByWeight (.leaf p.1 p.2) acc) [])

/-- The code of a character: the path from the root to the first leaf carrying it,
where left is `false` and right is `true`. -/
def HTree.code : HTree → Char → Option (List Bool)
  | .leaf d _, c => if d = c then some [] else none
  | .node l r, c =>
    match l.code c with
    | some p => some (false :: p)
    | none => (r.code c).map (true :: ·)

/-- The bit string of a message: the concatenation of the codes of its characters. -/
def HTree.encode (t : HTree) (msg : List Char) : List Bool :=
  msg.flatMap (fun c => (t.code c).getD [])

/-- Walks down the tree following the bits, and returns the character of the leaf
reached together with the unused bits; `none` if the bits run out first. -/
def HTree.walk : HTree → List Bool → Option (Char × List Bool)
  | .leaf c _, bs => some (c, bs)
  | .node _ _, [] => none
  | .node l r, b :: bs => if b then r.walk bs else l.walk bs

/-- Decodes a bit string with a code tree: from the root of an internal node, walk
down following the bits; each walk ends at a leaf and emits its character, and the
decoding continues from the root with the unused bits. A single-leaf tree has the
empty code and decodes to nothing. -/
def HTree.decode : HTree → List Bool → List Char
  | .leaf _ _, _ => []
  | .node l r, bs =>
    match _h : (HTree.node l r).walk bs with
    | some (c, rest) => c :: HTree.decode (.node l r) rest
    | none => []
termination_by _ bs => bs.length
decreasing_by all_goals sorry

/-- Decoding the encoding of a message gives back the message, provided every
character of the message is a leaf of the tree and the tree is an internal node. -/
theorem HTree.decode_encode (t : HTree) (hn : t.isNode = true) (msg : List Char)
    (hmsg : ∀ c ∈ msg, c ∈ t.leaves.map Prod.fst) :
    t.decode (t.encode msg) = msg := sorry

/-- The code is prefix-free: a codeword that is a prefix of another codeword is equal
to it. -/
theorem HTree.code_prefix_free (t : HTree) (c₁ c₂ : Char) (p₁ p₂ : List Bool)
    (h₁ : t.code c₁ = some p₁) (h₂ : t.code c₂ = some p₂) (hp : List.IsPrefix p₁ p₂) :
    p₁ = p₂ := sorry

/-- The tree built by Huffman's algorithm has minimal weighted path length: among all
trees whose leaves are the given table, it has the smallest weighted depth sum. -/
theorem huffman_wpl_minimal (freqs : List (Char × Nat))
    (S : HTree) (hS : S.leaves.Perm freqs) :
    (huffman freqs).wpl ≤ S.wpl := sorry
