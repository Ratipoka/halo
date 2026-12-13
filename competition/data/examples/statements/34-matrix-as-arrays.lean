/-!
Matrices as arrays of arrays.

A matrix of naturals is an `Array (Array Nat)`: the outer array lists the rows and
each row lists its entries. In a matrix whose rows all have the same length, every
row has as many entries as the others. The file defines the transpose of a matrix
and the entrywise sum of two matrices.

The transpose uses the number of columns, read from the first row, to decide how
many rows the result has. Reading an entry outside the matrix gives `0`, so the
functions never fail.

The theorems say that the transpose of a matrix has all its rows of one length with
the dimensions swapped, that the transpose has the expected entries, that transposing
twice gives back the matrix when its rows all have the same length, and that matrix
addition is commutative and associative.

Every theorem below is left as `sorry`; the complete development is in the matching
proofs file.
-/

/-- Entry in row `i` and column `j` of a matrix, with the value `0` when the position
is outside the matrix. -/
def entry (m : Array (Array Nat)) (i j : Nat) : Nat :=
  if h : i < m.size then
    (if h2 : j < m[i].size then m[i][j] else 0)
  else 0

/-- Number of columns of a matrix, read from its first row; a matrix without rows has
no columns. -/
def numCols (m : Array (Array Nat)) : Nat :=
  if h : 0 < m.size then m[0].size else 0

/-- Transpose of a matrix: the result has one row per column of the input, and the
row with index `j` lists the entries of column `j` of the input. -/
def transpose (m : Array (Array Nat)) : Array (Array Nat) :=
  (Array.range (numCols m)).map fun j => (Array.range m.size).map fun i => entry m i j

/-- Entrywise sum of two rows, truncated to the shorter of the two rows. -/
def rowAdd (r s : Array Nat) : Array Nat :=
  Array.zipWith (· + ·) r s

/-- Entrywise sum of two matrices, with each pair of rows added by `rowAdd`. -/
def matAdd (m n : Array (Array Nat)) : Array (Array Nat) :=
  Array.zipWith rowAdd m n

/-- The transpose has as many rows as the input has columns, and each of its rows has
as many entries as the input has rows. -/
theorem transpose_dims (m : Array (Array Nat)) :
    (transpose m).size = numCols m ∧
    ∀ i (hi : i < (transpose m).size), (transpose m)[i].size = m.size := sorry

/-- The transpose of any matrix has all its rows of the same length. -/
theorem transpose_rows_equal_length (m : Array (Array Nat)) :
    ∀ i j (hi : i < (transpose m).size) (hj : j < (transpose m).size),
      (transpose m)[i].size = (transpose m)[j].size := sorry

/-- Entry `(i, j)` of the transpose is the entry `(j, i)` of the input. -/
theorem transpose_getElem (m : Array (Array Nat)) (i j : Nat)
    (hi : i < (transpose m).size) (hj : j < (transpose m)[i].size)
    (hjm : j < m.size) (him : i < m[j].size) :
    (transpose m)[i][j] = m[j][i] := sorry

/-- Transposing twice gives back the original matrix, as long as all its rows have the same
length and it has at least one column. -/
theorem transpose_transpose (m : Array (Array Nat))
    (hm : ∀ i j (hi : i < m.size) (hj : j < m.size), m[i].size = m[j].size)
    (hc : 0 < numCols m) :
    transpose (transpose m) = m := sorry

/-- Matrix addition is commutative. -/
theorem matAdd_comm (m n : Array (Array Nat)) : matAdd m n = matAdd n m := sorry

/-- Matrix addition is associative. -/
theorem matAdd_assoc (m n p : Array (Array Nat)) :
    matAdd (matAdd m n) p = matAdd m (matAdd n p) := sorry
