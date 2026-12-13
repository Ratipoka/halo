/-!
Matrices as arrays of arrays: complete proofs.

This file has the same definitions and theorem statements as the statements
file, together with helper lemmas. The entry-reading function `entry` agrees with
the array access on valid positions, which turns every statement about the
transpose into a statement about these accesses. Addition is truncated to the
shorter row and to the shorter list of rows, so commutativity and associativity
hold for all matrices, not only rectangular ones.
-/

/-- A matrix is rectangular when all of its rows have the same length. -/
def Rect (m : Array (Array Nat)) : Prop :=
  ∀ i j (hi : i < m.size) (hj : j < m.size), m[i].size = m[j].size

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

/-- Adding two rows does not depend on their order. -/
theorem rowAdd_comm (r s : Array Nat) : rowAdd r s = rowAdd s r := by
  unfold rowAdd
  apply Array.ext
  · simp [Nat.min_comm]
  · intro k h1 h2
    simp only [Array.getElem_zipWith]
    exact Nat.add_comm _ _

/-- Adding rows is associative. -/
theorem rowAdd_assoc (r s t : Array Nat) : rowAdd (rowAdd r s) t = rowAdd r (rowAdd s t) := by
  unfold rowAdd
  apply Array.ext
  · simp only [Array.size_zipWith]
    omega
  · intro k h1 h2
    simp only [Array.getElem_zipWith]
    exact Nat.add_assoc _ _ _

/-- Matrix addition is commutative. -/
theorem matAdd_comm (m n : Array (Array Nat)) : matAdd m n = matAdd n m := by
  unfold matAdd
  apply Array.ext
  · simp [Nat.min_comm]
  · intro k h1 h2
    simp only [Array.getElem_zipWith]
    exact rowAdd_comm _ _

/-- Matrix addition is associative. -/
theorem matAdd_assoc (m n p : Array (Array Nat)) :
    matAdd (matAdd m n) p = matAdd m (matAdd n p) := by
  unfold matAdd
  apply Array.ext
  · simp only [Array.size_zipWith]
    omega
  · intro k h1 h2
    simp only [Array.getElem_zipWith]
    exact rowAdd_assoc _ _ _

/-- The transpose has one row per column of the input, and its rows have as many
entries as the input has rows. -/
theorem transpose_size (m : Array (Array Nat)) : (transpose m).size = numCols m := by
  simp [transpose]

/-- Each row of the transpose has as many entries as the input has rows. -/
theorem transpose_row_size (m : Array (Array Nat)) (i : Nat) (hi : i < (transpose m).size) :
    (transpose m)[i].size = m.size := by
  simp [transpose]

/-- Entry `(i, j)` of the transpose is the helper entry `(j, i)` of the input. -/
theorem transpose_entry (m : Array (Array Nat)) (i j : Nat) (hi : i < (transpose m).size)
    (hj : j < (transpose m)[i].size) : (transpose m)[i][j] = entry m j i := by
  simp [transpose]

/-- On valid positions, the helper entry function agrees with the array access. -/
theorem entry_eq (m : Array (Array Nat)) (i j : Nat) (hi : i < m.size) (hj : j < m[i].size) :
    entry m i j = m[i][j] := by
  unfold entry
  simp [hi, hj]

/-- In a rectangular matrix, every row has as many entries as the matrix has columns. -/
theorem numCols_of_rect (m : Array (Array Nat)) (hm : Rect m) (i : Nat) (hi : i < m.size) :
    m[i].size = numCols m := by
  unfold numCols
  have h : 0 < m.size := by omega
  simp only [h, dite_true]
  exact hm i 0 hi h

/-- The transpose has as many rows as the input has columns, and each of its rows has
as many entries as the input has rows. -/
theorem transpose_dims (m : Array (Array Nat)) :
    (transpose m).size = numCols m ∧
    ∀ i (hi : i < (transpose m).size), (transpose m)[i].size = m.size :=
  ⟨transpose_size m, fun i hi => transpose_row_size m i hi⟩

/-- The transpose of any matrix is rectangular. -/
theorem transpose_rect_Rect (m : Array (Array Nat)) : Rect (transpose m) := by
  intro i j hi hj
  rw [transpose_row_size m i hi, transpose_row_size m j hj]

/-- Entry `(i, j)` of the transpose is the entry `(j, i)` of the input. -/
theorem transpose_getElem (m : Array (Array Nat)) (i j : Nat)
    (hi : i < (transpose m).size) (hj : j < (transpose m)[i].size)
    (hjm : j < m.size) (him : i < m[j].size) :
    (transpose m)[i][j] = m[j][i] := by
  rw [transpose_entry m i j hi hj, entry_eq m j i hjm him]

/-- Transposing twice gives back a rectangular matrix equal to the original one, as long
as the matrix is rectangular and has at least one column. -/
theorem transpose_transpose_Rect (m : Array (Array Nat)) (hm : Rect m) (hc : 0 < numCols m) :
    transpose (transpose m) = m := by
  have h0 : 0 < (transpose m).size := by
    rw [transpose_size]
    exact hc
  apply Array.ext
  · rw [transpose_size]
    simp [numCols, h0, transpose_row_size m 0 h0]
  · intro i hi1 hi2
    apply Array.ext
    · rw [transpose_row_size (transpose m) i hi1, transpose_size, numCols_of_rect m hm i hi2]
    · intro j hj1 hj2
      have hjc : j < numCols m := by
        rw [← numCols_of_rect m hm i hi2]
        exact hj2
      have hjt : j < (transpose m).size := by
        rw [transpose_size]
        exact hjc
      have hit : i < (transpose m)[j].size := by
        rw [transpose_row_size m j hjt]
        exact hi2
      rw [transpose_entry (transpose m) i j hi1 hj1, entry_eq (transpose m) j i hjt hit,
        transpose_entry m j i hjt hit, entry_eq m i j hi2 hj2]

/-- The transpose of any matrix has all its rows of the same length. -/
theorem transpose_rows_equal_length (m : Array (Array Nat)) :
    ∀ i j (hi : i < (transpose m).size) (hj : j < (transpose m).size),
      (transpose m)[i].size = (transpose m)[j].size :=
  transpose_rect_Rect m

/-- Transposing twice gives back the original matrix, as long as all its rows have the same
length and it has at least one column. -/
theorem transpose_transpose (m : Array (Array Nat))
    (hm : ∀ i j (hi : i < m.size) (hj : j < m.size), m[i].size = m[j].size)
    (hc : 0 < numCols m) :
    transpose (transpose m) = m :=
  transpose_transpose_Rect m hm hc
