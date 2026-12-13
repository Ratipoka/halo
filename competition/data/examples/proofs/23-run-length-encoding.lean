/-
  Example 23: Run Length Encoding (proofs)

  Same definitions and statements as the statements file, with complete
  proofs. The helper equations below describe how `encode` behaves on a cons
  cell, depending on the shape of the encoding of the tail.
-/

/-- Group a list into runs of equal consecutive values, recording each run as (value, length). -/
def encode : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs =>
    match encode xs with
    | (y, n) :: rest => if x = y then (y, n + 1) :: rest else (x, 1) :: (y, n) :: rest
    | [] => [(x, 1)]

/-- Expand a list of (value, count) pairs into the plain list of values it stands for. -/
def decode : List (Nat × Nat) → List Nat
  | [] => []
  | (x, n) :: ps => List.replicate n x ++ decode ps

/-- The encoding of a cons cell when the tail encodes to nothing. -/
theorem encode_cons_nil (x : Nat) (xs : List Nat) (h : encode xs = []) :
    encode (x :: xs) = [(x, 1)] := by
  simp [encode, h]

/-- The encoding of a cons cell when the head extends the first run of the tail. -/
theorem encode_cons_same (x y n : Nat) (xs : List Nat) (rest : List (Nat × Nat))
    (h : encode xs = (y, n) :: rest) (hxy : x = y) :
    encode (x :: xs) = (x, n + 1) :: rest := by
  subst hxy
  simp [encode, h]

/-- The encoding of a cons cell when the head starts a new run. -/
theorem encode_cons_diff (x y n : Nat) (xs : List Nat) (rest : List (Nat × Nat))
    (h : encode xs = (y, n) :: rest) (hxy : x ≠ y) :
    encode (x :: xs) = (x, 1) :: (y, n) :: rest := by
  simp [encode, h, hxy]

/-- Decoding the encoding of a list gives back the original list. -/
theorem decode_encode (xs : List Nat) : decode (encode xs) = xs := by
  induction xs with
  | nil => simp [encode, decode]
  | cons x xs ih =>
    cases hk : encode xs with
    | nil =>
      rw [hk] at ih
      simp [decode] at ih
      subst ih
      rw [encode_cons_nil x [] hk]
      simp [decode]
    | cons a rest =>
      obtain ⟨y, n⟩ := a
      rw [hk] at ih
      simp only [decode] at ih
      by_cases hxy : x = y
      · subst hxy
        rw [encode_cons_same x x n xs rest hk rfl]
        simp only [decode, List.replicate_succ, List.cons_append]
        rw [← ih]
      · rw [encode_cons_diff x y n xs rest hk hxy]
        simp only [decode, List.replicate_succ, List.cons_append]
        rw [← ih]
        simp

/-- Every run produced by `encode` has a count of at least one. -/
theorem encode_counts_pos (xs : List Nat) : ∀ p ∈ encode xs, 0 < p.2 := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    intro p hp
    cases hk : encode xs with
    | nil =>
      rw [encode_cons_nil x xs hk] at hp
      simp at hp
      subst hp
      simp
    | cons a rest =>
      obtain ⟨y, n⟩ := a
      rw [hk] at ih
      by_cases hxy : x = y
      · rw [encode_cons_same x y n xs rest hk hxy] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · simp
        · exact ih p (List.mem_cons_of_mem _ hp)
      · rw [encode_cons_diff x y n xs rest hk hxy] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · simp
        · exact ih p hp

/-- Two neighbouring runs in an encoding always carry different values. -/
theorem encode_neighbours_differ (xs : List Nat) :
    ∀ (i : Nat) (p q : Nat × Nat), (encode xs)[i]? = some p → (encode xs)[i + 1]? = some q →
      p.1 ≠ q.1 := by
  induction xs with
  | nil => intro i p q hp; simp [encode] at hp
  | cons x xs ih =>
    intro i p q hp hq
    cases hk : encode xs with
    | nil =>
      rw [encode_cons_nil x xs hk] at hp hq
      cases i <;> simp at hq
    | cons a rest =>
      obtain ⟨y, n⟩ := a
      rw [hk] at ih
      by_cases hxy : x = y
      · subst hxy
        rw [encode_cons_same x x n xs rest hk rfl] at hp hq
        cases i with
        | zero =>
          simp at hp hq
          subst hp
          exact ih 0 (x, n) q (by simp) (by simpa using hq)
        | succ j =>
          simp at hp hq
          exact ih (j + 1) p q (by simpa using hp) (by simpa using hq)
      · rw [encode_cons_diff x y n xs rest hk hxy] at hp hq
        cases i with
        | zero =>
          simp at hp hq
          subst hp
          subst hq
          exact hxy
        | succ j =>
          cases j with
          | zero =>
            simp at hp hq
            subst hp
            exact ih 0 (y, n) q (by simp) (by simpa using hq)
          | succ j =>
            simp at hp hq
            exact ih (j + 1) p q (by simpa using hp) (by simpa using hq)
