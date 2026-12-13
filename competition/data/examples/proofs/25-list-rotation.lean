/-
  Example 25: List Rotation (proofs)

  Same definitions and statements as the statements file, with complete
  proofs. The helper lemmas establish that a single rotation is a permutation,
  that it commutes with repeated rotation, and that rotating a concatenation
  by the length of its first part swaps the two parts. The linear-time rotation
  is checked against the step-by-step rotation by reducing the amount modulo
  the length and splitting the list at that point.
-/

/-- Move the first element of a list of natural numbers to the end. -/
def rotateOnce : List Nat → List Nat
  | [] => []
  | x :: xs => xs ++ [x]

/-- Rotate a list of natural numbers left by `k` positions, by applying a single left rotation `k` times. -/
def rotate (xs : List Nat) : Nat → List Nat
  | 0 => xs
  | k + 1 => rotate (rotateOnce xs) k

/-- Rotate a list of natural numbers left by `k` positions, computed directly in time linear in the length of the list. -/
def rotateLinear (xs : List Nat) (k : Nat) : List Nat :=
  xs.drop (k % xs.length) ++ xs.take (k % xs.length)

/-- A single rotation keeps the same elements. -/
theorem rotateOnce_perm (xs : List Nat) : (rotateOnce xs).Perm xs := by
  cases xs with
  | nil => simp [rotateOnce]
  | cons x xs =>
    simp only [rotateOnce]
    exact List.perm_append_singleton x xs

/-- A rotated list contains exactly the same elements as the original, with the same multiplicities. -/
theorem rotate_perm (xs : List Nat) (k : Nat) : (rotate xs k).Perm xs := by
  induction k generalizing xs with
  | zero => simp [rotate]
  | succ k ih =>
    simp only [rotate]
    exact (ih (rotateOnce xs)).trans (rotateOnce_perm xs)

/-- Rotating one step and then `k` steps is the same as doing `k` steps and then one step. -/
theorem rotate_once_comm (k : Nat) : ∀ xs : List Nat,
    rotate (rotateOnce xs) k = rotateOnce (rotate xs k) := by
  induction k with
  | zero => intro xs; simp [rotate]
  | succ k ih =>
    intro xs
    simp only [rotate]
    exact ih (rotateOnce xs)

/-- Rotating `xs ++ ys` by the length of `xs` moves `xs` behind `ys`. -/
theorem rotate_append_length (xs ys : List Nat) :
    rotate (xs ++ ys) xs.length = ys ++ xs := by
  induction xs generalizing ys with
  | nil => simp [rotate]
  | cons x xs ih =>
    have h := ih (ys ++ [x])
    rw [List.length_cons, List.cons_append]
    simp only [rotate, rotateOnce]
    simpa [List.append_assoc] using h

/-- Rotating a list by its own length gives back the list. -/
theorem rotate_full (xs : List Nat) : rotate xs xs.length = xs := by
  have h := rotate_append_length xs []
  simpa using h

/-- Rotating left by `a` and then by `b` is the same as rotating left by `a + b`. -/
theorem rotate_rotate (xs : List Nat) (a b : Nat) :
    rotate (rotate xs a) b = rotate xs (a + b) := by
  induction b generalizing xs with
  | zero => simp [rotate]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [rotate]
    rw [← rotate_once_comm a xs]
    exact ih (rotateOnce xs)

/-- Rotating the empty list gives the empty list, whatever the amount. -/
theorem rotate_nil_eq (k : Nat) : rotate [] k = [] := by
  induction k with
  | zero => simp [rotate]
  | succ k ih => simp [rotate, rotateOnce, ih]

/-- Rotating by a multiple of the length gives back the list. -/
theorem rotate_mul_length (xs : List Nat) (q : Nat) :
    rotate xs (xs.length * q) = xs := by
  induction q with
  | zero => simp [rotate]
  | succ q ih =>
    rw [Nat.mul_add, Nat.mul_one, ← rotate_rotate, ih, rotate_full]

/-- For an amount at most the length, rotation is the drop and take split. -/
theorem rotate_eq_drop_take (xs : List Nat) (r : Nat) (hr : r ≤ xs.length) :
    rotate xs r = xs.drop r ++ xs.take r := by
  induction r generalizing xs with
  | zero => simp [rotate]
  | succ r ih =>
    cases xs with
    | nil => simp at hr
    | cons x t =>
      have hr' : r ≤ t.length := by simp at hr; omega
      have hlen : r ≤ (t ++ [x]).length := by simp; omega
      simp only [rotate, rotateOnce]
      rw [ih (t ++ [x]) hlen, List.drop_append_of_le_length hr',
        List.take_append_of_le_length hr']
      simp

/-- The linear-time rotation returns the same list as applying the single rotation `k` times. -/
theorem rotateLinear_eq_rotate (xs : List Nat) (k : Nat) :
    rotateLinear xs k = rotate xs k := by
  cases xs with
  | nil => simp [rotateLinear, rotate_nil_eq]
  | cons x t =>
    have hpos : 0 < (x :: t).length := by simp
    have hmod : k % (x :: t).length ≤ (x :: t).length :=
      Nat.le_of_lt (Nat.mod_lt k hpos)
    have hk : rotate (x :: t) k = rotate (x :: t) (k % (x :: t).length) := by
      have e : rotate (x :: t) ((x :: t).length * (k / (x :: t).length)
          + k % (x :: t).length) = rotate (x :: t) k := by
        rw [Nat.div_add_mod]
      rw [← e, ← rotate_rotate, rotate_mul_length]
    unfold rotateLinear
    rw [hk, rotate_eq_drop_take _ _ hmod]
