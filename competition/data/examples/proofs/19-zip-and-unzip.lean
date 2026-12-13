/-
  Example 19: Zip and Unzip (proofs)

  Same definitions and statements as the statements file, with complete proofs.
  Defines `myZip` and `myUnzip`, and proves their length and inversion facts.
-/

/-- Pair the elements of two lists position by position, stopping at the end of the shorter list. -/
def myZip : List Nat → List Nat → List (Nat × Nat)
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, y :: ys => (x, y) :: myZip xs ys

/-- Split a list of pairs into the list of first components and the list of second components. -/
def myUnzip : List (Nat × Nat) → List Nat × List Nat
  | [] => ([], [])
  | (a, b) :: ps =>
    let r := myUnzip ps
    (a :: r.1, b :: r.2)

/-- Unzipping a zipped pair of lists gives back both inputs, each cut to the length of the shorter one. -/
theorem unzip_zip (xs ys : List Nat) :
    myUnzip (myZip xs ys) =
      (xs.take (min xs.length ys.length), ys.take (min xs.length ys.length)) := by
  induction xs generalizing ys with
  | nil => simp [myZip, myUnzip]
  | cons x xs ih =>
    cases ys with
    | nil => simp [myZip, myUnzip]
    | cons y ys =>
      have h : min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 := by
        omega
      simp [myZip, myUnzip, ih, h]

/-- Zipping the two components of an unzipped list gives back the original list of pairs. -/
theorem zip_unzip (ps : List (Nat × Nat)) :
    myZip (myUnzip ps).1 (myUnzip ps).2 = ps := by
  induction ps with
  | nil => simp [myZip, myUnzip]
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp [myZip, myUnzip, ih]

/-- The zipped list has as many elements as the shorter of the two input lists. -/
theorem length_zip (xs ys : List Nat) :
    (myZip xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [myZip]
  | cons x xs ih =>
    cases ys with
    | nil => simp [myZip]
    | cons y ys =>
      have h : min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 := by
        omega
      simp [myZip, ih, h]
