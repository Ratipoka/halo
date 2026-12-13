/-
  Example 19: Zip and Unzip

  This file defines two list operations on natural numbers:
  - `myZip` pairs up two lists position by position. When the lists have
    different lengths, the tail of the longer list is ignored.
  - `myUnzip` turns a list of pairs back into a pair of lists.

  To be proven: how unzipping a zipped pair of lists behaves, how zipping the
  components of an unzipped list behaves, and how long a zipped list is.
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
  sorry

/-- Zipping the two components of an unzipped list gives back the original list of pairs. -/
theorem zip_unzip (ps : List (Nat × Nat)) :
    myZip (myUnzip ps).1 (myUnzip ps).2 = ps := by
  sorry

/-- The zipped list has as many elements as the shorter of the two input lists. -/
theorem length_zip (xs ys : List Nat) :
    (myZip xs ys).length = min xs.length ys.length := by
  sorry
