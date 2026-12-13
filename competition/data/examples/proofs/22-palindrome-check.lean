/-
  Example 22: Palindrome Check (proofs)

  Same definition and statements as the statements file, with complete proofs.
-/

/-- Decide whether a list of natural numbers is equal to its own reverse. -/
def isPalindrome (xs : List Nat) : Bool :=
  decide (xs = xs.reverse)

/-- `isPalindrome` returns true exactly when the list equals its reverse. -/
theorem isPalindrome_iff (xs : List Nat) : isPalindrome xs = true ↔ xs = xs.reverse := by
  simp [isPalindrome]

/-- Appending a list to its own reverse always gives a palindrome. -/
theorem palindrome_append_reverse (xs : List Nat) : isPalindrome (xs ++ xs.reverse) = true := by
  simp [isPalindrome]

/-- In a palindrome, the element at position `i` equals the element at the mirrored position counted from the end. -/
theorem palindrome_mirror (xs : List Nat) (h : isPalindrome xs = true) (i : Nat)
    (hi : i < xs.length) :
    xs[i]? = xs[xs.length - 1 - i]? := by
  have hr : xs = xs.reverse := (isPalindrome_iff xs).1 h
  have key : xs[i]? = xs.reverse[i]? := congrArg (fun l => l[i]?) hr
  rw [List.getElem?_reverse hi] at key
  exact key
