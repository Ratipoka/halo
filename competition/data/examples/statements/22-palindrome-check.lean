/-
  Example 22: Palindrome Check

  This file defines `isPalindrome`, which tells whether a list of natural
  numbers reads the same forwards and backwards.

  To be proven: the Boolean check agrees with the equation "list equals its
  reverse"; every list followed by its own reverse is a palindrome; and in a
  palindrome, elements at mirrored positions are equal.
-/

/-- Decide whether a list of natural numbers is equal to its own reverse. -/
def isPalindrome (xs : List Nat) : Bool :=
  decide (xs = xs.reverse)

/-- `isPalindrome` returns true exactly when the list equals its reverse. -/
theorem isPalindrome_iff (xs : List Nat) : isPalindrome xs = true ↔ xs = xs.reverse := by
  sorry

/-- Appending a list to its own reverse always gives a palindrome. -/
theorem palindrome_append_reverse (xs : List Nat) : isPalindrome (xs ++ xs.reverse) = true := by
  sorry

/-- In a palindrome, the element at position `i` equals the element at the mirrored position counted from the end. -/
theorem palindrome_mirror (xs : List Nat) (h : isPalindrome xs = true) (i : Nat)
    (hi : i < xs.length) :
    xs[i]? = xs[xs.length - 1 - i]? := by
  sorry
