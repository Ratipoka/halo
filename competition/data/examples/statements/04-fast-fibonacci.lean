/-
Fast Fibonacci.

The Fibonacci sequence starts with `0, 1` and each further term is the sum of
the two previous ones. The naive definition below follows the recurrence
directly, which makes it exponentially slow because it recomputes the same
values over and over. The second definition computes the same sequence in a
linear number of steps by carrying a pair of accumulators along a
tail-recursive loop.

The theorems ask us to check that the fast version returns the same values as
the naive one, that the naive definition satisfies the recurrence, and some
growth properties of the sequence.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- The naive Fibonacci function, following the defining recurrence directly.
It is correct but takes exponential time. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- Tail-recursive loop for the linear Fibonacci computation. The loop runs
`n` steps, advancing the pair of accumulators `a` and `b` at each step, and
returns the first accumulator at the end. -/
def fastFibLoop : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n + 1, a, b => fastFibLoop n b (a + b)

/-- The fast Fibonacci function, computed in a linear number of steps by
running the accumulator loop from the initial pair `(0, 1)`. -/
def fastFib (n : Nat) : Nat := fastFibLoop n 0 1

/-- The fast version returns the same value as the naive one for every `n`. -/
theorem fastFib_eq_fib (n : Nat) : fastFib n = fib n := sorry

/-- The Fibonacci numbers satisfy their recurrence relation. -/
theorem fib_add_two (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := sorry

/-- The Fibonacci sequence is monotone: a larger index never gives a smaller value. -/
theorem fib_mono (m n : Nat) (h : m ≤ n) : fib m ≤ fib n := sorry

/-- The Fibonacci numbers grow at least linearly: `fib n` is at least `n - 1`
whenever `n` is at least one. -/
theorem fib_ge (n : Nat) (h : 1 ≤ n) : n - 1 ≤ fib n := sorry
