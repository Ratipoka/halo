/-
Fast Fibonacci: complete proofs.

This file contains the same definitions and the same theorem statements as the
statements file, now fully proved. Helper lemmas establish the consecutive
ordering of Fibonacci numbers, a bound on the pair of consecutive values, and a
general correctness statement for the accumulator loop.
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

/-- The Fibonacci numbers satisfy their recurrence relation. -/
theorem fib_add_two (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := by
  show fib n + fib (n + 1) = fib (n + 1) + fib n
  exact Nat.add_comm _ _

/-- Consecutive Fibonacci numbers are weakly increasing. -/
theorem fib_le_succ (n : Nat) : fib n ≤ fib (n + 1) := by
  cases n with
  | zero => decide
  | succ m =>
    cases m with
    | zero => decide
    | succ k =>
      have h : fib (k + 3) = fib (k + 2) + fib (k + 1) := fib_add_two (k + 1)
      show fib (k + 2) ≤ fib (k + 3)
      omega

/-- The Fibonacci sequence is monotone: a larger index never gives a smaller value. -/
theorem fib_mono (m n : Nat) (h : m ≤ n) : fib m ≤ fib n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact Nat.le_refl _
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact Nat.le_trans (ih hmk) (fib_le_succ k)
    · have hm : m = k + 1 := by omega
      subst hm
      exact Nat.le_refl _

/-- Joint bounds on consecutive Fibonacci numbers, proved by induction. -/
theorem fib_bounds (n : Nat) : n ≤ fib (n + 1) ∧ n + 1 ≤ fib (n + 2) ∧ 1 ≤ fib (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h4 : fib (k + 3) = fib (k + 2) + fib (k + 1) := fib_add_two (k + 1)
    refine ⟨?_, ?_, ?_⟩
    · show k + 1 ≤ fib (k + 2)
      omega
    · show k + 1 + 1 ≤ fib (k + 3)
      omega
    · show 1 ≤ fib (k + 2)
      omega

/-- The Fibonacci numbers grow at least linearly: `fib n` is at least `n - 1`
whenever `n` is at least one. -/
theorem fib_ge (n : Nat) (h : 1 ≤ n) : n - 1 ≤ fib n := by
  obtain ⟨h1, _, _⟩ := fib_bounds (n - 1)
  have hn : n - 1 + 1 = n := by omega
  rw [hn] at h1
  exact h1

/-- Invariant of the accumulator loop: running it `n` steps from the pair of
consecutive Fibonacci numbers `(fib k, fib (k + 1))` gives `fib (n + k)`. -/
theorem fastFibLoop_spec (n k : Nat) : fastFibLoop n (fib k) (fib (k + 1)) = fib (n + k) := by
  induction n generalizing k with
  | zero => simp [fastFibLoop]
  | succ m ih =>
    have e : fib k + fib (k + 1) = fib (k + 2) := by
      rw [fib_add_two]
      omega
    show fastFibLoop m (fib (k + 1)) (fib k + fib (k + 1)) = fib (m + 1 + k)
    rw [e]
    have h := ih (k + 1)
    rw [show m + (k + 1) = m + 1 + k by omega] at h
    exact h

/-- The fast version returns the same value as the naive one for every `n`. -/
theorem fastFib_eq_fib (n : Nat) : fastFib n = fib n := by
  have h := fastFibLoop_spec n 0
  have h0 : fib 0 = 0 := rfl
  have h1 : fib (0 + 1) = 1 := rfl
  rw [h0, h1, Nat.add_zero] at h
  exact h
