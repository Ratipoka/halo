/-
The days of the week as a finite enumeration.

`Day` is an enumeration with seven constructors, one for each day, from Monday to
Sunday. `Day.next` gives the following day, with Sunday followed by Monday. The
type derives decidable equality, so facts about concrete days can be checked by
`decide`. `Day.isWeekend` marks Saturday and Sunday, and `Day.allDays` lists all
the days.

The theorems ask us to check that going forward seven days returns to the same
day, that `next` is a bijection of the days (it is injective, and every day is
the successor of some day), and a few concrete facts about the enumeration that
are verified by computation.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
-/

/-- The seven days of the week, from Monday to Sunday. -/
inductive Day where
  /-- Monday, the first day of the week. -/
  | monday
  /-- Tuesday. -/
  | tuesday
  /-- Wednesday. -/
  | wednesday
  /-- Thursday. -/
  | thursday
  /-- Friday. -/
  | friday
  /-- Saturday. -/
  | saturday
  /-- Sunday, the last day of the week. -/
  | sunday
  deriving DecidableEq, Repr

/-- The day that follows a given day; the week repeats after Sunday. -/
def Day.next : Day → Day
  | .monday => .tuesday
  | .tuesday => .wednesday
  | .wednesday => .thursday
  | .thursday => .friday
  | .friday => .saturday
  | .saturday => .sunday
  | .sunday => .monday

/-- Saturday and Sunday are the days of the weekend. -/
def Day.isWeekend : Day → Bool
  | .saturday => true
  | .sunday => true
  | _ => false

/-- All the days of the week, in order. -/
def Day.allDays : List Day :=
  [.monday, .tuesday, .wednesday, .thursday, .friday, .saturday, .sunday]

/-- Going forward seven days from any day leads back to the same day. -/
theorem next_seven (d : Day) : d.next.next.next.next.next.next.next = d := sorry

/-- Two days with the same successor are the same day. -/
theorem next_injective (a b : Day) (h : a.next = b.next) : a = b := sorry

/-- Every day is the successor of some day. -/
theorem next_surjective (d : Day) : ∃ e : Day, e.next = d := sorry

/-- Monday and Sunday are different days. -/
theorem monday_ne_sunday : Day.monday ≠ Day.sunday := sorry

/-- The day after Saturday is Sunday. -/
theorem saturday_next : Day.saturday.next = Day.sunday := sorry

/-- The list of all days contains exactly two weekend days. -/
theorem weekend_count : (Day.allDays.filter Day.isWeekend).length = 2 := sorry

/-- The list of all days has no repetition. -/
theorem allDays_nodup : Day.allDays.Nodup := sorry

/-- Every day occurs in the list of all days. -/
theorem mem_allDays (d : Day) : d ∈ Day.allDays := sorry
