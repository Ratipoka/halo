/-
The days of the week as a finite enumeration: complete proofs.

This file contains the same definitions and theorem statements as the statements
file, now fully proved. Most facts are checked by case analysis on the seven
constructors, where each case reduces by computation. The facts about concrete
days and lists are closed by `decide`, which evaluates the decidable proposition.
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
theorem next_seven (d : Day) : d.next.next.next.next.next.next.next = d := by
  cases d <;> rfl

/-- Two days with the same successor are the same day. -/
theorem next_injective (a b : Day) (h : a.next = b.next) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Day.next] at h)

/-- Every day is the successor of some day. -/
theorem next_surjective (d : Day) : ∃ e : Day, e.next = d := by
  cases d
  · exact ⟨.sunday, rfl⟩
  · exact ⟨.monday, rfl⟩
  · exact ⟨.tuesday, rfl⟩
  · exact ⟨.wednesday, rfl⟩
  · exact ⟨.thursday, rfl⟩
  · exact ⟨.friday, rfl⟩
  · exact ⟨.saturday, rfl⟩

/-- Monday and Sunday are different days. -/
theorem monday_ne_sunday : Day.monday ≠ Day.sunday := by
  decide

/-- The day after Saturday is Sunday. -/
theorem saturday_next : Day.saturday.next = Day.sunday := by
  decide

/-- The list of all days contains exactly two weekend days. -/
theorem weekend_count : (Day.allDays.filter Day.isWeekend).length = 2 := by
  decide

/-- The list of all days has no repetition. -/
theorem allDays_nodup : Day.allDays.Nodup := by
  decide

/-- Every day occurs in the list of all days. -/
theorem mem_allDays (d : Day) : d ∈ Day.allDays := by
  cases d <;> decide
