/-!
  Example 121: Thermostat Heating Control

  A thermostat with a target temperature, a hysteresis margin, the last measured
  temperature and a heater that is either on or off. Every accepted operation
  re-evaluates the heater with a hysteresis rule: the heater switches on when the
  temperature is below target minus margin, switches off when the temperature is
  above target plus margin, and keeps its previous state inside that band. This
  band avoids rapid on/off switching. A new target is accepted only inside a
  fixed allowed range; other targets are rejected and leave the thermostat
  unchanged.

  To be proven:
  * for every sequence of operations from the initial thermostat, the heater is
    never on while the measured temperature is above target plus margin;
  * the target temperature always stays inside the allowed range;
  * reacting to the same reading twice never switches the heater twice, so the
    heater changes at most once per tick.
-/

/-- The operations on the thermostat: a temperature reading taken at a tick, or a request to change the target. -/
inductive ThermoOp where
  /-- The thermostat takes a temperature measurement, in degrees. -/
  | reading (t : Int)
  /-- The user asks to change the target temperature. -/
  | setTarget (t : Int)
  deriving Repr

/-- The state of the thermostat. -/
structure Thermostat where
  /-- The temperature the user wants the room to reach. -/
  target : Int
  /-- The half-width of the band around the target in which the heater keeps its state. -/
  margin : Int
  /-- The last measured temperature. -/
  temp : Int
  /-- Whether the heater is currently running. -/
  heaterOn : Bool
  deriving Repr

/-- The lowest target temperature the user may choose. -/
def minTarget : Int := 15

/-- The highest target temperature the user may choose. -/
def maxTarget : Int := 25

/-- The thermostat at the start: target 20, margin 1, room at 20 degrees, heater off. -/
def initThermostat : Thermostat := { target := 20, margin := 1, temp := 20, heaterOn := false }

/-- The heater state that results from a measured temperature, a target, a margin and the previous heater state. -/
def hysteresis (t target margin : Int) (wasOn : Bool) : Bool :=
  if t < target - margin then true
  else if target + margin < t then false
  else wasOn

/-- Apply one operation. A reading updates the temperature and re-evaluates the heater. A target change is accepted only inside the allowed range, and then the heater is re-evaluated against the current temperature. -/
def applyOp (th : Thermostat) : ThermoOp → Thermostat
  | .reading t =>
    { th with temp := t, heaterOn := hysteresis t th.target th.margin th.heaterOn }
  | .setTarget t =>
    if minTarget ≤ t ∧ t ≤ maxTarget then
      { th with target := t, heaterOn := hysteresis th.temp t th.margin th.heaterOn }
    else th

/-- Run a list of operations, in order, starting from the initial thermostat. -/
def runThermostat (ops : List ThermoOp) : Thermostat := ops.foldl applyOp initThermostat

/-- Helper: when the hysteresis rule leaves the heater on, the temperature is not above target plus margin, provided the margin is nonnegative. -/
theorem hysteresis_on_le (t target margin : Int) (wasOn : Bool) (hm : 0 ≤ margin)
    (h : hysteresis t target margin wasOn = true) : t ≤ target + margin := by
  unfold hysteresis at h
  split at h
  · omega
  · split at h
    · simp at h
    · omega

/-- Helper: the hysteresis rule gives the same result when applied again to the same reading. -/
theorem hysteresis_idem (t target margin : Int) (wasOn : Bool) :
    hysteresis t target margin (hysteresis t target margin wasOn) = hysteresis t target margin wasOn := by
  unfold hysteresis
  by_cases h1 : t < target - margin
  · simp [h1]
  · by_cases h2 : target + margin < t
    · simp [h1, h2]
    · simp [h1, h2]

/-- Helper invariant: when the heater is on, the temperature is not above target plus margin; the margin is nonnegative; the target lies in the allowed range. -/
def ThermoInv (th : Thermostat) : Prop :=
  (th.heaterOn = true → th.temp ≤ th.target + th.margin) ∧ 0 ≤ th.margin ∧
    minTarget ≤ th.target ∧ th.target ≤ maxTarget

/-- Helper: the initial thermostat satisfies the invariant. -/
theorem init_inv : ThermoInv initThermostat := by
  simp [ThermoInv, initThermostat, minTarget, maxTarget]

/-- Helper: one operation preserves the invariant. -/
theorem applyOp_inv (th : Thermostat) (op : ThermoOp) (h : ThermoInv th) :
    ThermoInv (applyOp th op) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases op with
  | reading t =>
    simp only [applyOp]
    exact ⟨fun hon => hysteresis_on_le _ _ _ _ h2 hon, h2, h3, h4⟩
  | setTarget t =>
    simp only [applyOp]
    split
    · rename_i hr
      exact ⟨fun hon => hysteresis_on_le _ _ _ _ h2 hon, h2, hr.1, hr.2⟩
    · exact ⟨h1, h2, h3, h4⟩

/-- Helper: every run from an invariant state keeps the invariant. -/
theorem foldl_inv (ops : List ThermoOp) (th : Thermostat) (h : ThermoInv th) :
    ThermoInv (ops.foldl applyOp th) := by
  induction ops generalizing th with
  | nil => exact h
  | cons op ops ih => exact ih _ (applyOp_inv th op h)

/-- Whenever the heater is on after any sequence of operations, the measured temperature is not above the target plus the margin. -/
theorem heater_on_implies_not_hot (ops : List ThermoOp) :
    (runThermostat ops).heaterOn = true →
      (runThermostat ops).temp ≤ (runThermostat ops).target + (runThermostat ops).margin := by
  exact (foldl_inv ops initThermostat init_inv).1

/-- After any sequence of operations from the initial thermostat, the target temperature lies in the allowed range. -/
theorem target_in_range (ops : List ThermoOp) :
    minTarget ≤ (runThermostat ops).target ∧ (runThermostat ops).target ≤ maxTarget := by
  exact ⟨(foldl_inv ops initThermostat init_inv).2.2.1, (foldl_inv ops initThermostat init_inv).2.2.2⟩

/-- Applying the same reading twice in a row leaves the heater in the same state as applying it once. -/
theorem reading_twice_same_heater (th : Thermostat) (t : Int) :
    (applyOp (applyOp th (.reading t)) (.reading t)).heaterOn
      = (applyOp th (.reading t)).heaterOn := by
  simp only [applyOp]
  exact hysteresis_idem _ _ _ _
