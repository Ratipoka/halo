/-
Compares a compiled submission with the compiled statement file.
Run as `LEAN_PATH=<dir holding Spec.olean and Cand.olean> lean --run Check.lean [target assumed...]`.
With a target, only it must be proved, and it may rest on the assumed theorems.
-/
import Lean
open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Axioms that `roots` depend on, directly or through constants outside `assumed`. -/
partial def axiomsOf (env : Environment) (roots : List Name) (assumed : List Name) : NameSet :=
  go roots (assumed.foldl (·.insert ·) {}) {}
where
  go : List Name → NameSet → NameSet → NameSet
    | [], _, found => found
    | n :: rest, seen, found =>
      if seen.contains n then go rest seen found else
      let seen := seen.insert n
      match env.find? n with
      | none => go rest seen found
      | some (.axiomInfo _) => go rest seen (found.insert n)
      | some info =>
        let used := info.type.getUsedConstants ++
          (info.value? (allowOpaque := true)).elim #[] Expr.getUsedConstants
        go (used.toList ++ rest) seen found

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def load (module : Name) : IO Environment :=
  importModules #[{ module }] {} (trustLevel := 0)

/-- Whether `name` is the theorem written `written`, inside a namespace or not. -/
def isWritten (name : Name) (written : String) : Bool :=
  name.toString == written || name.toString.endsWith ("." ++ written)

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let spec ← load `Spec
  let cand ← load `Cand
  let some specIdx := spec.getModuleIdx? `Spec | throw <| IO.userError "Spec not loaded"
  let mut problems : Array String := #[]
  let mut checked : List Name := []
  for name in spec.header.moduleData[specIdx.toNat]!.constNames do
    -- `noConfusion` is generated per inductive and elaborates differently from one build to the next.
    if name.isInternalDetail then continue
    if name matches .str _ "noConfusion" | .str _ "noConfusionType" then continue
    let some expected := spec.find? name | continue
    match cand.find? name with
    | none => problems := problems.push s!"`{name}` is missing"
    | some actual =>
      if kind actual != kind expected then
        problems := problems.push s!"`{name}` must stay a {kind expected}"
      else if actual.type != expected.type then
        problems := problems.push s!"the statement or signature of `{name}` changed"
      checked := name :: checked
  let mut roots := checked
  let mut assumed : List Name := []
  if let target :: earlier := args then
    roots := checked.filter (isWritten · target)
    if roots.isEmpty then problems := problems.push s!"`{target}` is missing"
    assumed := checked.filter fun name => earlier.any (isWritten name)
  for ax in (axiomsOf cand roots assumed).toList do
    unless allowedAxioms.contains ax do
      problems := problems.push <|
        if ax == ``sorryAx then "a `sorry` remains" else s!"axiom `{ax}` is not allowed"
  for problem in problems do
    IO.println problem
  return if problems.isEmpty then 0 else 1
