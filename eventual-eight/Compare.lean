import Lean

/- Standalone comparison; no imports from the proof project or from the target.
It checks the compiled expression, not the pretty-printed statement.
The target and proof are loaded separately and without running extensions. -/
open Lean

private def kind (c : ConstantInfo) : Nat :=
  match c with
  | .defnInfo _ => 0
  | .inductInfo _ => 1
  | .ctorInfo _ => 2
  | .recInfo _ => 3
  | .opaqueInfo _ => 4
  | .thmInfo _ => 5
  | .axiomInfo _ => 6
  | .quotInfo _ => 7

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let goal ← importModules #[{module := `Target}] {} (trustLevel := 0) (loadExts := false)
  let some (.defnInfo defn) := goal.toKernelEnv.find? `IndependentTarget
    | throw (IO.userError "missing target")
  let proof ← importModules #[{module := `Singmaster.Eight}] {} (trustLevel := 0) (loadExts := false)
  let some (.thmInfo thm) := proof.toKernelEnv.find? `Singmaster.eventual_eight_and_3003
    | throw (IO.userError "missing theorem")
  unless thm.levelParams.isEmpty && thm.type == defn.value do
    throw (IO.userError "theorem does not match target")
  IO.println "OK: theorem type matches the separately elaborated target."
  let mut frontier := defn.value.getUsedConstants ++ #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  for _ in [:(goal.constants.map₁.size + 2)] do
    if frontier.isEmpty then break
    let mut next := #[]
    for n in frontier do
      if seen.contains n then continue
      seen := seen.insert n
      let some a := goal.toKernelEnv.find? n | throw (IO.userError s!"unknown in target: {n}")
      let some b := proof.toKernelEnv.find? n | throw (IO.userError s!"unknown in proof: {n}")
      unless kind a == kind b && a.levelParams == b.levelParams && a.type == b.type &&
        a.value? true == b.value? true do
        throw (IO.userError s!"declaration differs for {n}")
      for d in a.getUsedConstantsAsSet do
        if !seen.contains d then next := next.push d
    frontier := next
  unless frontier.isEmpty do throw (IO.userError "traversal incomplete")
  IO.println s!"OK: compared types, universes, available bodies and declaration kinds for {seen.toList.length} constants reachable from the target and three standard axioms."
