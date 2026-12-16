import Lean.Replay

/- Recheck all theorem closures in the four project module trees, without relying on a cached list
   of axioms. This is an optional standalone verification utility, not
   imported by any proof. It deliberately imports no project tactics.
   Run with the same Lean 4.34.1 binary and package search path. -/

open Lean

private def dependencySet (ci : ConstantInfo) : NameSet :=
  let base := ci.getUsedConstantsAsSet
  match ci with
  | .inductInfo ind => base ++ NameSet.ofList ind.all
  | .quotInfo _ => base.insert `Eq
  | _ => base

private def collect (env : Environment) (target : Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut picked : Std.HashMap Name ConstantInfo := {}
  let targets := env.constants.fold (init := #[]) fun acc n ci => Id.run do
    if !(ci matches .thmInfo _) then return acc
    let some idx := env.getModuleIdxFor? n | return acc
    let modName := env.header.moduleNames[idx]!
    if [`OAI, `Singmaster, `Growing07, `PrimeNumberTheoremAnd].any (·.isPrefixOf modName)
    then return acc.push n
    return acc
  unless targets.contains target do throw (IO.userError "target omitted")
  IO.println s!"Imported theorem declarations (including generated): {targets.size}"
  let mut front := targets
  let mut ax : NameSet := {}
  for _ in [:(env.constants.map₁.size+2)] do
    if front.isEmpty then break
    let mut next := #[]
    for n in front do
      if picked.contains n then continue
      let some ci := env.toKernelEnv.find? n
        | throw (IO.userError s!"unknown constant {n}")
      if ci.name != n || ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"unexpected declaration: {n}")
      if ci matches .axiomInfo _ then
        if ![`propext, `Classical.choice, `Quot.sound].contains n then
          throw (IO.userError s!"unexpected axiom {n}")
        ax := ax.insert n
      picked := picked.insert n ci
      for d in dependencySet ci do
        if !picked.contains d then next := next.push d
    front := next
  unless front.isEmpty do throw (IO.userError "incomplete traversal")
  IO.println s!"Reachable constants: {picked.size}; axioms: {ax.toList}"
  return picked

def main (args : List String) : IO Unit := do
  let [modName, thName] := args
    | throw (IO.userError "usage: lean --run VerifyAll.lean Module.Name Theorem.Name")
  let target := thName.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := modName.toName}] {} (trustLevel := 0) (loadExts := false)
  let some (.thmInfo old) := env.toKernelEnv.find? target
    | throw (IO.userError "expected a theorem")
  let picked ← collect env target
  (← IO.getStdout).flush
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay picked
  let some (.thmInfo checked) := fresh.find? target
    | throw (IO.userError "missing replayed theorem")
  unless checked.type == old.type && checked.value == old.value do
    throw (IO.userError "replayed theorem differs")
  IO.println s!"OK: fresh kernel replay of all imported project theorem closures, including {target}"

