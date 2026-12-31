import Lean.Replay

/-!
# Replay the project into the kernel over its external imports

Run with `lake env lean --run ReplayLibrary.lean` after building. This
standalone audit does not enter the project import graph. It reads the
object files of the ordinary (non-module-system) library, constructs a
new environment containing only the external imports, and replays all
project constants using Lean's own kernel replay implementation.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo := [`Prognostics]
  let mut visited : NameSet := {}
  let mut deps : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut duplicate := 0
  let mut additional : Array TheoremVal := #[]
  let mut theorems := 0
  let mut generated := 0
  repeat
    let m :: rest := todo | break
    todo := rest
    if visited.contains m then continue
    visited := visited.insert m
    let file ← findOLean m
    let parts ← readModuleDataParts #[file]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"No module data for {m}"
    if data.isModule then
      throw <| IO.userError s!"Module-system object {m} requires a separate replay"
    for dep in data.imports do
      if (`Prognostics).isPrefixOf dep.module then
        todo := dep.module :: todo
      else
        deps := deps.insert dep.module
    unless data.constNames.size == data.constants.size do
      throw <| IO.userError s!"Constant table size differs for {m}"
    for n in data.constNames, ci in data.constants do
      unless ci.name == n do
        throw <| IO.userError s!"Mismatched name {n} in {m}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Unexpected project axiom {n} in {m}"
      if let .thmInfo _ := ci then theorems := theorems + 1
      if ci.isUnsafe || ci.isPartial then
        if generated < 6 then IO.println s!"Generated entry outside kernel replay {n}"
        generated := generated + 1
      if let some old := constants[n]? then
        match old, ci with
        | .thmInfo a, .thmInfo b =>
          unless a.name == b.name && a.type == b.type &&
              a.levelParams == b.levelParams && a.all == b.all do
            throw <| IO.userError s!"Distinct theorems named {n} in {m}"
          if a.value != b.value then additional := additional.push b
          duplicate := duplicate + 1
          continue
        | _, _ => throw <| IO.userError s!"Duplicate non-theorem {n} in {m}"
      constants := constants.insert n ci
  if constants.isEmpty || theorems == 0 then throw <| IO.userError "Empty project"
  -- Some generated equation lemmas have the same statement in several
  -- modules with different proof terms. Also check each distinct term,
  -- under a fresh name, in addition to Lean's usual statement comparison.
  for h in additional, i in [:additional.size] do
    let n := Name.num `ReplayLibrary.extra i
    if constants.contains n then throw <| IO.userError s!"Audit name collision {n}"
    constants := constants.insert n (.thmInfo { h with name := n, all := [n] })
  let imports := deps.toList.toArray.map (fun n => ({module := n} : Import))
  let base ← importModules imports {}
  if base.header.moduleNames.any (fun m => (`Prognostics).isPrefixOf m) then
    throw <| IO.userError "Project dependency in external base"
  IO.println s!"Replaying {constants.size} constants (including {additional.size} additional proof terms) from {visited.toList.length} modules"
  let checked ← base.replay constants
  for (n, ci) in constants do
    if ci.isUnsafe || ci.isPartial then continue
    unless (checked.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"No kernel declaration for {n}"
  IO.println s!"Kernel replay passed. Theorem entries {theorems}, including {duplicate} repeated statements. Unsafe or partial entries skipped by the kernel {generated}."
