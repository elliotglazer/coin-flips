import Prognostics
import Lean.Util.CollectAxioms

/-!
Replay this file with `lake env lean AuditAll.lean` after building the project.
The check ranges over declarations of the library, including private ones.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut used : NameSet := {}
  let mut modules := 0
  let mut count := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless (`Prognostics).isPrefixOf modName do continue
    modules := modules + 1
    for n in env.header.moduleData[i]!.constNames do
      count := count + 1
      for ax in (← collectAxioms n) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {n} from module {modName}"
        used := used.insert ax
  if count == 0 then throwError "No project declarations found"
  logInfo m!"Checked {count} declarations in {modules} project modules. Axioms used {used.toList}"
