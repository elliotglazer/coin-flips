import Prognostics
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/- A diagnostic outside the authored library. It reads the compiled module data.
   The two tests against tiny auxiliary declarations are a guard on axiom detection.
   The auxiliary declarations are only in the test file, never in Prognostics. -/

open Lean Elab Command

private theorem reflexivityControl (n : Nat) : n = n := rfl

private theorem choiceControl (h : Nonempty Nat) :
    Classical.choice h = Classical.choice h := rfl

run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let zero ← collectAxioms ``reflexivityControl
  let positive ← collectAxioms ``choiceControl
  unless zero.isEmpty && positive.contains `Classical.choice do
    throwError "Axiom detection controls failed"
  let env ← getEnv
  let mut modules := 0
  let mut total := 0
  let mut theorems := 0
  let mut used : NameSet := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Prognostics).isPrefixOf name then
      modules := modules + 1
      let mut localTheorems := 0
      for c in data.constants do
        if let .axiomInfo _ := c then
          throwError "Axiom introduced in {name} by {c.name}"
        if let .thmInfo _ := c then
          localTheorems := localTheorems + 1
        let axioms ← collectAxioms c.name
        for a in axioms do
          unless allowed.contains a do
            throwError "Unexpected axiom {a} via {c.name} in {name}"
          used := used.insert a
      IO.println s!"MODULE {name} {data.constants.size} {localTheorems}"
      total := total + data.constants.size
      theorems := theorems + localTheorems
  unless modules == 95 && theorems > 0 && allowed.all (fun a => used.contains a) do
    throwError "Unexpected coverage of the library or its dependencies"
  IO.println s!"PASS {modules} {total} {theorems} propext Classical.choice Quot.sound"
