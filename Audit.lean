import Continuance
import Lean

open Lean Elab Command

run_cmd do
  let environment ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked := 0
  for (name, declaration) in environment.constants.toList do
    if Name.isPrefixOf `Continuance name then
      match declaration with
      | .axiomInfo _ => throwError "project axiom {name}"
      | .defnInfo definition =>
          if definition.safety == .unsafe then throwError "unsafe project definition {name}"
      | .thmInfo _ =>
          for dependency in ← collectAxioms name do
            unless allowed.contains dependency do
              throwError "unapproved axiom {dependency} in {name}"
          checked := checked + 1
      | _ => pure ()
  if checked == 0 then throwError "no project theorems found"
  logInfo m!"audited {checked} project theorems"
