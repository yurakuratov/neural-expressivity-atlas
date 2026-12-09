import Lean.Util.CollectAxioms

open Lean in
run_meta do
  let env ← getEnv
  let ours := env.header.moduleNames.map fun m =>
    [`Core, `Papers, `Research, `NNExpressivity].any (·.isPrefixOf m)
  let mut checked : Nat := 0
  for (name, info) in env.constants do
    unless info.isTheorem do continue
    let some idx := env.getModuleIdxFor? name | continue
    unless ours[idx]! do continue
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"
    checked := checked + 1
  logInfo m!"Audited {checked} project theorems."
