import Field
import Lean

/-! Inspect every kernel declaration from these modules, including generated
and private declarations. A shared traversal visits dependencies only once. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules : NameSet := {}
  let mut proofs := 0
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      let md := env.header.moduleNames[idx.toNat]!
      if md == `Alternation || (`Field).isPrefixOf md then
        names := names.push n
        modules := modules.insert md
        if ci matches .thmInfo _ then proofs := proofs + 1
  if proofs == 0 then throwError "No imported theorems found"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, s) := (action.run env).run {}
  for ax in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Modules (including shared Alternation) with declarations: {modules.toList.length}"
  IO.println s!"Kernel declarations including generated auxiliaries: {names.size}"
  IO.println s!"Theorem declarations including generated auxiliaries: {proofs}"
  IO.println s!"Axioms in the union of all dependency trees: {s.axioms}"
