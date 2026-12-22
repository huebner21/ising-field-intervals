import Lean
import Lean.Replay

/-! Kernel replay of safe project declarations against the external imports alone. -/
open Lean

def selected (m : Name) : Bool := (`Field).isPrefixOf m || m == `Alternation

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Field}] {}
  let mut base : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut files := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if selected m then
      files := files + 1
      for i in data.imports do
        if !selected i.module && !base.any (fun j => j.module == i.module) then
          base := base.push {module := i.module}
      for info in data.constants do
        if info matches .axiomInfo _ then
          throw (IO.userError s!"unexpected axiom {info.name}")
        if !info.isUnsafe && !info.isPartial then
          decls := decls.insert info.name info
  let before ← importModules base {}
  if before.header.moduleNames.any selected then
    throw (IO.userError "the base contains project modules")
  unless decls.contains `FieldInterval.theorem_one_cubic && decls.contains `FieldInterval.nonlinear_minimax do
    throw (IO.userError "missing target")
  let after ← before.replay decls
  for (name,_) in decls do
    unless after.contains name do
      throw (IO.userError s!"missing declaration {name}")
  IO.println s!"Kernel replay passed for {files} modules and {decls.size} safe declarations."
  IO.println "Includes FieldInterval.theorem_one_cubic and FieldInterval.nonlinear_minimax."
