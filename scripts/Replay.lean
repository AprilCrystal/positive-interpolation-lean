import Lean.Replay
import Lean.Util.Path

/-! Check a compiled project module with the Lean kernel. Read its own
declarations as data. Only its dependencies are imported. This keeps the
compiler's private auxiliary names in their original module scopes. -/
open Lean

def main (args : List String) : IO Unit := do
  let [mod] := args | throw <| IO.userError "Pass one module name"
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData (← findOLean mod.toName)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut thms := 0
  for ci in data.constants do
    -- The equation compiler creates an executable companion to a
    -- recursive definition. Only the kernel definition enters proofs.
    if ci.isPartial && ci.name.getString! == "_unsafe_rec" then continue
    if ci.isAxiom || ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unexpected declaration in {mod}: {ci.name}"
    if ci.getUsedConstantsAsSet.contains `sorryAx then
      throw <| IO.userError s!"Incomplete proof in {mod}: {ci.name}"
    if let .thmInfo _ := ci then thms := thms + 1
    decls := decls.insert ci.name ci
  let base ← importModules data.imports {}
  let checked ← base.replay decls
  for (n, _) in decls do
    if base.contains n || !checked.contains n then
      throw <| IO.userError s!"Could not verify that {n} was replayed"
  IO.println s!"{mod} passed kernel replay ({decls.size} declarations, {thms} theorems)"
