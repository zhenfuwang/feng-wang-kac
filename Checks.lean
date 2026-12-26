import FengWangKac
import Lean.Util.CollectAxioms

/-! Audit all theorems and definitions in the imported project modules.
Share the dependency traversal across declarations, including private helpers. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.modules, data in env.header.moduleData do
    if (`FengWangKac).isPrefixOf mod.module then
      names := names ++ data.constNames
  if names.isEmpty then
    throwError "No project declarations were found"
  let visit : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, result) := (visit.run env).run {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in result.axioms do
    unless allowed.contains axiomName do
      throwError "Unexpected axiom dependency: {axiomName}"
  logInfo m!"Audited {names.size} declarations. Axiom dependencies: {result.axioms}"
