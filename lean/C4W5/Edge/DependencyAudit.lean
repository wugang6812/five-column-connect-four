import Lean

open Lean Elab Command

namespace Grand.DependencyAudit

private partial def visit (env : Environment) (name : Name) : StateM NameSet Unit := do
  if (← get).contains name then return
  let some i := env.getModuleIdxFor? name | return
  let modName := env.header.moduleNames[i.toNat]!
  if [`Mathlib, `Lean, `Init, `Std, `Batteries, `Aesop, `Qq, `Plausible,
      `ImportGraph, `ProofWidgets, `LeanSearchClient].any (·.isPrefixOf modName) then return
  modify (·.insert name)
  let some info := env.checked.get.find? name | return
  let fromExpr (e : Expr) := e.getUsedConstants.forM (visit env)
  fromExpr info.type
  match info with
  | .defnInfo v => fromExpr v.value
  | .thmInfo v => fromExpr v.value
  | .opaqueInfo v => fromExpr v.value
  | .inductInfo v => v.ctors.forM (visit env)
  | .recInfo v => v.rules.forM fun r => fromExpr r.rhs
  | _ => pure ()

/-- Inspect the kernel environment, including proof terms. The required witness
    guards against treating an imported theorem with an unavailable body as a leaf. -/
elab "#grand_deps " root:ident witness:ident output:str : command => do
  let env ← getEnv
  let visited := ((visit env root.getId).run {}).2
  unless visited.contains witness.getId do
    throwError "expected proof dependency {witness.getId} is missing"
  let mut rows := #[]
  for name in visited.toArray do
    let some i := env.getModuleIdxFor? name | throwError "missing module for {name}"
    let modName := env.header.moduleNames[i.toNat]!
    rows := rows.push s!"{modName}\t{name}"
  let sorted := rows.qsort (· < ·)
  liftIO <| IO.FS.writeFile output.getString (String.intercalate "\n" sorted.toList ++ "\n")
  logInfo m!"{root.getId}: {sorted.size} referenced project declarations"

end Grand.DependencyAudit
