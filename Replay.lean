import Lean.Replay

/-!
Run `lake env lean --run Replay.lean` after the build.
Replay the project's declarations in the kernel over the external imports.
Verify.lean checks the axiom dependencies and the compiler-generated implementations.
-/
open Lean

private def isProjectModule (m : Name) : Bool :=
  [`UnifiedFlow, `CurvatureImageIterations, `ExtraTauCeti, `ExtraPaperLib].any (·.isPrefixOf m)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut modules := #[`UnifiedFlow]
  for file in ← System.FilePath.walkDir "UnifiedFlow" do
    if file.extension == some "lean" then
      modules := modules.push (String.intercalate "." (file.withExtension "").components).toName
  for file in ← System.FilePath.walkDir "Vendor" do
    if file.extension == some "lean" then
      modules := modules.push (String.intercalate "." (file.withExtension "").components.tail).toName
  let mut external : NameSet := {}
  let mut defs : Std.HashMap Name ConstantInfo := {}
  let mut implementations : Nat := 0
  let mut repeated : Nat := 0
  for mod in modules do
    let path ← findOLean mod
    -- Public interfaces keep proofs opaque. Replay the full declarations.
    let parts ← readModuleDataParts #[path, path.withExtension "olean.server", path.withExtension "olean.private"]
    let some (data, _) := parts[2]? | throw <| IO.userError s!"Cannot load {mod}"
    for dep in data.imports do
      unless isProjectModule dep.module do
        external := external.insert dep.module
    for ci in data.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {ci.name}"
      if let some prev := defs[ci.name]? then
        unless prev == ci do throw <| IO.userError s!"Different declarations for {ci.name}"
        repeated := repeated + 1
        continue
      if ci.isUnsafe || ci.isPartial then implementations := implementations + 1
      defs := defs.insert ci.name ci
  IO.println s!"Found {repeated} repeated entries with identical declarations."
  let imports := external.toList.toArray.map fun n => ({ module := n } : Import)
  let env ← importModules imports {}
  for mod in env.header.moduleNames do
    if isProjectModule mod then throw <| IO.userError s!"Circular import {mod}"
  -- Tactics can generate the same congruence lemma in independent modules.
  for (n, ci) in defs do
    if let some prev := env.find? n then
      unless prev == ci do throw <| IO.userError s!"Different external declaration {n}"
      IO.println s!"Identical declaration in the imports: {n}"
      defs := defs.erase n
  IO.println s!"Replaying {modules.size} modules over {imports.size} direct external imports."
  let checked ← env.toKernelEnv.replay defs
  for (n, ci) in defs do
    unless ci.isUnsafe || ci.isPartial do
      if (checked.find? n).isNone then throw <| IO.userError s!"Missing {n} after replay"
  IO.println s!"Kernel replay passed for {defs.size - implementations} declarations."
  IO.println s!"Lean omitted {implementations} runtime implementations."
