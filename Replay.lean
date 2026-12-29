import Lean.Replay
import Lean.Util.Sorry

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
  unless ← System.FilePath.pathExists "UnifiedFlow.lean" do
    throw <| IO.userError "Run Replay.lean in the project directory."
  let mut modules := #[`UnifiedFlow]
  for file in ← System.FilePath.walkDir "UnifiedFlow" do
    if file.extension == some "lean" then
      modules := modules.push (String.intercalate "." (file.withExtension "").components).toName
  for file in ← System.FilePath.walkDir "Vendor" do
    if file.extension == some "lean" then
      modules := modules.push (String.intercalate "." (file.withExtension "").components.tail).toName
  if modules.isEmpty then throw <| IO.userError "No project sources found"
  let mut sources : NameSet := {}
  for mod in modules do
    if sources.contains mod then throw <| IO.userError s!"Duplicate module {mod}"
    sources := sources.insert mod
  let mut external : NameSet := {}
  let mut defs : Std.HashMap Name ConstantInfo := {}
  let mut implementations : Nat := 0
  let mut repeated : Nat := 0
  for mod in modules do
    let file ← findOLean mod
    -- In module mode, the proof terms are in the private part.
    let privateFile := OLeanLevel.private.adjustFileName file
    let files := if ← privateFile.pathExists then
      #[file, OLeanLevel.server.adjustFileName file, privateFile]
    else #[file]
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw <| IO.userError s!"Cannot load {mod}"
    for dep in data.imports do
      if isProjectModule dep.module then
        unless sources.contains dep.module do
          throw <| IO.userError s!"Missing project source for {dep.module}"
      else
        external := external.insert dep.module
    for ci in data.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {ci.name}"
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throw <| IO.userError s!"Incomplete declaration {ci.name}"
      if let some prev := defs[ci.name]? then
        unless prev == ci do throw <| IO.userError s!"Different declarations for {ci.name}"
        repeated := repeated + 1
        continue
      defs := defs.insert ci.name ci
  IO.println s!"Found {repeated} repeated entries with identical declarations."
  let imports := external.toList.toArray.map fun n => ({ module := n } : Import)
  let env ← importModules imports {}
  for mod in env.header.moduleNames do
    if isProjectModule mod then throw <| IO.userError s!"Circular import {mod}"
  -- Separate modules may request the same automatically generated equation lemma.
  let mut shared : Nat := 0
  for (n, ci) in defs do
    if let some prev := env.find? n then
      unless prev == ci do throw <| IO.userError s!"Inconsistent imported declaration {n}"
      IO.println s!"Identical declaration in the imports: {n}"
      defs := defs.erase n
      shared := shared + 1
  IO.println s!"Declarations identical to external imports: {shared}."
  IO.println s!"Replaying {modules.size} modules over {imports.size} direct external imports."
  if defs.isEmpty then throw <| IO.userError "No project declarations to replay"
  let checked ← env.toKernelEnv.replay defs
  for (n, ci) in defs do
    if ci.isUnsafe || ci.isPartial then
      implementations := implementations + 1
    else
      if (checked.find? n).isNone then throw <| IO.userError s!"Missing {n} after replay"
  IO.println s!"Kernel replay passed for {defs.size - implementations} declarations."
  IO.println s!"Lean omitted {implementations} runtime implementations."
