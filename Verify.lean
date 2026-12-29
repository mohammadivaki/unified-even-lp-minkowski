import UnifiedFlow

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `UnifiedFlow` and `Vendor`, including
private declarations.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "UnifiedFlow.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `UnifiedFlow
  for path in (← System.FilePath.walkDir "UnifiedFlow") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  for path in (← System.FilePath.walkDir "Vendor") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components.tail
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  [`UnifiedFlow, `CurvatureImageIterations, `ExtraTauCeti, `ExtraPaperLib].any (·.isPrefixOf m)

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    isProjectModule m || (`RadiiFlow).isPrefixOf m

/- Follow constants occurring in proof terms, including private results. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

private def proofPaths : List (Name × List Name) :=
  let steps := [
    `UnifiedFlow.existence,
    `UnifiedFlow.restart,
    `UnifiedFlow.support_bounds,
    `UnifiedFlow.centered_preserved,
    `UnifiedFlow.finite_density,
    `UnifiedFlow.lemma_6,
    `UnifiedFlow.Polar.lemma_7,
    `UnifiedFlow.Polar.Family.lemma_11,
    `UnifiedFlow.Polar.Comparison.integrated,
    `UnifiedFlow.Polar.Comparison.inverse_deriv,
    `UnifiedFlow.Started.short_solutions,
    `UnifiedFlow.WindowEstimate.covers,
    `UnifiedFlow.WindowEstimate.slice_family,
    `UnifiedFlow.Started.density_upper,
    `UnifiedFlow.GRW.normalized,
    `UnifiedFlow.GRW.corollary_14,
    `UnifiedFlow.GRW.lemma_12,
    `UnifiedFlow.GRW.lemma_13,
    `UnifiedFlow.GRW.A4,
    `UnifiedFlow.GRW.A5,
    `UnifiedFlow.GRW.A6,
    `UnifiedFlow.GRW.at_maximum,
    `UnifiedFlow.proposition_9,
    `UnifiedFlow.proposition_9_maximal,
    `UnifiedFlow.Path.section_4_1,
    `UnifiedFlow.Path.estimate_4_1,
    `UnifiedFlow.Path.blaschke,
    `UnifiedFlow.Path.limit_along,
    `UnifiedFlow.Hausdorff.stationary,
    `UnifiedFlow.Hausdorff.c1_of_hausdorff,
    `UnifiedFlow.subsequence,
    `UnifiedFlow.smooth_limit,
    `RadiiFlow.Local.Solves.solve,
    `RadiiFlow.Local.Evolution.joint_smooth,
    `RadiiFlow.Regularity.parabolic_estimate,
    `RadiiFlow.Regularity.spatial_holder,
    `RadiiFlow.Regularity.all_orders,
    `RadiiFlow.Motion.reparametrize,
    `RadiiFlow.Motion.Solves.unique]
  let geometric := [
    `UnifiedFlow.start, `UnifiedFlow.start_motion, `UnifiedFlow.support_bounds,
    `UnifiedFlow.section_4_1_c1, `UnifiedFlow.WeakCluster.convergence,
    `UnifiedFlow.WeakCluster.identify, `UnifiedFlow.WeakCluster.select, `UnifiedFlow.normalized_bounds,
    `UnifiedFlow.WeakEntropy.near_sequence, `UnifiedFlow.WeakEntropy.same_limit,
    `UnifiedFlow.WeakEntropy.residual_sq, `UnifiedFlow.WeakMeasure.select,
    `UnifiedFlow.WeakMeasure.identify, `UnifiedFlow.WeakMeasure.integral_limit, `UnifiedFlow.WeakMeasure.moment_limit,
    `UnifiedFlow.WeakRegularity.regular, `UnifiedFlow.WeakRegularity.mongeAmpere_weighted,
    `UnifiedFlow.WeakRegularity.local_gnomonic, `UnifiedFlow.WeakRegularity.smooth_gnomonic,
    `PaperLib.MongeAmpere.contDiffOn_two_holder_of_c11_mongeAmpere,
    `CurvatureImageIterations.contDiffOn_infty_of_mongeAmpere_rpow,
    `UnifiedFlow.WeakMeasure.soliton, `RadiiFlow.Entropy.soliton_unique,
    `UnifiedFlow.WeakRescale.transfer, `UnifiedFlow.Hausdorff.c1_of_hausdorff,
    `UnifiedFlow.WeakRescale.radial_convergence, `UnifiedFlow.WeakRescale.radial_C1]
  let upgrade := [`UnifiedFlow.Solution.upgrade, `UnifiedFlow.Path.upgrade,
    `UnifiedFlow.global_bounds, `UnifiedFlow.Started.density_upper,
    `UnifiedFlow.smooth_limit, `UnifiedFlow.Path.limit]
  [(`UnifiedFlow.theorem_1_c1, [`UnifiedFlow.parity] ++ geometric),
   (`UnifiedFlow.theorem_3_c1, [`RadiiFlow.Entropy.constant_soliton] ++ geometric),
   (`UnifiedFlow.theorem_1_smooth, [`UnifiedFlow.theorem_1_c1] ++ upgrade),
   (`UnifiedFlow.theorem_3_smooth, [`UnifiedFlow.theorem_3_c1] ++ upgrade),
   (`UnifiedFlow.theorem_1, [`UnifiedFlow.theorem_1_smooth, `UnifiedFlow.parity, `UnifiedFlow.unique_one,
      `RadiiFlow.Entropy.unique_on_closure] ++ steps),
   (`UnifiedFlow.theorem_2, [`UnifiedFlow.centered_iff] ++ steps),
   (`UnifiedFlow.theorem_3, [`UnifiedFlow.theorem_3_smooth, `UnifiedFlow.Rigidity.soliton_constant,
      `UnifiedFlow.Rigidity.soliton_unique] ++ steps),
   (`UnifiedFlow.corollary_4, [`UnifiedFlow.theorem_1, `UnifiedFlow.dilate_limit,
      `UnifiedFlow.lambda_eq, `UnifiedFlow.soliton_integral]),
   (`UnifiedFlow.Path.lemma_8, [`UnifiedFlow.lemma_8, `UnifiedFlow.lemma_6,
      `UnifiedFlow.Polar.lemma_7_closed, `UnifiedFlow.GRW.closed, `UnifiedFlow.GRW.at_maximum]),
   (`UnifiedFlow.proposition_9_maximal, [`UnifiedFlow.inner_ball, `UnifiedFlow.outer_ball,
      `UnifiedFlow.Nonextendible.continuation, `UnifiedFlow.finite_density,
      `UnifiedFlow.GRW.normalized, `RadiiFlow.Regularity.all_orders]),
   (`UnifiedFlow.Path.volume_normalized_equation, [`UnifiedFlow.Path.volumeTime_eq,
      `UnifiedFlow.tilted_derivative, `UnifiedFlow.Path.volume_multiplier_bound]),
   (`UnifiedFlow.theorem_2_translation, [`UnifiedFlow.Center.exists_center,
      `UnifiedFlow.Center.minimum_lower])]

run_cmd do
  let env ← getEnv
  for (result, steps) in proofPaths do
    let some thm := env.find? result | throwError "Missing result {result}"
    unless thm.isTheorem do throwError "Expected theorem {result}"
    let used := proofTerms env result
    if result == `UnifiedFlow.theorem_1_c1 || result == `UnifiedFlow.theorem_3_c1 then
      for step in [`UnifiedFlow.global_bounds, `UnifiedFlow.Started.density_upper,
          `UnifiedFlow.existence, `UnifiedFlow.Path.section_4_1, `UnifiedFlow.Path.limit_along,
          `UnifiedFlow.Path.upgrade, `UnifiedFlow.Solution.upgrade, `UnifiedFlow.Path.limit,
          `UnifiedFlow.subsequence, `UnifiedFlow.smooth_limit,
          `RadiiFlow.Orbit.Evolution.smooth_convergence] do
        if used.contains step then throwError "C¹ proof {result} uses {step}"
      logInfo m!"Checked independence of {result} from the higher order convergence proof."
    for step in steps do
      unless used.contains step do throwError "{result} no longer uses {step}"
    logInfo m!"Checked {steps.length} proof dependencies for {result}."
