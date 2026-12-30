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
    `UnifiedFlow.Started.normalized_density,
    `UnifiedFlow.global_bounds_of_le, `UnifiedFlow.Ivaki.lemma_9_2,
    `UnifiedFlow.Ivaki.lemma_9_2_barrier, `UnifiedFlow.Ivaki.first_contact,
    `UnifiedFlow.Ivaki.density_of_trace,
    `UnifiedFlow.GRW.normalized,
    `UnifiedFlow.GRW.corollary_14,
    `UnifiedFlow.GRW.lemma_12,
    `UnifiedFlow.GRW.lemma_13,
    `UnifiedFlow.GRW.A4,
    `UnifiedFlow.GRW.A5,
    `UnifiedFlow.GRW.A6,
    `UnifiedFlow.GRW.at_maximum,
    `UnifiedFlow.proposition_9_maximal,
    `UnifiedFlow.Hausdorff.c1_of_hausdorff,
    `UnifiedFlow.smooth_limit,
    `RadiiFlow.Local.Solves.solve,
    `RadiiFlow.Local.Evolution.joint_smooth,
    `RadiiFlow.Regularity.parabolic_estimate,
    `RadiiFlow.Regularity.spatial_holder,
    `RadiiFlow.Regularity.all_orders,
    `RadiiFlow.Motion.reparametrize,
    `RadiiFlow.Motion.Solves.unique]
  let atOne := [
    `UnifiedFlow.proposition_9, `UnifiedFlow.Path.section_4_1,
    `UnifiedFlow.Path.estimate_4_1, `UnifiedFlow.Path.blaschke,
    `UnifiedFlow.Path.limit_along, `UnifiedFlow.Hausdorff.stationary,
    `UnifiedFlow.subsequence, `UnifiedFlow.parity, `UnifiedFlow.unique_one,
    `RadiiFlow.Entropy.unique_on_closure] ++ steps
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
  let image := [
    `UnifiedFlow.start, `UnifiedFlow.start_motion, `UnifiedFlow.support_bounds,
    `UnifiedFlow.Image.initial_centered, `UnifiedFlow.centered_preserved,
    `UnifiedFlow.WeakCluster.select, `UnifiedFlow.normalized_bounds,
    `UnifiedFlow.Image.identify, `UnifiedFlow.Image.section_8_1,
    `UnifiedFlow.Image.family, `UnifiedFlow.Image.exists_image,
    `UnifiedFlow.Image.exists_body, `UnifiedFlow.Image.minkowski_existence,
    `UnifiedFlow.Image.IsImage.reversed, `UnifiedFlow.Image.IsImage.compare,
    `UnifiedFlow.Image.IsImage.fixed_of_mix, `UnifiedFlow.Image.IsImage.fixed_of_volume,
    `UnifiedFlow.Image.translate_of_eq, `UnifiedFlow.Image.center_translate,
    `UnifiedFlow.Image.unique, `UnifiedFlow.Image.precompact, `UnifiedFlow.Image.theorem_7_6,
    `UnifiedFlow.Image.variation, `UnifiedFlow.Image.image_deriv,
    `UnifiedFlow.Image.Family.lemma_5_2, `UnifiedFlow.Image.Family.lemma_5_3,
    `UnifiedFlow.Image.eq_5_1, `UnifiedFlow.Image.eq_7_1, `UnifiedFlow.Image.lemma_7_8,
    `UnifiedFlow.Image.Family.first_fixed, `UnifiedFlow.Image.Family.identities,
    `UnifiedFlow.Image.eq_8_1, `UnifiedFlow.Image.eq_8_2, `UnifiedFlow.Image.rescaled_fixed,
    `UnifiedFlow.WeakRegularity.regular, `UnifiedFlow.WeakRegularity.mongeAmpere_weighted,
    `UnifiedFlow.WeakMeasure.soliton, `UnifiedFlow.Hausdorff.c1_of_hausdorff,
    `UnifiedFlow.WeakRescale.radial_C1]
  let whole := [
    `UnifiedFlow.Image.section_4_1_c1, `UnifiedFlow.WeakCluster.convergence_of_identification,
    `RadiiFlow.Entropy.soliton_unique, `UnifiedFlow.WeakRescale.transfer,
    `UnifiedFlow.WeakRescale.radial_convergence] ++ image
  let compactness := [`UnifiedFlow.Solution.estimates, `UnifiedFlow.Path.upgrade_along,
    `UnifiedFlow.global_bounds, `UnifiedFlow.Started.normalized_density, `UnifiedFlow.Path.limit,
    `UnifiedFlow.Started.volume_curvatures, `UnifiedFlow.Started.volume_clock,
    `UnifiedFlow.Started.volume_motion, `UnifiedFlow.tilted_derivative_of_pos,
    `UnifiedFlow.uniform_multiplier_bound, `UnifiedFlow.GRW.volume, `UnifiedFlow.GRW.uniform]
  let upgrade := [`UnifiedFlow.Solution.upgrade, `UnifiedFlow.Solution.upgrade_of_c1,
    `UnifiedFlow.Path.upgrade, `UnifiedFlow.smooth_limit] ++ compactness
  let selected := [`UnifiedFlow.Image.section_8_1_c1, `UnifiedFlow.Image.from_physical_times]
    ++ compactness ++ image ++ steps
  let round := [`UnifiedFlow.Rigidity.soliton_constant, `UnifiedFlow.Rigidity.soliton_unique,
    `UnifiedFlow.WeakCluster.convergence_of_unique, `UnifiedFlow.WeakRescale.transfer,
    `UnifiedFlow.WeakRescale.radial_convergence, `UnifiedFlow.unit_of_constant] ++ image
  [(`UnifiedFlow.Image.lemma_7_7, [`UnifiedFlow.Image.log_moment_eq, `UnifiedFlow.Started.growth_lower,
      `UnifiedFlow.WeakRescale.end_time]),
   (`UnifiedFlow.Image.physical_7_1, [`UnifiedFlow.Image.derivative_log_moment,
      `UnifiedFlow.Image.Family.derivative, `UnifiedFlow.Image.eq_5_1]),
   (`UnifiedFlow.Image.section_8_1_c1, [`UnifiedFlow.Image.from_physical_times] ++ image),
   (`UnifiedFlow.Image.theorem_A1_c1, [`UnifiedFlow.Image.planar_constant,
      `UnifiedFlow.Rigidity.BCD.bcd_ball_uniqueness_unit_two, `UnifiedFlow.WeakCluster.convergence_of_unique,
      `UnifiedFlow.WeakRescale.transfer] ++ image),
   (`UnifiedFlow.Image.theorem_A2_subsequence, [`UnifiedFlow.Image.section_8_1_c1] ++ image),
   (`UnifiedFlow.Image.theorem_A3_subsequence, [`UnifiedFlow.Image.section_8_1_c1] ++ image),
   (`UnifiedFlow.Image.theorem_1_c1, [`UnifiedFlow.parity] ++ whole),
   (`UnifiedFlow.Image.theorem_3_c1, [`RadiiFlow.Entropy.constant_soliton] ++ whole),
   (`UnifiedFlow.Image.theorem_3_below_one_c1, round),
   (`UnifiedFlow.Image.section_4_2_subsequence, selected),
   (`UnifiedFlow.Image.theorem_1_smooth, [`UnifiedFlow.Image.theorem_1_c1] ++ upgrade),
   (`UnifiedFlow.Image.theorem_3_smooth, [`UnifiedFlow.Image.theorem_3_c1] ++ upgrade),
   (`UnifiedFlow.theorem_1_c1, [`UnifiedFlow.parity] ++ geometric),
   (`UnifiedFlow.theorem_3_c1, [`RadiiFlow.Entropy.constant_soliton] ++ geometric),
   (`UnifiedFlow.theorem_1_smooth, [`UnifiedFlow.theorem_1_c1] ++ upgrade),
   (`UnifiedFlow.theorem_3_smooth, [`UnifiedFlow.theorem_3_c1] ++ upgrade),
   (`UnifiedFlow.Solution.full_after_selection, [`UnifiedFlow.Hausdorff.uniform_of_smooth,
      `UnifiedFlow.Solution.estimates, `UnifiedFlow.Path.upgrade_along]),
   (`UnifiedFlow.theorem_1_at_one, atOne),
   (`UnifiedFlow.theorem_1, [`UnifiedFlow.Image.theorem_1_smooth, `UnifiedFlow.theorem_1_at_one,
      `UnifiedFlow.Image.section_4_2_subsequence, `UnifiedFlow.Image.theorem_1_c1,
      `UnifiedFlow.Solution.full_after_selection]
      ++ selected ++ atOne ++ upgrade),
   (`UnifiedFlow.theorem_2, [`UnifiedFlow.centered_iff, `UnifiedFlow.Image.section_4_2_subsequence]
      ++ selected),
   (`UnifiedFlow.theorem_3, [`UnifiedFlow.Image.theorem_3_smooth, `UnifiedFlow.Image.theorem_3_c1,
      `UnifiedFlow.Image.theorem_3_below_one_c1, `UnifiedFlow.proposition_9,
      `UnifiedFlow.Image.section_4_2_subsequence, `UnifiedFlow.Solution.full_after_selection]
      ++ round ++ selected ++ upgrade),
   (`UnifiedFlow.corollary_4, [`UnifiedFlow.theorem_1, `UnifiedFlow.dilate_limit,
      `UnifiedFlow.lambda_eq, `UnifiedFlow.soliton_integral, `UnifiedFlow.theorem_1_at_one,
      `UnifiedFlow.Image.section_4_2_subsequence, `UnifiedFlow.Image.theorem_1_c1,
      `UnifiedFlow.Image.section_8_1, `UnifiedFlow.Solution.full_after_selection]),
   (`UnifiedFlow.Path.lemma_8, [`UnifiedFlow.lemma_8, `UnifiedFlow.lemma_6,
      `UnifiedFlow.Polar.lemma_7_closed, `UnifiedFlow.GRW.closed, `UnifiedFlow.GRW.at_maximum]),
   (`UnifiedFlow.proposition_9_maximal, [`UnifiedFlow.inner_ball, `UnifiedFlow.outer_ball,
      `UnifiedFlow.Nonextendible.continuation, `UnifiedFlow.finite_density,
      `UnifiedFlow.GRW.normalized, `RadiiFlow.Regularity.all_orders]),
   (`UnifiedFlow.global_bounds, [`UnifiedFlow.global_bounds_of_le,
      `RadiiFlow.Estimates.lemma_2_9_full, `UnifiedFlow.Started.volume_curvatures]),
   (`UnifiedFlow.global_bounds_of_le, [`UnifiedFlow.Ivaki.lemma_9_2,
      `UnifiedFlow.Ivaki.lemma_9_2_barrier, `UnifiedFlow.Ivaki.first_contact,
      `UnifiedFlow.Ivaki.density_of_trace, `UnifiedFlow.Started.normalized_density,
      `UnifiedFlow.Started.volume_curvatures, `UnifiedFlow.Started.volume_motion,
      `UnifiedFlow.Started.volume_clock, `UnifiedFlow.tilted_derivative_of_pos,
      `UnifiedFlow.uniform_multiplier_bound, `UnifiedFlow.GRW.volume, `UnifiedFlow.GRW.at_maximum]),
   (`UnifiedFlow.Path.volume_normalized_equation, [`UnifiedFlow.Path.volumeTime_eq,
      `UnifiedFlow.tilted_derivative, `UnifiedFlow.Path.volume_multiplier_bound]),
   (`UnifiedFlow.theorem_2_translation, [`UnifiedFlow.Center.exists_center,
      `UnifiedFlow.Center.minimum_lower])]

run_cmd do
  let env ← getEnv
  for (result, required) in proofPaths do
    let steps := required.eraseDups
    let some thm := env.find? result | throwError "Missing result {result}"
    unless thm.isTheorem do throwError "Expected theorem {result}"
    let used := proofTerms env result
    let viaImage := [`UnifiedFlow.Image.theorem_3_below_one_c1, `UnifiedFlow.Image.section_8_1_c1, `UnifiedFlow.Image.theorem_1_c1,
      `UnifiedFlow.Image.theorem_3_c1, `UnifiedFlow.Image.theorem_A1_c1,
      `UnifiedFlow.Image.theorem_A2_subsequence, `UnifiedFlow.Image.theorem_A3_subsequence].contains result
    let direct := [`UnifiedFlow.theorem_1_c1, `UnifiedFlow.theorem_3_c1].contains result
    let main := [`UnifiedFlow.theorem_1, `UnifiedFlow.theorem_2, `UnifiedFlow.theorem_3,
      `UnifiedFlow.corollary_4, `UnifiedFlow.Image.section_4_2_subsequence].contains result
    if main || viaImage then
      for step in [`UnifiedFlow.WeakCluster.identify, `UnifiedFlow.WeakEntropy.near_sequence,
          `UnifiedFlow.WeakEntropy.residual_sq, `UnifiedFlow.WeakEntropy.same_limit,
          `UnifiedFlow.WeakMeasure.select, `UnifiedFlow.WeakMeasure.identify] do
        if used.contains step then throwError "Curvature image proof {result} uses {step}"
    if (direct || result == `UnifiedFlow.theorem_1_at_one) && used.contains `UnifiedFlow.Image.identify then
      throwError "{result} uses curvature image identification"
    if main then
      -- Exclude the previously formalized p > n+1 branches and the p = 1 endpoint.
      -- The remaining proofs must independently reach §8.1 and the smooth estimates.
      let excluded := ((({} : NameSet).insert `UnifiedFlow.Image.theorem_1_smooth).insert
        `UnifiedFlow.Image.theorem_3_smooth).insert `UnifiedFlow.theorem_1_at_one
      let lower := proofTerms env result excluded
      for step in [`UnifiedFlow.Path.section_4_1, `UnifiedFlow.Path.limit_along,
          `UnifiedFlow.round, `UnifiedFlow.choice_of_limit, `UnifiedFlow.subsequence] do
        if lower.contains step then throwError "{result} uses {step} outside p = 1"
      let branches := if result == `UnifiedFlow.theorem_3 then
          [`UnifiedFlow.Image.theorem_3_below_one_c1, `UnifiedFlow.Image.theorem_3_c1,
           `UnifiedFlow.Image.section_4_2_subsequence, `UnifiedFlow.Solution.full_after_selection]
        else if result == `UnifiedFlow.theorem_1 || result == `UnifiedFlow.corollary_4 then
          [`UnifiedFlow.Image.section_4_2_subsequence, `UnifiedFlow.Image.theorem_1_c1,
           `UnifiedFlow.Solution.full_after_selection]
        else [`UnifiedFlow.Image.section_8_1_c1]
      for step in branches ++ [`UnifiedFlow.Image.section_8_1, `UnifiedFlow.WeakRegularity.regular,
          `UnifiedFlow.Hausdorff.c1_of_hausdorff, `UnifiedFlow.Path.upgrade_along] do
        unless lower.contains step do throwError "{result} omits {step} for p ≤ n+1, p ≠ 1"
      logInfo m!"Checked the curvature image argument for p ≤ n+1, p ≠ 1 in {result}."
    if result == `UnifiedFlow.global_bounds_of_le && used.contains `RadiiFlow.Estimates.lemma_2_9_full then
      throwError "Upper curvature bound for p ≤ n+1 bypasses Lemma 9.2"
    if result == `UnifiedFlow.global_bounds || result == `UnifiedFlow.global_bounds_of_le then
      for step in [`UnifiedFlow.GRW.normalized, `UnifiedFlow.radii_bounds,
          `UnifiedFlow.Path.volume_normalized_equation, `UnifiedFlow.existence] do
        if used.contains step then throwError "Volume-normalized estimate uses {step}"
    if viaImage || direct then
      for step in [`UnifiedFlow.global_bounds, `UnifiedFlow.Started.density_upper,
          `UnifiedFlow.Started.normalized_density, `UnifiedFlow.Started.volume_curvatures,
          `UnifiedFlow.existence, `UnifiedFlow.Path.section_4_1, `UnifiedFlow.Path.limit_along,
          `UnifiedFlow.Path.upgrade_along, `UnifiedFlow.Solution.estimates,
          `UnifiedFlow.Path.upgrade, `UnifiedFlow.Solution.upgrade_of_c1, `UnifiedFlow.Solution.upgrade,
          `UnifiedFlow.Path.limit,
          `UnifiedFlow.subsequence, `UnifiedFlow.smooth_limit,
          `RadiiFlow.Orbit.Evolution.smooth_convergence] do
        if used.contains step then throwError "C¹ proof {result} uses {step}"
      logInfo m!"Checked independence of {result} from the higher order convergence proof."
    for step in steps do
      unless used.contains step do throwError "{result} no longer uses {step}"
    logInfo m!"Checked {steps.length} proof dependencies for {result}."
