import GaussFlow

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `GaussFlow`, including
private declarations.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "GaussFlow.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `GaussFlow
  for path in (← System.FilePath.walkDir "GaussFlow") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  for path in (← System.FilePath.walkDir "Vendor") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components.tail
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`GaussFlow).isPrefixOf m || (`GaussVendor).isPrefixOf m || (`LpStability).isPrefixOf m ||
  (`GaussPaper).isPrefixOf m || (`GaussTau).isPrefixOf m || (`Papers.arxiv_2408_06172).isPrefixOf m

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
    isProjectModule m || (`UnifiedFlow).isPrefixOf m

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

private def routes : List (Name × List Name) := [
  (`GaussFlow.theorem_A1, [`UnifiedFlow.Image.theorem_A1_c1, `GaussFlow.Planar.regular]),
  (`GaussFlow.theorem_A2_full, [`GaussFlow.theorem_A2, `GaussFlow.Planar.subsequence,
    `UnifiedFlow.Image.section_8_1_c1, `UnifiedFlow.Image.section_8_1,
    `UnifiedFlow.Image.eq_8_2, `GaussFlow.Shooting.inequality]),
  (`GaussFlow.theorem_A3_full, [`GaussFlow.theorem_A3, `GaussFlow.Planar.subsequence,
    `GaussFlow.Andrews.gradient, `GaussFlow.Shooting.inequality,
    `GaussFlow.Reduction.gradient, `GaussFlow.Andrews.residual_estimate]),
  (`GaussFlow.theorem_1_2, [`GaussFlow.Planar.regular, `GaussFlow.lemma_9_2_normalized,
    `UnifiedFlow.one_even]),
  (`GaussFlow.Planar.corollary_9_3, [`GaussFlow.Planar.density_lower,
    `GaussFlow.lemma_9_2_normalized]),
  (`GaussFlow.eq_8_2, [`UnifiedFlow.Image.section_8_1, `UnifiedFlow.Image.eq_8_2]),
  (`GaussFlow.Holder.support_iff_boundary, [`GaussFlow.Holder.RegularSupport.boundary,
    `GaussFlow.Holder.gauss_homeomorph, `GaussFlow.Holder.gradient_inverse,
    `GaussFlow.Holder.height_regular, `GaussFlow.Holder.RegularBoundary.support,
    `GaussFlow.Holder.GaussChart.holder, `GaussFlow.Holder.IsOuter.slope,
    `GaussFlow.Holder.inverse_holder, `GaussFlow.Holder.gradient_positive,
    `GaussFlow.Holder.patch_regular]),
  (`GaussFlow.Holder.fact_8_1, [`GaussFlow.Holder.fact_8_1_support,
    `GaussFlow.Holder.support_iff_boundary, `GaussFlow.Holder.«global»,
    `GaussFlow.Holder.approximation,
    `GaussFlow.Holder.schauder_taylor, `GaussFlow.Holder.regularity]),
  (`GaussFlow.Critical.invariants, [`GaussFlow.Critical.test_map,
    `GaussFlow.Affine.first_moment_covariant, `UnifiedFlow.Image.translate_of_eq]),
  (`GaussFlow.Critical.round_sequence, [`GaussFlow.Critical.first_fixed,
    `GaussFlow.Critical.round_frame]),
  (`GaussFlow.Harnack.higher, [`GaussFlow.Harnack.smoothing,
    `GaussFlow.Harnack.integrated]),
  (`GaussFlow.Dissipation.decay, [`LpStability.Spectral.coercivity,
    `LpStability.exists_ellipsoid, `GaussFlow.Dissipation.derivative_frame]),
  (`GaussFlow.Entropy.theorem_10_1, [`GaussFlow.Entropy.critical_B_smooth]),
  (`GaussFlow.Critical.pinching_stability, [`GaussFlow.Critical.equality_image,
    `GaussFlow.Critical.select, `GaussFlow.Critical.round_frame]),
  (`GaussFlow.Window.late_frames, [`GaussFlow.Critical.near_equality,
    `GaussFlow.Critical.pinching_stability]),
  (`GaussFlow.Window.pinched_intervals, [`GaussFlow.Window.late_frames,
    `GaussFlow.Window.interior_estimates, `GaussFlow.Harnack.integrated,
    `GaussFlow.Harnack.reaction, `GaussFlow.Window.recover]),
  (`GaussFlow.Window.round_smooth_of_pinching, [`GaussFlow.Window.pinched_intervals,
    `GaussFlow.Critical.compact_pinched, `GaussFlow.Contract.smooth_fixed_frame]),
  (`GaussFlow.theorem_1_1, [`GaussFlow.Window.page_2157,
    `GaussFlow.Window.round_smooth_of_pinching,
    `GaussFlow.Window.full, `GaussFlow.Dissipation.trap_of_round,
    `GaussFlow.Dissipation.decay, `GaussFlow.Critical.first_fixed]),
  (`GaussFlow.theorem_A1_endpoint, [`GaussFlow.theorem_1_1]),
  (`GaussFlow.theorem_1_3, [`GaussFlow.Critical.solution, `GaussFlow.Contract.transfer]),
  (`GaussFlow.theorem_1_1_direct, [`GaussFlow.Critical.solution_direct,
    `GaussFlow.Window.round_smooth, `GaussFlow.Critical.round_sequence]),
  (`GaussFlow.theorem_A1_endpoint_direct, [`GaussFlow.theorem_1_1_direct]),
  (`GaussFlow.theorem_1_3_direct, [`GaussFlow.Critical.solution_direct,
    `GaussFlow.Contract.transfer]),
  (`GaussFlow.Entropy.theorem_10_4, [`GaussFlow.Entropy.theorem_10_4_of_10_2])]

run_cmd do
  let env ← getEnv
  for (result, required) in routes do
    let some thm := env.find? result | throwError "Missing result {result}"
    unless thm.isTheorem do throwError "Expected theorem {result}"
    let used := proofTerms env result
    for step in required do
      unless used.contains step do logError m!"{result} does not use {step}"
      if used.contains step then logInfo m!"{result} uses {step}"

/- Check that the statements agree and that the proof of the smooth
subsequence on p. 2157 is independent of the alternative argument. -/
run_cmd do
  let env ← getEnv
  for (paper, direct) in [(`GaussFlow.theorem_1_1, `GaussFlow.theorem_1_1_direct),
      (`GaussFlow.theorem_1_3, `GaussFlow.theorem_1_3_direct),
      (`GaussFlow.theorem_A1_endpoint, `GaussFlow.theorem_A1_endpoint_direct)] do
    let some p := env.find? paper | throwError "Missing theorem {paper}"
    let some d := env.find? direct | throwError "Missing theorem {direct}"
    unless p.type == d.type do throwError "Different statements for {paper} and {direct}"
    let used := proofTerms env paper
    let other := proofTerms env direct
    for step in [`GaussFlow.Critical.near_equality, `GaussFlow.Critical.pinching_stability,
        `GaussFlow.Window.round_smooth_of_pinching, `GaussFlow.Window.page_2157] do
      unless used.contains step do throwError "{paper} does not use {step}"
      if other.contains step then throwError "{direct} uses {step}"
    for step in [`GaussFlow.Critical.round_sequence, `GaussFlow.Window.round_smooth] do
      if used.contains step then throwError "{paper} uses {step}"
      unless other.contains step do throwError "{direct} does not use {step}"
    logInfo m!"Same statement and separate subsequence proofs for {paper} and {direct}."
