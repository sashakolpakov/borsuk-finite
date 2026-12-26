import FiniteBorsuk

#print Finite44.Counterexample
#check Finite44.reduction_of_approximation
#print axioms Finite44.cap_lt
#print axioms Finite44.point_dist_sq
#print axioms Finite44.reduction_nat
#print axioms Finite44.reduction
#print axioms Finite44.reduction_of_approximation

#print Finite44.Quaternionic.Counterexample
#check Finite44.Quaternionic.reduction_of_approximation
#print axioms Finite44.Quaternionic.cap_lt
#print axioms Finite44.Quaternionic.dim_le
#print axioms Finite44.Quaternionic.point_dist_sq
#print axioms Finite44.Quaternionic.reduction_nat
#print axioms Finite44.Quaternionic.reduction
#print axioms Finite44.Quaternionic.reduction_of_approximation

open FiniteBorsuk

#print Augment.Obstruction
#check finite_dim_44
#print axioms finite_dim_44
#check finite_borsuk
#print axioms finite_borsuk
#print axioms Augment.augment
#print axioms Torus.count
#print axioms Transfer.pair_selected
#print axioms Transfer.density_integral
#print axioms Transfer.ArcData.estimates
#print axioms GroupSlices.Mark.zero_on_slices_of_cutoff
#print axioms Sampling.minor_arc_normalized
#print axioms Sampling.minor_arc_frozen
#print axioms Transfer.two_limits
#print axioms Transfer.finite_bound
#print axioms Transfer.Inputs.proportion
#check Transfer.real_augmented_from_estimates
#check Transfer.quaternionic_augmented_from_estimates
#print axioms Transfer.real_augmented_from_estimates
#print axioms Transfer.quaternionic_augmented_from_estimates

#print axioms ShadowVerification.DoubleCap.double_cap_bound
#print axioms RealCap.strict
#print axioms RealCap.radial_bound
#print axioms RealTransfer.exists_system
#print axioms RealTransfer.System.neighborhood_mass
#print axioms RealTransfer.System.Mark.zero_on_slices
#print axioms RealTransfer.System.Mark.character_sum
#print axioms RealTransfer.System.Inversion.bound
#print axioms RealTransfer.System.spectral_sum
#print axioms RealTransfer.Arc.dissection_prod
#print axioms RealTransfer.Arc.boxSum_bound
#print axioms RealTransfer.System.center_den
#print axioms RealTransfer.System.integral_argument
#print axioms RealTransfer.System.arcBound_integrable
#print axioms RealTransfer.System.Boxes.build
#print axioms RealTransfer.bilinear_plancherel_normalized
#print axioms RealTransfer.System.lattice_card
#print axioms RealTransfer.System.boxes
#print axioms RealTransfer.System.kernel_entries
#print axioms RealTransfer.System.tendsto_of_digit_limits
#print axioms RealTransfer.System.congruence_limit
#print axioms RealTransfer.System.radii_ac
#print RealTransfer.System.Riemann
#print RealTransfer.System.Major
#print RealTransfer.System.Formula
#print axioms RealTransfer.System.mesh_limit
#print axioms RealTransfer.System.polar_shell
#print axioms RealTransfer.System.lift_average
#print axioms RealTransfer.System.riemann_proved
#print axioms RealTransfer.System.annihilator_mass
#print axioms RealTransfer.System.arithmetic_decay_shift
#print axioms RealTransfer.System.real_decay
#print axioms RealTransfer.System.mixedBound_integrable
#print axioms RealTransfer.System.major_proved
#print axioms RealTransfer.System.lat_law
#print axioms RealTransfer.System.angularAverage_continuous
#print axioms RealTransfer.System.angular_oscillation
#print axioms RealTransfer.System.radial_inversion
#print axioms RealTransfer.System.moment_formula
#print axioms RealTransfer.System.formula_from_moments
#check RealTransfer.System.real_nine
#print axioms RealTransfer.System.real_nine
#print axioms RealTransfer.System.real_from_formula
#print axioms RealTransfer.System.real_from_inversion

#print axioms quaternionicCap
#print axioms Hurwitz.dirichlet
#print axioms Hurwitz.order_bound
#print axioms Hurwitz.Chart.local_input_ge_five
#print axioms Hurwitz.Chart.density_bound
#print axioms Hurwitz.Family.summable_major
#print axioms Hurwitz.both_integrable
#print axioms Hurwitz.asymmetric_operator_bound
#print axioms Hurwitz.Family.finite_bound
#check Hurwitz.quaternionic_from_slices
#print axioms Hurwitz.quaternionic_from_slices

#print axioms MatrixChart.Coord.firstOrder_surjective
#print axioms MatrixModel.determinant_lower
#print axioms MatrixModel.residue_operator_bound
#print axioms Transfer.weighted_proportion
#print axioms MatrixModel.mass_sq_le_exp
#check MatrixModel.stage_from_slices
#print axioms MatrixModel.stage_from_slices
#print axioms MatrixModel.stage_from_estimates
#print MatrixModel.Stage
#check MatrixModel.asymptotic
#print axioms MatrixModel.asymptotic

/- A successful audit says which axioms the checked proofs depend on.
   A hypothesis of a conditional theorem is not an axiom. -/
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let mut total : Nat := 0
  let mut lib : Nat := 0
  for (n, info) in env.constants do
    unless info.isTheorem || info.isAxiom do continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := modules[idx.toNat]!
    let vendor := Name.isPrefixOf `LeanShadow mod
    unless vendor || Name.isPrefixOf `FiniteBorsuk mod ||
      mod == `Reduction || mod == `Quaternionic do continue
    for ax in ← Lean.collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{n} uses unexpected axiom {ax}"
    if vendor then lib := lib + 1 else total := total + 1
  unless total > 0 && lib > 0 do throwError "Missing declarations"
  logInfo m!"Axiom audit passed for {total} project and {lib} LeanShadow theorem declarations."
