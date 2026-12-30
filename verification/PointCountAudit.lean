import PointCount
import Lean

/-! Check the current quantitative results independently of the original Mathlib library. -/

#print PointCount.HeightEdges
#print PointCount.EdgeEstimate
#check PointCount.Paper.size
#check PointCount.Paper.mem_iff_chart
#check PointCount.Paper.prefix_collision
#check PointCount.Paper.prefix_lifts
#check PointCount.Paper.sieve_prefix
#check PointCount.Paper.binary_count
#check PointCount.Paper.allowed_density
#check PointCount.Paper.prefix_grid_density
#check PointCount.Paper.kernel_lower
#check PointCount.Paper.kernel_means
#check PointCount.Paper.kernel_dot
#check PointCount.Paper.kernel_weight
#check PointCount.Prefix.Split.perfect
#check PointCount.Prefix.mixed_dot
#check PointCount.Prefix.Strong.square
#check PointCount.Prefix.fresh_frame
#check PointCount.Paper.input_count
#check PointCount.Paper.upper_bound
#check PointCount.Paper.algebra_count
#check PointCount.Paper.edges_of_grid
#check PointCount.BooleanAlgebra.splitting
#check PointCount.BooleanAlgebra.generated_iff
#check PointCount.BooleanAlgebra.trace_mask
#check PointCount.Weighted.size_squared
#check PointCount.Paper.bipartite
#check PointCount.Paper.membership
#check PointCount.Paper.points_nodup
#check PointCount.Paper.lies_in_variety
#check PointCount.Paper.geometry
#check PointCount.Paper.point_count
#check PointCount.Paper.full_obstruction
#check PointCount.Paper.from_integrals
#check PointCount.mem_tuples_polynomial_iff
#check PointCount.record_loss
#check PointCount.bicliques_upper
#check PointCount.SieveData.chart
#check PointCount.LocalCount.count_scale

#check PointCount.rational_count
#check PointCount.tuple_geometry
#check BooleanCount.ordered_count
#check Truncation.good_scale
#check Truncation.error_sum
#check Selection.select_valid

#print axioms PointCount.Paper.size
#print axioms PointCount.Paper.mem_iff_chart
#print axioms PointCount.Paper.prefix_collision
#print axioms PointCount.Paper.prefix_lifts
#print axioms PointCount.Paper.sieve_prefix
#print axioms PointCount.Paper.binary_count
#print axioms PointCount.Paper.allowed_density
#print axioms PointCount.Paper.prefix_grid_density
#print axioms PointCount.Paper.kernel_lower
#print axioms PointCount.Paper.kernel_means
#print axioms PointCount.Paper.kernel_dot
#print axioms PointCount.Paper.kernel_weight
#print axioms PointCount.Prefix.Split.perfect
#print axioms PointCount.Prefix.mixed_dot
#print axioms PointCount.Prefix.Strong.square
#print axioms PointCount.Prefix.fresh_frame
#print axioms PointCount.Paper.input_count
#print axioms PointCount.Paper.upper_bound
#print axioms PointCount.Paper.algebra_count
#print axioms PointCount.Paper.edges_of_grid
#print axioms PointCount.BooleanAlgebra.splitting
#print axioms PointCount.BooleanAlgebra.generated_iff
#print axioms PointCount.BooleanAlgebra.trace_mask
#print axioms PointCount.Weighted.size_squared
#print axioms PointCount.Paper.bipartite
#print axioms PointCount.Paper.membership
#print axioms PointCount.Paper.points_nodup
#print axioms PointCount.Paper.lies_in_variety
#print axioms PointCount.Paper.geometry
#print axioms PointCount.Paper.point_count
#print axioms PointCount.Paper.full_obstruction
#print axioms PointCount.Paper.from_integrals
#print axioms PointCount.mem_tuples_polynomial_iff
#print axioms PointCount.record_loss
#print axioms PointCount.bicliques_upper
#print axioms PointCount.SieveData.chart
#print axioms PointCount.LocalCount.count_scale
#print axioms PointCount.rational_count
#print axioms PointCount.tuple_geometry
#print axioms BooleanCount.ordered_count
#print axioms Truncation.good_scale
#print axioms Truncation.error_sum
#print axioms Selection.select_valid

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let mut total : Nat := 0
  let mut checked : NameSet := {}
  for (n, info) in env.constants do
    unless info.isTheorem || info.isAxiom do continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := modules[idx.toNat]!
    unless Name.isPrefixOf `PointCount mod do continue
    for ax in ← Lean.collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{n} uses unexpected axiom {ax}"
    total := total + 1
    checked := checked.insert mod
  for mod in #[
      `PointCount, `PointCount.Amplification, `PointCount.Analysis,
      `PointCount.BicliqueLoss, `PointCount.Bipartite, `PointCount.BooleanCount,
      `PointCount.Cells, `PointCount.Centers, `PointCount.Configuration,
      `PointCount.Coordinates, `PointCount.Coprime, `PointCount.Count,
      `PointCount.Density, `PointCount.Distance, `PointCount.Falling,
      `PointCount.Geometry, `PointCount.Height, `PointCount.LocalCount,
      `PointCount.Occurrences, `PointCount.Packing, `PointCount.Paper,
      `PointCount.PrefixArcDual, `PointCount.PrefixArcLift,
      `PointCount.PrefixCount, `PointCount.PrefixTotals,
      `PointCount.PrefixPairs, `PointCount.PrefixBezout, `PointCount.PrefixNull,
      `PointCount.PrefixNullCount, `PointCount.PrefixSlice, `PointCount.PrefixPopulation,
      `PointCount.PrefixLinear, `PointCount.PrefixKernelData,
      `PointCount.PrefixMeans, `PointCount.PrefixKernel,
      `PointCount.Prefix, `PointCount.PrefixBasis, `PointCount.PrefixSieve,
      `PointCount.PointAlgebra, `PointCount.Projector, `PointCount.Quotient,
      `PointCount.Rational, `PointCount.Records, `PointCount.Sampling,
      `PointCount.Scales, `PointCount.Selection, `PointCount.Shift,
      `PointCount.Sieve, `PointCount.SieveData, `PointCount.SieveLower,
      `PointCount.SieveUpper, `PointCount.Tails, `PointCount.Truncation,
      `PointCount.TupleTests, `PointCount.Variety, `PointCount.Weighted,
      `PointCount.WeightedBounds] do
    unless checked.contains mod do throwError "Missing proofs for {mod}"
  logInfo m!"Axiom audit passed for {total} PointCount theorem declarations."
