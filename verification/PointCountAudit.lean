import PointCount
import Lean

/-! Check the current quantitative results independently of the original Mathlib library. -/

#check PointCount.rational_count
#check PointCount.tuple_geometry
#check BooleanCount.ordered_count
#check Truncation.good_scale
#check Truncation.error_sum
#check Selection.select_valid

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
  for mod in #[`PointCount, `PointCount.BooleanCount, `PointCount.BicliqueLoss,
             `PointCount.Configuration, `PointCount.Count, `PointCount.Falling,
             `PointCount.Geometry, `PointCount.Occurrences, `PointCount.Rational,
             `PointCount.Selection, `PointCount.Truncation] do
    unless checked.contains mod do throwError "Missing proofs for {mod}"
  logInfo m!"Axiom audit passed for {total} PointCount theorem declarations."
