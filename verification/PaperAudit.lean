import FiniteBorsuk.RationalSamples
import FiniteBorsuk.WeightedLaw

/-! Published results in the real dimension-44 paper.
The sample implication and the weighted lower bound have different
hypotheses. TheoremOneAudit checks the existence and count of samples. -/

open scoped RealInnerProductSpace
open PointCount

example {α : Type} [Fintype α] (X : α → EuclideanSpace ℝ (Fin 9)) (w : α → ℝ)
    (unit : ∀ i, ‖X i‖ = 1)
    (distinct : Function.Injective (fun i => ℝ ∙ X i))
    (pos : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (small : ∀ s : Finset α, (∀ i ∈ s, ∀ j ∈ s, ⟪X i, X j⟫ ≠ 0) →
      ∑ i ∈ s, w i < 1/45) :
    62000000000000 < Fintype.card α :=
  Weighted.Geometry.weighted_bound (X := X) (w := w) unit distinct pos total small

example (s : List Configuration.Vector9) (hs : s ∈ Paper.samples) :
    Paper.EuclideanSample s := Paper.sample_metric hs

#print PointCount.Paper.EuclideanSample
#check PointCount.Paper.sample_metric
#check PointCount.Weighted.Geometry.weighted_bound
#print axioms PointCount.Paper.sample_metric
#print axioms PointCount.Weighted.Geometry.weighted_bound

open Lean in
run_cmd do
  for name in #[`PointCount.Paper.sample_metric,
      `PointCount.Weighted.Geometry.weighted_bound] do
    unless (← getConstInfo name).isTheorem do
      throwError "{name} is not a theorem"
    for ax in ← Lean.collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"
