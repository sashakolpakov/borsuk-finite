import FiniteBorsuk.HeightDecimalCount

/-!
Check Theorem 1 on the published parameters, with no analytic inputs.
Check the ambient metric and the prohibited subgraph explicitly.
-/
open PointCount FiniteBorsuk Selection

-- Keep the exponent symbolic so the kernel never needs a decimal
-- numeral with tens of millions of digits.
example (k : ℕ) : pow10 k = 10^k := rfl
#print Selection.pow10

example :
    pow10 35500000 < Paper.n ∧ Paper.n < pow10 36000000 :=
  Paper.size

example :
    (pow10 1000 - 1) * falling Paper.n (pow10 16000000) < pow10 1000 * Paper.points.length ∧
    Paper.points.length ≤ falling Paper.n (pow10 16000000) :=
  Height.point_count

example :
    ∃ p : Fin (pow10 16000000) → EuclideanSpace ℝ (Fin 44),
    let S := Set.range p
    Function.Injective p ∧ S.Finite ∧ S.ncard = pow10 16000000 ∧
    (∀ x ∈ S, ∀ i, ∃ q : ℚ, x i = (q : ℝ)) ∧
    Metric.diam S = Real.sqrt 2 ∧
    (¬ ∃ P : Fin 45 → Set (EuclideanSpace ℝ (Fin 44)),
      (⋃ a, P a) = S ∧ ∀ a, Metric.diam (P a) < Metric.diam S) ∧
    ¬ ∃ a b : List (Fin (pow10 16000000)),
        (a.length = 10 ∧ b.length = 10 ∧ (a ++ b).Nodup) ∧
        ∀ i ∈ a, ∀ j ∈ b, dist (p i) (p j) = Metric.diam S :=
  finite_dim_44_exact

#check Height.theorem_one
#check Height.selected_sample
#print PointCount.Paper.FullMetric
#check Height.height_edges
#check Height.full_obstruction
#check Height.decimal_count
#print axioms Height.decimal_count
#print axioms Height.full_metric
#check finite_dim_44_exact
#print axioms Height.local_bounds
#print axioms Height.height_edges
#print axioms Height.point_count
#print axioms Height.exact_sample
#print axioms Height.selected_metric
#print axioms Height.full_obstruction
#print axioms Height.theorem_one
#print axioms finite_dim_44_exact

open Lean in
run_cmd do
  for name in #[`FiniteBorsuk.Height.local_bounds, `FiniteBorsuk.Height.height_edges,
      `FiniteBorsuk.Height.point_count, `FiniteBorsuk.Height.exact_sample,
      `FiniteBorsuk.Height.selected_metric, `FiniteBorsuk.Height.full_obstruction,
      `FiniteBorsuk.Height.full_metric, `FiniteBorsuk.Height.decimal_count,
      `FiniteBorsuk.Height.theorem_one,
      `FiniteBorsuk.finite_dim_44_exact] do
    unless (← getConstInfo name).isTheorem do
      throwError "{name} is not a theorem"
    for ax in ← Lean.collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"
  logInfo "Theorem 1, the exact Euclidean statement and the axiom audit passed."
