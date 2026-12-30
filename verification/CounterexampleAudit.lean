import FiniteBorsuk.Rational44
import FiniteBorsuk.Finite44

/-!
Check the statements with the ambient metric, the field of coordinates
and the sizes of the covers written out. Each proof term must typecheck
with no mathematical assumptions in the context.
-/

example :
    ∃ S : Set (EuclideanSpace ℝ (Fin 44)), S.Finite ∧
      (∀ x ∈ S, ∀ i, ∃ q : ℚ, x i = (q : ℝ)) ∧
      Metric.diam S = Real.sqrt 2 ∧
      ¬ ∃ P : Fin 45 → Set (EuclideanSpace ℝ (Fin 44)), (⋃ a, P a) = S ∧
        ∀ a, Metric.diam (P a) < Metric.diam S :=
  FiniteBorsuk.finite_dim_44_rational

example (k : ℕ) :
    ∃ S : Set (EuclideanSpace ℝ (Fin (44 + k))), S.Finite ∧ Metric.diam S = Real.sqrt 2 ∧
      ¬ ∃ P : Fin (45 + k) → Set (EuclideanSpace ℝ (Fin (44 + k))), (⋃ a, P a) = S ∧
        ∀ a, Metric.diam (P a) < Metric.diam S :=
  FiniteBorsuk.finite_borsuk k

#check FiniteBorsuk.RealSharp.integer_family
#check FiniteBorsuk.finite_dim_44_rational
#print axioms FiniteBorsuk.RealSharp.integer_family
#print axioms FiniteBorsuk.finite_dim_44_rational
#print axioms FiniteBorsuk.finite_dim_44
#print axioms FiniteBorsuk.finite_borsuk

open Lean in
run_cmd do
  for name in #[`FiniteBorsuk.RealSharp.integer_family,
      `FiniteBorsuk.finite_dim_44_rational, `FiniteBorsuk.finite_dim_44,
      `FiniteBorsuk.finite_borsuk] do
    unless (← getConstInfo name).isTheorem do
      throwError "{name} is not a theorem"
    for ax in ← Lean.collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"
  logInfo "Counterexample statements and axiom audit passed."
