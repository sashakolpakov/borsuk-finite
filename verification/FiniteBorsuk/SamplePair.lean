module

public import FiniteBorsuk.Marked

/-!
# Pair averages of marked lists

Each sample index is counted separately, even when several indices give
the same point. The square of the original sample size normalizes both sums.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace FiniteBorsuk.Transfer

attribute [local instance] boolMetric

variable {Y T : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {n : ℕ} [NeZero n]

theorem pair_sample (K : T → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ)
    (p : Fin n → Y) (s : Finset (Fin n)) (t : T) :
    pair K (sample p s) t = ((n : ℝ)⁻¹) ^ 2 *
      ∑ i, ∑ j, K t (mark p s i, mark p s j) := by
  let U := uniformOn (univ : Set (Fin n))
  have hm : Measurable (mark p s) := measurable_of_finite _
  change (∫ z, K t z ∂(U.map (mark p s)).prod (U.map (mark p s))) = _
  rw [Measure.map_prod_map U U hm hm, integral_map (hm.prodMap hm).aemeasurable
    (K t).continuous.aestronglyMeasurable, integral_fintype Integrable.of_finite,
    Fintype.sum_prod_type]
  have hw (i : Fin n) : U.real {i} = (n : ℝ)⁻¹ := by
    simp [Measure.real, U, uniformOn_univ]
  simp only [← singleton_prod_singleton, measureReal_prod_prod, hw, smul_eq_mul, sq,
    Finset.mul_sum, Prod.map_apply]

theorem pair_selected (K : T → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ)
    (p : Fin n → Y) (s : Finset (Fin n)) (t : T) (F : Fin n → Fin n → ℝ)
    (h : ∀ (i j : Fin n) (b c : Bool), K t ((p i, b), (p j, c)) =
      if b = true ∧ c = true then F i j else 0) :
    pair K (sample p s) t = ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ s, ∑ j ∈ s, F i j := by
  rw [pair_sample]
  simp only [mark, h, decide_eq_true_eq, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

end FiniteBorsuk.Transfer
