module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Ring

/-!
# The law of the difference of two standard Gaussian vectors

A characteristic function on linear tests suffices. The two copies
will be the unrestricted matrices left after Cauchy–Schwarz.
-/

@[expose] public noncomputable section

open MeasureTheory Real Filter Topology

namespace FiniteBorsuk.MatrixModel.Gauss


variable {ι : Type*} [Fintype ι]

theorem coordinate_form (L : StrongDual ℝ (ι → ℝ)) :
    ∃ c : ι → ℝ, ∀ x, L x = ∑ i, c i * x i := by
  classical
  let M (i : ι) := L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
  refine ⟨fun i => M i 1, fun x => ?_⟩
  rw [← L.sum_comp_single]
  exact Finset.sum_congr rfl fun i _ => by
    have ht := (M i).map_smul (x i) (1:ℝ)
    rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at ht
    exact ht

theorem difference_law (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (hc : ∀ c : ι → ℝ,
      (∫ y, Complex.exp (((∑ i, c i * y i : ℝ) : ℂ) * Complex.I) ∂μ) =
        (exp (-(∑ i, c i^2) / 2) : ℂ)) :
    (μ.prod μ).map (fun p => p.1 - p.2) = μ.map (fun x => √2 • x) := by
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨c, he⟩ := coordinate_form L
  let f (c x : ι → ℝ) := Complex.exp (((∑ i, c i * x i : ℝ) : ℂ) * Complex.I)
  rw [charFunDual_apply, charFunDual_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  have hm (x y : ι → ℝ) :
      Complex.exp ((L (x-y) : ℂ) * Complex.I) = f c x * f (-c) y := by
    rw [map_sub, he, he]
    unfold f
    rw [← Complex.exp_add]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_sub,
      Complex.ofReal_neg, sub_mul]
    ring_nf
  have hp (x : ι → ℝ) :
      Complex.exp ((L (√2 • x) : ℂ) * Complex.I) = f (√2 • c) x := by
    rw [map_smul, smul_eq_mul, he]
    simp only [f, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  simp_rw [hm, hp]
  rw [integral_prod_mul (f c) (f (-c))]
  unfold f
  rw [hc, hc, hc, ← Complex.ofReal_mul, ← exp_add]
  simp only [Pi.neg_apply, neg_sq, Pi.smul_apply, smul_eq_mul, mul_pow,
    Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), ← Finset.mul_sum]
  congr 2
  ring

end FiniteBorsuk.MatrixModel.Gauss
