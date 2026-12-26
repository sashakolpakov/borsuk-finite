module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Density and coordinate ordering for the matrix Gaussian

Flattening independent rows gives the product over pairs of indices.
This expresses Gaussian expectations as ordinary integrals in the
same coordinates as the determinant change of variables.
-/

@[expose] public noncomputable section

open MeasureTheory Real Filter Topology

namespace FiniteBorsuk.MatrixModel.Gauss


open ProbabilityTheory
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem flatten_law (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : ι → κ → ℝ => fun i : ι × κ => x i.1 i.2)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : ι × κ => μ) := by
  classical
  let f := fun x : ι → κ → ℝ => fun i : ι × κ => x i.1 i.2
  have hm : Measurable f := by unfold f; fun_prop
  refine ⟨hm, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : f ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => Set.univ.pi fun j => s (i,j)) := by
    ext x
    simp [f, Set.mem_pi]
  rw [he, Measure.pi_pi, Fintype.prod_prod_type]
  simp_rw [Measure.pi_pi]

theorem gaussian_pi_density :
    (Measure.pi fun _ : ι => gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun y => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (y i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hi : Integrable (fun y : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (y i))
      (volume.restrict (Set.univ.pi s)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal 0 1).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x =>
    Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  simp_rw [gaussianReal_apply_eq_integral 0 (one_ne_zero : (1:NNReal) ≠ 0)]
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (fun _ => gaussianPDFReal 0 1)]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ =>
    integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _

theorem gaussian_pi_integral (f : (ι → ℝ) → ℝ) :
    (∫ x, f x ∂Measure.pi fun _ : ι => gaussianReal 0 1) =
      (1 / √(2 * π)) ^ Fintype.card ι *
        ∫ x, f x * exp (-(∑ i, x i ^ 2) / 2) := by
  classical
  rw [gaussian_pi_density, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ ∏ i, gaussianPDFReal 0 1 (x i) from
    Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _),
    smul_eq_mul]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.exp_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib]
  ring

end FiniteBorsuk.MatrixModel.Gauss
