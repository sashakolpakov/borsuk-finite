module

public import FiniteBorsuk.MatrixNormalDensity
public import FiniteBorsuk.MatrixDifference
public import FiniteBorsuk.MatrixHeatNormal
public import FiniteBorsuk.MatrixDetIntegral

/-!
# A quadratic Gaussian integral for two independent matrices

Flatten the two row products in the same order. Their difference
has the law of √2 times one standard vector. The change of variables
in the volume integral then gives the required determinant factor.
-/

@[expose] public noncomputable section

open MeasureTheory Real Filter Topology

namespace FiniteBorsuk.MatrixModel.Gauss


open ProbabilityTheory Matrix

variable {k ℓ : ℕ}

def entries (X : Mat k ℓ) (p : Fin k × Fin ℓ) := X p.1 p.2

theorem standard_flat :
    MeasurePreserving (entries (k := k) (ℓ := ℓ)) (standard k ℓ) (iid (Fin k × Fin ℓ)) :=
  flatten_law (gaussianReal 0 1)

theorem standard_density (f : Mat k ℓ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂standard k ℓ) =
      (1 / √(2 * π)) ^ Fintype.card (Fin k × Fin ℓ) *
        ∫ X : Fin k × Fin ℓ → ℝ, f (Matrix.of fun i a => X (i,a)) *
          exp (-(∑ i, ∑ a, X (i,a)^2) / 2) := by
  let g := fun X : Fin k × Fin ℓ → ℝ => f (Matrix.of fun i a => X (i,a))
  have hg : Measurable g := by unfold g; fun_prop
  have hm := standard_flat (k := k) (ℓ := ℓ)
  have hu : (∫ x, f x ∂standard k ℓ) = ∫ y, g y ∂iid (Fin k × Fin ℓ) := by
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable]
    rfl
  rw [hu, iid, gaussian_pi_integral]
  simp_rw [Fintype.sum_prod_type]
  rfl

theorem standard_difference (f : Mat k ℓ → ℝ) (hf : Measurable f) :
    (∫ p, f (p.1-p.2) ∂(standard k ℓ).prod (standard k ℓ)) =
      ∫ x, f (√2 • x) ∂standard k ℓ := by
  let g := fun X : Fin k × Fin ℓ → ℝ => f (Matrix.of fun i a => X (i,a))
  have hg : Measurable g := by unfold g; fun_prop
  have hm := standard_flat (k := k) (ℓ := ℓ)
  have hu := hm.prod hm
  have he := difference_law (iid (Fin k × Fin ℓ)) iid_char
  have hv := congrArg (fun ν => ∫ x, g x ∂ν) he
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable,
    integral_map (by fun_prop) hg.aestronglyMeasurable, ← hu.map_eq,
    integral_map (f := fun p => g (p.1-p.2)) hu.measurable.aemeasurable
      (show Measurable (fun p : (Fin k × Fin ℓ → ℝ) × (Fin k × Fin ℓ → ℝ) =>
        g (p.1-p.2)) from hg.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable, ← hm.map_eq,
    integral_map (f := fun x => g (√2 • x)) hm.measurable.aemeasurable
      (show Measurable (fun x : Fin k × Fin ℓ → ℝ => g (√2 • x)) from
        hg.comp (show Measurable (fun x : Fin k × Fin ℓ → ℝ => √2 • x) by fun_prop)).aestronglyMeasurable] at hv
  exact hv

theorem standard_det_sq (T : Mat k k) :
    (∫ p, exp (-(∑ i, ∑ a, ((Tᵀ * (p.1 - p.2)) i a)^2))
      ∂(standard k ℓ).prod (standard k ℓ)) ^ 2 *
      (1 + (4:ℝ) • (T * Tᵀ)).det ^ ℓ = 1 := by
  let f := fun X : Mat k ℓ => exp (-(∑ i, ∑ a, ((Tᵀ * X) i a)^2))
  have hf : Measurable f := by
    simp only [f, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  have he (X : Mat k ℓ) : f (√2 • X) = exp (-(∑ i, ∑ a, ((Tᵀ * X) i a)^2) * 2) := by
    unfold f
    simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), ← Finset.mul_sum]
    congr 1
    ring
  rw [standard_difference f hf, standard_density (fun x => f (√2 • x)) (hf.comp (by fun_prop))]
  simp_rw [he]
  have hn := standard_density (k := k) (ℓ := ℓ) (fun _ => 1) measurable_const
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hn
  rw [mul_pow, mul_assoc, gaussian_det_sq, ← mul_pow, ← hn, one_pow]

end FiniteBorsuk.MatrixModel.Gauss
