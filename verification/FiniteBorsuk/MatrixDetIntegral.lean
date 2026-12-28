module

public import FiniteBorsuk.Matrix
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Gaussian integral of the quadratic form

In row-major coordinates the substitution X ↦ D X is the Kronecker
product D ⊗ I. Its determinant contributes one copy of det D for each
column. Squaring the integral eliminates the absolute determinant
when DᵀD = I + 4 TTᵀ.
-/

@[expose] public noncomputable section
open Matrix MeasureTheory
open scoped Kronecker MatrixOrder

namespace FiniteBorsuk.MatrixModel.Gauss

variable {k ℓ : ℕ}

theorem gram_shift_posDef (T : Mat k k) :
    Matrix.PosDef (1 + (4:ℝ) • (T * Tᵀ)) := by
  have ht := Matrix.posSemidef_self_mul_conjTranspose T
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at ht
  exact Matrix.PosDef.one.add_posSemidef (ht.smul (by norm_num : (0:ℝ) ≤ 4))

private lemma trace_sq (X : Mat k ℓ) :
    (Xᵀ * X).trace = ∑ i, ∑ a, (X i a)^2 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,sq]
  rw [Finset.sum_comm]

private lemma left_sq {D T : Mat k k} (hd : Dᵀ * D = 1 + (4:ℝ) • (T * Tᵀ))
    (X : Mat k ℓ) :
    (∑ i, ∑ a, ((D * X) i a)^2) =
      (∑ i, ∑ a, (X i a)^2) + 4 * (∑ i, ∑ a, ((Tᵀ * X) i a)^2) := by
  rw [← trace_sq,← trace_sq X,← trace_sq (Tᵀ * X),
    Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᵀ D,hd,
    Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.mul_assoc,Matrix.mul_assoc]

private lemma action_entry (D : Mat k k) (x : Fin k × Fin ℓ → ℝ) (i : Fin k) (a : Fin ℓ) :
    Matrix.toLin' (D ⊗ₖ (1 : Mat ℓ ℓ)) x (i,a) =
      (D * Matrix.of (fun i a => x (i,a))) i a := by
  change ((D ⊗ₖ (1 : Mat ℓ ℓ)) *ᵥ x) (i,a) = _
  rw [Matrix.mul_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp [Matrix.one_apply]

private lemma density_scale (L : Matrix (Fin k × Fin ℓ) (Fin k × Fin ℓ) ℝ)
    (hl : L.det ≠ 0) :
    (∫ x : Fin k × Fin ℓ → ℝ,
        Real.exp (-(∑ i, ∑ a, (Matrix.toLin' L x (i,a))^2)/2)) =
      |L.det⁻¹| * ∫ x : Fin k × Fin ℓ → ℝ, Real.exp (-(∑ i, ∑ a, x (i,a)^2)/2) := by
  let F := fun x : Fin k × Fin ℓ → ℝ => Real.exp (-(∑ i, ∑ a, x (i,a)^2)/2)
  have hf : Continuous F := by unfold F; fun_prop
  have hm : Measurable (Matrix.toLin' L) :=
    (Matrix.toLin' L).continuous_of_finiteDimensional.measurable
  change (∫ x, F (Matrix.toLin' L x)) = |L.det⁻¹| * ∫ x, F x
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hl,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]

/-- The unnormalized density identity, including the zero-dimensional cases. -/
theorem gaussian_det_sq (T : Mat k k) :
    (∫ X : Fin k × Fin ℓ → ℝ,
      Real.exp (-(∑ i, ∑ a, ((Tᵀ * Matrix.of (fun i a => X (i,a))) i a)^2) * 2) *
      Real.exp (-(∑ i, ∑ a, X (i,a)^2)/2)) ^ 2 *
      (1 + (4:ℝ) • (T * Tᵀ)).det ^ ℓ =
    (∫ X : Fin k × Fin ℓ → ℝ, Real.exp (-(∑ i, ∑ a, X (i,a)^2)/2)) ^ 2 := by
  have hp := gram_shift_posDef T
  obtain ⟨D,hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at hD
  let L := D ⊗ₖ (1 : Mat ℓ ℓ)
  have hd : (1 + (4:ℝ) • (T * Tᵀ)).det ^ ℓ = L.det ^ 2 := by
    rw [hD,Matrix.det_mul,Matrix.det_transpose,← sq]
    unfold L
    rw [Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one,Fintype.card_fin,pow_right_comm]
  have hl : L.det ^ 2 ≠ 0 := hd ▸ pow_ne_zero _ hp.det_pos.ne'
  have hl' : L.det ≠ 0 := fun h => hl (by rw [h]; norm_num)
  have he (X : Fin k × Fin ℓ → ℝ) :
      Real.exp (-(∑ i, ∑ a, ((Tᵀ * Matrix.of (fun i a => X (i,a))) i a)^2) * 2) *
        Real.exp (-(∑ i, ∑ a, X (i,a)^2)/2) =
      Real.exp (-(∑ i, ∑ a, (Matrix.toLin' L X (i,a))^2)/2) := by
    unfold L
    simp_rw [action_entry]
    rw [left_sq hD.symm,← Real.exp_add]
    simp only [Matrix.of_apply]
    congr 1
    ring
  simp_rw [he]
  rw [density_scale L hl',hd,mul_pow,sq_abs,inv_pow,
    mul_comm (L.det^2)⁻¹,mul_assoc,inv_mul_cancel₀ hl,mul_one]

end FiniteBorsuk.MatrixModel.Gauss
