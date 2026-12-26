module

public import FiniteBorsuk.MatrixCauchy
public import FiniteBorsuk.MatrixHeat
public import FiniteBorsuk.MatrixHeatNormal

/-!
# The conditional Gaussian correlation

Represent a coordinate test of the projected product by the matrix T.
The correlation from the two Cauchy–Schwarz steps then has frequency
Tᵀ(X-X′). Taking its squared norm removes the factor 1/2 in the exponent.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Matrix
open scoped ComplexConjugate

namespace FiniteBorsuk.MatrixModel.Gauss

variable {k ℓ h : ℕ}

/-- The integral left after dropping all restrictions in the Gaussian phase. -/
theorem standard_phase_bound {A : Set (Mat k ℓ)} (hA : MeasurableSet A)
    (Z : Mat k ℓ × Mat k ℓ → Fin h → ℝ) (v : Fin h → ℝ) (T : Mat k k)
    (hT : ∀ p, (∑ i, v i * Z p i) = pairing T p.1 p.2) :
    ‖phase (((standard k ℓ).restrict A).prod ((standard k ℓ).restrict A)) Z v‖^4 ≤
      ∫ p, Real.exp (-(∑ i, ∑ a, (Tᵀ * (p.1-p.2)) i a ^ 2))
        ∂(standard k ℓ).prod (standard k ℓ) := by
  let f (p : Mat k ℓ × Mat k ℓ) := Complex.exp ((pairing T p.1 p.2 : ℂ) * Complex.I)
  have hm : Measurable f := by
    simp only [f, pairing_linear, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  have hf (p) : ‖f p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hdiff (x x' y : Mat k ℓ) :
      f (x,y) * conj (f (x',y)) = Complex.exp ((pairing T (x-x') y : ℂ) * Complex.I) := by
    have hp : pairing T (x-x') y = pairing T x y - pairing T x' y := by
      simp only [pairing_linear, Matrix.mul_sub, Matrix.sub_apply, sub_mul,
        Finset.sum_sub_distrib]
    simp only [f, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, hp, Complex.ofReal_sub]
    congr 1
    ring
  unfold phase
  simp_rw [hT]
  refine (cauchy_twice (standard k ℓ) hA hm hf).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with p
  simp_rw [hdiff]
  rw [standard_pair_char, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    sq, ← Real.exp_add]
  congr 1
  ring

/-- A squared expectation identity converts the correlation bound into
the polynomial determinant estimate used by the spectral argument. -/
theorem standard_det_bound {A : Set (Mat k ℓ)} (hA : MeasurableSet A)
    (Z : Mat k ℓ × Mat k ℓ → Fin h → ℝ) (v : Fin h → ℝ) (T : Mat k k)
    (hT : ∀ p, (∑ i, v i * Z p i) = pairing T p.1 p.2)
    (hdet : (∫ p, Real.exp (-(∑ i, ∑ a, ((Tᵀ * (p.1 - p.2)) i a)^2))
      ∂(standard k ℓ).prod (standard k ℓ)) ^ 2 * (1 + (4:ℝ) • (T * Tᵀ)).det ^ ℓ = 1) :
    ‖phase (((standard k ℓ).restrict A).prod ((standard k ℓ).restrict A)) Z v‖^8 *
      (1 + (4:ℝ) • (T * Tᵀ)).det ^ ℓ ≤ 1 := by
  have hd : 0 ≤ (1 + (4:ℝ) • (T * Tᵀ)).det ^ ℓ := by
    apply le_of_not_gt
    intro hneg
    exact one_pos.not_ge (hdet.symm.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le))
  rw [show 8 = 4 * 2 by rfl, pow_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (standard_phase_bound hA Z v T hT) 2) hd).trans_eq hdet

end FiniteBorsuk.MatrixModel.Gauss
