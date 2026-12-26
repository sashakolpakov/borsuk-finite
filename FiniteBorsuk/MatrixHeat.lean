module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-!
# A Gaussian integral of a characteristic function

The measure may be restricted to the independent pairs under study.
The scale of the projection is included in Z. Frequencies use ordinary
Lebesgue measure on the finite product of real coordinate lines.
-/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace FiniteBorsuk.MatrixModel.Gauss

variable {X : Type*} [MeasurableSpace X] {h : ℕ}

/-- Characteristic function of a finite measure in orthonormal coordinates. -/
def phase (μ : Measure X) (Z : X → Fin h → ℝ) (v : Fin h → ℝ) : ℂ :=
  ∫ p, Complex.exp (((∑ i, v i * Z p i : ℝ) : ℂ) * Complex.I) ∂μ

@[simp] theorem phase_zero (μ : Measure X) (Z : X → Fin h → ℝ) :
    phase μ Z 0 = (μ.real Set.univ : ℂ) := by
  simp only [phase,Pi.zero_apply,zero_mul,Finset.sum_const_zero,Complex.ofReal_zero,
    Complex.exp_zero,integral_const,Complex.real_smul,mul_one]

theorem norm_phase_le (μ : Measure X) (Z : X → Fin h → ℝ) (v : Fin h → ℝ) :
    ‖phase μ Z v‖ ≤ μ.real Set.univ := by
  unfold phase
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [Complex.norm_exp_ofReal_mul_I,integral_const,smul_eq_mul,mul_one]

theorem continuous_phase (μ : Measure X) [IsFiniteMeasure μ]
    (Z : X → Fin h → ℝ) (hZ : Measurable Z) : Continuous (phase μ Z) := by
  unfold phase
  refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · intro v
    apply Measurable.aestronglyMeasurable
    fun_prop
  · intro v
    exact Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  · refine Eventually.of_forall fun _ => ?_
    fun_prop

/-- Pointwise Gaussian Fourier formula in the convention with no factor of 2π. -/
theorem heat_fourier (w : Fin h → ℝ) {z : ℝ} (hz : 0 < z) :
    (∫ v : Fin h → ℝ, Complex.exp (((∑ i, v i * w i : ℝ) : ℂ) * Complex.I) *
      (Real.exp (-z * (∑ i, v i ^ 2)) : ℂ)) =
    (((Real.sqrt (Real.pi / z)) ^ h * Real.exp (-(∑ i, w i ^ 2) / (4 * z)) : ℝ) : ℂ) := by
  have hw (v : Fin h → ℝ) :
      Complex.exp (((∑ i, v i * w i : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-z * (∑ i, v i ^ 2)) : ℂ) =
      Complex.exp (-(z : ℂ) * ∑ i, (v i : ℂ) ^ 2 + ∑ i, Complex.I * w i * v i) := by
    rw [Complex.ofReal_exp,← Complex.exp_add,add_comm]
    simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_pow]
    rw [Finset.sum_mul]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : (Real.sqrt (Real.pi / z) : ℂ) =
      ((Real.pi : ℂ) / z) ^ (1/2 : ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  simp_rw [hw]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add
    (show 0 < (z : ℂ).re from hz) (fun i => Complex.I * w i), Fintype.card_fin,
    show (h : ℂ) / 2 = h * (1/2 : ℂ) by ring, Complex.cpow_nat_mul,← hs]
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_ofNat,Complex.ofReal_sum,Complex.ofReal_pow,mul_pow,Complex.I_sq,
    neg_one_mul,Finset.sum_neg_distrib]

private theorem heat_integrable_prod (μ : Measure X) [IsFiniteMeasure μ]
    (Z : X → Fin h → ℝ) (hZ : Measurable Z) {z : ℝ} (hz : 0 < z) :
    Integrable (Function.uncurry fun (v : Fin h → ℝ) (p : X) =>
      Complex.exp (((∑ i, v i * Z p i : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-z * (∑ i, v i ^ 2)) : ℂ)) (volume.prod μ) := by
  have hg : Integrable (fun v : Fin h → ℝ => Real.exp (-z * (∑ i, v i ^ 2))) := by
    simp_rw [Finset.mul_sum,Real.exp_sum]
    exact Integrable.fintype_prod (f := fun (_ : Fin h) (t : ℝ) => Real.exp (-z * t ^ 2))
      (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq hz)
  refine (hg.comp_fst μ).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry
    fun_prop
  · filter_upwards with x
    rw [Function.uncurry_apply_pair,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,
      Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem integrable_heat (μ : Measure X) [IsFiniteMeasure μ]
    (Z : X → Fin h → ℝ) (hZ : Measurable Z) {z : ℝ} (hz : 0 < z) :
    Integrable (fun v => phase μ Z v * (Real.exp (-z * (∑ i, v i ^ 2)) : ℂ)) := by
  unfold phase
  simp_rw [← integral_mul_const]
  exact (heat_integrable_prod μ Z hZ hz).integral_prod_left

/-- Integrating first in frequency turns the oscillatory integral into
a real Gaussian average, with the full Euclidean normalization. -/
theorem heat_identity (μ : Measure X) [IsFiniteMeasure μ]
    (Z : X → Fin h → ℝ) (hZ : Measurable Z) {z : ℝ} (hz : 0 < z) :
    (∫ v, phase μ Z v * (Real.exp (-z * (∑ i, v i ^ 2)) : ℂ)) =
    (((Real.sqrt (Real.pi / z)) ^ h *
      ∫ p, Real.exp (-(∑ i, Z p i ^ 2) / (4 * z)) ∂μ : ℝ) : ℂ) := by
  unfold phase
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (heat_integrable_prod μ Z hZ hz)]
  simp_rw [fun p => heat_fourier (Z p) hz]
  rw [integral_complex_ofReal, integral_const_mul]

end FiniteBorsuk.MatrixModel.Gauss
