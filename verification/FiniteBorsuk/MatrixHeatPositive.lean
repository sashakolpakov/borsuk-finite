module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Positive exponential moments from linear tests

Integrating the hypothesis on each linear functional against a Gaussian
of parameter 2N leaves an integrable Gaussian of parameter N. In the
opposite order a translation gives the exponential of a squared norm.
This uses only the linear moment bound for the finite measure.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Real

namespace FiniteBorsuk.MatrixModel.Gauss

variable {X : Type*} [MeasurableSpace X] {h : ℕ}

private theorem gaussian_volume (h : ℕ) (z : ℝ) :
    (∫ v : Fin h → ℝ, exp (-z * (∑ i, v i ^ 2))) = (√(π / z)) ^ h := by
  simp_rw [Finset.mul_sum,Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (_ : Fin h) (t : ℝ) => exp (-z * t ^ 2))]
  simp only [integral_gaussian,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- The real exponential counterpart of the Fourier identity. -/
theorem heat_laplace (w : Fin h → ℝ) {z : ℝ} (hz : 0 < z) :
    (∫ v : Fin h → ℝ, exp (∑ i, v i * w i) * exp (-z * (∑ i, v i ^ 2))) =
      (√(π / z)) ^ h * exp ((∑ i, w i ^ 2) / (4 * z)) := by
  let y := fun i => w i / (2*z)
  let g := fun v : Fin h → ℝ => exp (-z * (∑ i, v i ^ 2))
  have he (v : Fin h → ℝ) :
      exp (∑ i, v i * w i) * exp (-z * (∑ i, v i ^ 2)) =
        g (v-y) * exp ((∑ i, w i ^ 2) / (4*z)) := by
    unfold g y
    rw [← Real.exp_add,← Real.exp_add]
    apply congrArg Real.exp
    simp only [Pi.sub_apply, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by field_simp; ring
  simp_rw [he]
  rw [integral_mul_const, integral_sub_right_eq_self g y]
  exact congrArg (· * exp ((∑ i, w i ^ 2) / (4*z))) (gaussian_volume h z)

/-- A Gaussian bound on all linear exponential moments controls the
exponential of the squared Euclidean norm, with its exact constant. -/
theorem positive_moment_sharp (μ : Measure X) [IsFiniteMeasure μ]
    (Z : X → Fin h → ℝ) (hZ : Measurable Z) {N : ℝ} (hN : 0 < N)
    (hmg : ∀ v : Fin h → ℝ, Integrable (fun p => exp (∑ i, v i * Z p i)) μ ∧
      (∫ p, exp (∑ i, v i * Z p i) ∂μ) ≤ exp (N * ∑ i, v i ^ 2)) :
    Integrable (fun p => exp ((∑ i, Z p i ^ 2) / (8*N))) μ ∧
    (∫ p, exp ((∑ i, Z p i ^ 2) / (8*N)) ∂μ) ≤ (√2)^h := by
  let k := fun (v : Fin h → ℝ) (p : X) =>
    exp (∑ i, v i * Z p i) * exp (-(2*N) * (∑ i, v i ^ 2))
  have hmeas : Measurable (Function.uncurry k) := by
    unfold Function.uncurry k
    fun_prop
  have hk (v : Fin h → ℝ) (p : X) : 0 ≤ k v p :=
    mul_nonneg (exp_pos _).le (exp_pos _).le
  have hb (v : Fin h → ℝ) : (∫ p, k v p ∂μ) ≤ exp (-N * ∑ i, v i ^ 2) := by
    unfold k
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right (hmg v).2 (exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hg : Integrable (fun v : Fin h → ℝ => exp (-N * (∑ i, v i ^ 2))) := by
    simp_rw [Finset.mul_sum,Real.exp_sum]
    exact Integrable.fintype_prod (f := fun (_ : Fin h) (t : ℝ) => exp (-N * t ^ 2))
      (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq hN)
  have hprod : Integrable (Function.uncurry k) (volume.prod μ) := by
    have hm : AEStronglyMeasurable (Function.uncurry k) (volume.prod μ) :=
      hmeas.aestronglyMeasurable
    rw [integrable_prod_iff hm]
    refine ⟨Eventually.of_forall fun v => (hmg v).1.mul_const (exp (-(2*N) * (∑ i, v i ^ 2))),
      hg.mono' hm.norm.integral_prod_right' ?_⟩
    filter_upwards with v
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hk _ _)]
    exact hb v
  let c := (√(π/(2*N)))^h
  have hc : 0 < c := by unfold c; positivity
  have hinner (p : X) :
      (∫ v, k v p) = c * exp ((∑ i, Z p i ^ 2) / (8*N)) := by
    unfold k c
    rw [heat_laplace (Z p) (show 0 < 2*N by positivity),show 4 * (2*N) = 8*N by ring]
  have hint : Integrable (fun p => ∫ v, k v p) μ := hprod.integral_prod_right
  simp_rw [hinner] at hint
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') _).mp hint,?_⟩
  have hle : (∫ v, ∫ p, k v p ∂μ) ≤ ∫ v : Fin h → ℝ, exp (-N * (∑ i, v i ^ 2)) :=
    integral_mono hprod.integral_prod_left hg hb
  rw [integral_integral_swap hprod, gaussian_volume] at hle
  simp_rw [hinner] at hle
  rw [integral_const_mul] at hle
  apply (mul_le_mul_iff_right₀ hc).mp
  refine hle.trans_eq ?_
  unfold c
  rw [← mul_pow, ← Real.sqrt_mul (by positivity : 0 ≤ π/(2*N))]
  rw [show π / (2*N) * 2 = π/N by ring]

theorem positive_moment (μ : Measure X) [IsFiniteMeasure μ]
    (Z : X → Fin h → ℝ) (hZ : Measurable Z) {N : ℝ} (hN : 0 < N)
    (hmg : ∀ v : Fin h → ℝ, Integrable (fun p => exp (∑ i, v i * Z p i)) μ ∧
      (∫ p, exp (∑ i, v i * Z p i) ∂μ) ≤ exp (N * ∑ i, v i ^ 2)) :
    Integrable (fun p => exp ((∑ i, Z p i ^ 2) / (8*N))) μ ∧
    (∫ p, exp ((∑ i, Z p i ^ 2) / (8*N)) ∂μ) ≤ (2:ℝ)^h := by
  obtain ⟨hi,hl⟩ := positive_moment_sharp μ Z hZ hN hmg
  exact ⟨hi,hl.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_self_iff.mpr (.inr (by norm_num))) _)⟩

end FiniteBorsuk.MatrixModel.Gauss
