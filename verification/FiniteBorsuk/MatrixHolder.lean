module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# From two exponential moments to the independent-set mass

In the matrix application Z is the squared Frobenius norm of the projected
product divided by ℓ. The two moment estimates are inputs.
-/

@[expose] public section
noncomputable section

namespace FiniteBorsuk.MatrixModel

open MeasureTheory Real

variable {X : Type*} [MeasurableSpace X]

private theorem memLp_exp_div {ν : Measure X} {g : X → ℝ} (hg : Measurable g)
    (hi : Integrable (fun x => exp (g x)) ν) {p : ℝ} (hp : 0 < p) :
    MemLp (fun x => exp (g x / p)) (ENNReal.ofReal p) ν := by
  rw [← integrable_norm_rpow_iff ((hg.div_const p).exp.aestronglyMeasurable)
    (by simp [hp]) (by simp), ENNReal.toReal_ofReal hp.le]
  simpa only [Real.norm_of_nonneg (exp_pos _).le, ← Real.exp_mul,
    div_mul_cancel₀ _ hp.ne'] using! hi

/-- Hölder with weights 1/1025 and 1024/1025 on the restricted measure. -/
theorem holder_moments {ν : Measure X} [IsFiniteMeasure ν] {Z : X → ℝ}
    (hZ : Measurable Z) (hZ₀ : ∀ x, 0 ≤ Z x)
    (hi : Integrable (fun x => exp (Z x / 8)) ν) :
    ν.real Set.univ ≤
      (∫ x, exp (-128 * Z x) ∂ν) ^ (1 / 1025 : ℝ) *
      (∫ x, exp (Z x / 8) ∂ν) ^ (1024 / 1025 : ℝ) := by
  have hm : Measurable (fun x => -128 * Z x) := measurable_const.mul hZ
  have hi' : Integrable (fun x => exp (-128 * Z x)) ν := by
    apply (integrable_const (1 : ℝ)).mono' hm.exp.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hZ₀ x)
  have hpq : Real.HolderConjugate 1025 (1025 / 1024) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun x => (exp_pos _).le)
    (Filter.Eventually.of_forall fun x => (exp_pos _).le)
    (memLp_exp_div hm hi' hpq.pos) (memLp_exp_div (hZ.div_const _) hi hpq.symm.pos)
  simp only [← Real.exp_mul, div_mul_cancel₀ _ hpq.pos.ne',
    div_mul_cancel₀ _ hpq.symm.pos.ne', ← Real.exp_add,
    show ∀ z : ℝ, -128 * z / 1025 + z / 8 / (1025 / 1024) = 0 by intro z; ring,
    exp_zero, integral_const, smul_eq_mul, mul_one,
    show (1 : ℝ) / (1025 / 1024) = 1024 / 1025 by norm_num] at h
  exact h

/-- With D = c r ℓ, the threshold 1024 h ≤ D holds eventually when
h = o(r ℓ) and c > 0. Only the growing exponential needs an integrability
hypothesis, since the decaying exponential is bounded by one. -/
theorem mass_sq_le_exp {μ : Measure X} [IsProbabilityMeasure μ] {A : Set X}
    {Z : X × X → ℝ} {D h : ℝ} (hZ : Measurable Z) (hZ₀ : ∀ x, 0 ≤ Z x)
    (hi : IntegrableOn (fun x => exp (Z x / 8)) (A ×ˢ A) (μ.prod μ))
    (hdec : (∫ x in A ×ˢ A, exp (-128 * Z x) ∂μ.prod μ) ≤ exp (-D))
    (hinc : (∫ x in A ×ˢ A, exp (Z x / 8) ∂μ.prod μ) ≤ (2 : ℝ) ^ (h / 2))
    (hh : 0 ≤ h) (hsmall : 1024 * h ≤ D) :
    μ.real A ^ 2 ≤ exp (-D / 2050) := by
  have hb := holder_moments (ν := (μ.prod μ).restrict (A ×ˢ A)) hZ hZ₀ hi
  rw [measureReal_restrict_apply_univ, measureReal_prod_prod, ← sq] at hb
  apply hb.trans
  have h₁ := integral_nonneg (μ := (μ.prod μ).restrict (A ×ˢ A))
    (fun x => (exp_pos (-128 * Z x)).le)
  have h₂ := integral_nonneg (μ := (μ.prod μ).restrict (A ×ˢ A))
    (fun x => (exp_pos (Z x / 8)).le)
  refine (mul_le_mul (rpow_le_rpow h₁ hdec (by norm_num : (0 : ℝ) ≤ 1 / 1025))
    (rpow_le_rpow h₂ hinc (by norm_num : (0 : ℝ) ≤ 1024 / 1025))
    (rpow_nonneg h₂ _) (by positivity)).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_mul,
    ← Real.exp_mul, ← Real.exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hh]

end FiniteBorsuk.MatrixModel
