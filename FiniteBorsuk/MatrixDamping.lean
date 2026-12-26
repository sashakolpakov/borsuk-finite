module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Decay at the origin from a gap in the projected pairing

The restricted pair measure is finite. A uniform lower bound on
the squared projection makes its Gaussian integral vanish faster
than every polynomial, even with the Fourier normalization.
-/

@[expose] public noncomputable section

open MeasureTheory Real Filter Topology

namespace FiniteBorsuk.MatrixModel.Gauss


theorem flat_exp (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℝ => (z⁻¹)^n * exp (-a / z)) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop ha)
  have h := ht.const_mul (a⁻¹ ^ n)
  rw [mul_zero] at h
  refine h.congr fun z => ?_
  simp only [Function.comp_apply, ← mul_assoc, ← mul_pow,
    inv_mul_cancel_left₀ ha.ne', neg_mul, div_eq_mul_inv]

variable {X : Type*} [MeasurableSpace X]

theorem gap_flat (μ : Measure X) [IsFiniteMeasure μ] {w : X → ℝ}
    {a : ℝ} (ha : 0 < a) (hg : ∀ᵐ p ∂μ, a ≤ w p)
    (h j : ℕ) :
    Tendsto (fun z : ℝ => (((Real.sqrt (π / z)) ^ h *
      ∫ p, exp (-(w p) / (4 * z)) ∂μ : ℝ) : ℂ) / (z : ℂ)^j)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := (flat_exp (h + j) (show 0 < a / 4 by positivity)).const_mul
    (π ^ h * μ.real Set.univ)
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ z : ℝ in 𝓝[>] 0, z < π from
      (gt_mem_nhds pi_pos : Set.Iio π ∈ 𝓝 (0:ℝ)).filter_mono nhdsWithin_le_nhds)]
    with z hz hπ
  change 0 < z at hz
  have hnorm : Real.sqrt (π / z) ≤ π / z :=
    Real.sqrt_le_self_iff.mpr (.inr ((one_le_div hz).mpr hπ.le))
  have hle : ∀ᵐ p ∂μ, exp (-(w p) / (4 * z)) ≤ exp (-(a/4) / z) := by
    filter_upwards [hg] with p hp
    rw [exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    rw [show a/4/z = a/(4*z) by ring]
    gcongr
  have hb : (∫ p, exp (-(w p) / (4 * z)) ∂μ) ≤
      μ.real Set.univ * exp (-(a/4) / z) := by
    rw [← smul_eq_mul (μ.real Set.univ), ← integral_const]
    exact integral_mono_of_nonneg (Eventually.of_forall fun p => (exp_pos _).le)
      (integrable_const _) hle
  have hn : 0 ≤ ∫ p, exp (-(w p) / (4 * z)) ∂μ :=
    integral_nonneg fun _ => (exp_pos _).le
  rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hz]
  calc
    _ ≤ (π / z)^h * (μ.real Set.univ * exp (-(a/4) / z)) / z ^ j := by gcongr
    _ = _ := by rw [pow_add, div_pow, inv_pow, inv_pow]; ring

end FiniteBorsuk.MatrixModel.Gauss
