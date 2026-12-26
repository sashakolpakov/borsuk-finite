module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# Two Cauchy–Schwarz inequalities for a restricted characteristic function

The first inequality drops the restriction on y. Expanding the squared
norm introduces a second copy of x. The second inequality drops both
restrictions on that pair and leaves the squared conditional correlation.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate

namespace FiniteBorsuk.MatrixModel.Gauss

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem restricted_square {A : Set X} (hA : MeasurableSet A)
    {u : X → ℂ} (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ 1) :
    ‖∫ x in A, u x ∂μ‖^2 ≤ ∫ x, ‖u x‖^2 ∂μ := by
  have hi : Integrable u μ :=
    Integrable.of_bound hu.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have his : Integrable (fun x => ‖u x‖^2) μ := by
    refine Integrable.of_bound ((hu.norm.pow_const 2).aestronglyMeasurable) 1 ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (hb x)
  let a := ∫ x, ‖u x‖ ∂μ
  have ha : ‖∫ x in A, u x ∂μ‖ ≤ a := by
    rw [← integral_indicator hA]
    refine norm_integral_le_of_norm_le hi.norm (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans ?_
  have h : (∫ x, 2 * a * ‖u x‖ - a^2 ∂μ) ≤ ∫ x, ‖u x‖^2 ∂μ :=
    integral_mono ((hi.norm.const_mul _).sub (integrable_const _))
      his (fun x => by nlinarith only [sq_nonneg (‖u x‖ - a)])
  rw [integral_sub (hi.norm.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h
  change 2 * a * a - a^2 ≤ _ at h
  linarith only [h]

/-- Double Cauchy–Schwarz with both original samples restricted to A. -/
theorem cauchy_twice {A : Set X} (hA : MeasurableSet A)
    {f : X × X → ℂ} (hm : Measurable f) (hf : ∀ p, ‖f p‖ = 1) :
    ‖∫ p, f p ∂(μ.restrict A).prod (μ.restrict A)‖^4 ≤
      ∫ p, ‖∫ y, f (p.1,y) * conj (f (p.2,y)) ∂μ‖^2 ∂μ.prod μ := by
  let ν := μ.restrict A
  have hi : Integrable f (ν.prod ν) := Integrable.of_bound hm.aestronglyMeasurable
    1 (Eventually.of_forall fun p => (hf p).le)
  let u (y : X) := ∫ x, f (x,y) ∂ν
  have hm' : Measurable (Function.uncurry fun x y => f (x,y)) := hm
  have hu : Measurable u := (hm'.stronglyMeasurable.integral_prod_left (μ := ν)).measurable
  have hub (y : X) : ‖u y‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm (μ := ν) (fun x => f (x,y))).trans ?_
    simp only [hf, integral_const, smul_eq_mul, mul_one, ν, measureReal_restrict_apply_univ]
    exact measureReal_le_one
  let R (y : X) (p : X × X) := f (p.1,y) * conj (f (p.2,y))
  have hR : Measurable (Function.uncurry R) :=
    (hm.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      (Complex.conjCLE.continuous.measurable.comp
        (hm.comp (measurable_snd.snd.prodMk measurable_fst)))
  have hRb (y : X) (p : X × X) : ‖R y p‖ = 1 := by
    simp [R, hf]
  have hI : Integrable (Function.uncurry R) (μ.prod (ν.prod ν)) :=
    Integrable.of_bound hR.aestronglyMeasurable 1
      (Eventually.of_forall fun t => (hRb t.1 t.2).le)
  have he (y : X) : (↑(‖u y‖^2) : ℂ) = ∫ p, R y p ∂ν.prod ν := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    exact ((integral_prod_mul (μ := ν) (ν := ν) (fun x => f (x,y))
      (fun z => conj (f (z,y)))).trans (by rw [integral_conj])).symm
  have hs : (↑(∫ y, ‖u y‖^2 ∂μ) : ℂ) = ∫ p, ∫ y, R y p ∂μ ∂ν.prod ν := by
    rw [← integral_complex_ofReal, ← integral_integral_swap hI]
    exact integral_congr_ae (Eventually.of_forall he)
  let r (p : X × X) := ∫ y, R y p ∂μ
  have hr : Measurable r := (hR.stronglyMeasurable.integral_prod_left (μ := μ)).measurable
  have hrb (p) : ‖r p‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm (μ := μ) (fun y => R y p)).trans ?_
    simp [hRb, Measure.real]
  rw [integral_prod_symm _ hi, show 4 = 2 * 2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (restricted_square μ hA hu hub) 2).trans ?_
  have hn : 0 ≤ ∫ y, ‖u y‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, hs]
  change ‖∫ p, r p ∂(μ.restrict A).prod (μ.restrict A)‖^2 ≤ _
  rw [Measure.prod_restrict]
  exact restricted_square (μ.prod μ) (hA.prod hA) hr hrb

end FiniteBorsuk.MatrixModel.Gauss
