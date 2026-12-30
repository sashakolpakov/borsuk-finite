module

public import FiniteBorsuk.Transfer
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tensoring the two cancellation bounds

For a mixed frequency one needs arithmetic cancellation and real
cancellation at the same time. We integrate one input in the arithmetic
variable, then apply the real operator bound to each resulting row.
The squared row norm has small arithmetic mean by the first bound.
This retains the product of the two decays, including at order seven.
-/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace FiniteBorsuk.RealSharp

variable {B X : Type*} [MeasurableSpace B] [MeasurableSpace X]
    (μ : Measure B) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem mean_sq {u : B → ℂ} (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ 1) :
    ‖∫ x, u x ∂μ‖^2 ≤ ∫ x, ‖u x‖^2 ∂μ := by
  have hi : Integrable u μ :=
    Integrable.of_bound hu.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have hi₂ : Integrable (fun x => ‖u x‖^2) μ := by
    refine Integrable.of_bound ((hu.norm.pow_const 2).aestronglyMeasurable) 1 ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (hb x)
  let a := ∫ x, ‖u x‖ ∂μ
  have h : (∫ x, 2 * a * ‖u x‖ - a^2 ∂μ) ≤ ∫ x, ‖u x‖^2 ∂μ :=
    integral_mono ((hi.norm.const_mul _).sub (integrable_const _)) hi₂
      (fun x => by nlinarith only [sq_nonneg (‖u x‖ - a)])
  rw [integral_sub (hi.norm.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm u) 2)
  change a^2 ≤ _
  change 2 * a * a - a^2 ≤ _ at h
  linarith only [h]

private theorem average_one {u : B → ℂ} (h : ∀ b, ‖u b‖ ≤ 1) :
    ‖∫ b, u b ∂μ‖ ≤ 1 := by
  simpa [Measure.real] using norm_integral_le_of_norm_le_const (μ := μ) (f := u)
    (Eventually.of_forall h)

private theorem product_one {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a*b ≤ 1 := (mul_le_of_le_one_left hb ha).trans hb'

theorem tensor_bound (A : B → B → ℂ) (R : X → X → ℂ) (f g : B × X → ℂ)
    (ha : Measurable (Function.uncurry A)) (hr : Measurable (Function.uncurry R))
    (hf : Measurable f) (hg : Measurable g)
    (ha₁ : ∀ b c, ‖A b c‖ ≤ 1) (hr₁ : ∀ x y, ‖R x y‖ ≤ 1)
    (hf₁ : ∀ u, ‖f u‖ ≤ 1) (hg₁ : ∀ u, ‖g u‖ ≤ 1)
    {L C : ℝ} (hc : 0 ≤ C)
    (arith : ∀ w : B → ℂ, Measurable w → (∀ b, ‖w b‖ ≤ 1) →
      (∫ c, ‖∫ b, A b c * w b ∂μ‖^2 ∂μ) ≤ L)
    (real : ∀ w z : X → ℂ, Measurable w → Measurable z → (∀ x, ‖w x‖ ≤ 1) →
      (∀ y, ‖z y‖ ≤ 1) → ‖∫ y, ∫ x, R x y * w x * z y ∂ν ∂ν‖ ≤
        C * Real.sqrt (∫ x, ‖w x‖^2 ∂ν)) :
    ‖∫ q, ∫ p, A p.1 q.1 * R p.2 q.2 * f p * g q ∂μ.prod ν ∂μ.prod ν‖ ≤
      C * Real.sqrt L := by
  let W (c : B) (x : X) := ∫ b, A b c * f (b,x) ∂μ
  have hw : Measurable (Function.uncurry W) := by
    have h : Measurable (fun p : B × (B × X) => A p.1 p.2.1 * f (p.1,p.2.2)) :=
      (ha.comp (measurable_fst.prodMk measurable_snd.fst)).mul
        (hf.comp (measurable_fst.prodMk measurable_snd.snd))
    exact (h.stronglyMeasurable.integral_prod_left
      (f := fun b (p : B × X) => A b p.1 * f (b,p.2)) (μ := μ)).measurable
  have hw₁ (c : B) (x : X) : ‖W c x‖ ≤ 1 := by
    apply average_one μ
    intro b
    rw [norm_mul]
    exact product_one (ha₁ _ _) (norm_nonneg _) (hf₁ _)
  have hav : (∫ c, ∫ x, ‖W c x‖^2 ∂ν ∂μ) ≤ L := by
    have hi : Integrable (Function.uncurry fun c x => ‖W c x‖^2) (μ.prod ν) := by
      refine Integrable.of_bound (hw.norm.pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards with p
      change ‖‖W p.1 p.2‖^2‖ ≤ 1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (hw₁ _ _)
    rw [integral_integral_swap hi]
    refine (integral_mono hi.integral_prod_right (integrable_const L) (fun x => ?_)).trans_eq
      (by simp)
    exact arith (fun b => f (b,x)) (hf.comp (measurable_id.prodMk measurable_const))
      (fun b => hf₁ _)
  let F (p q : B × X) := A p.1 q.1 * R p.2 q.2 * f p * g q
  have hm : Measurable (Function.uncurry F) :=
    (((ha.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (hr.comp (measurable_fst.snd.prodMk measurable_snd.snd))).mul
        (hf.comp measurable_fst)).mul (hg.comp measurable_snd)
  have hb (p q : B × X) : ‖F p q‖ ≤ 1 := by
    simp only [F,norm_mul]
    exact product_one (product_one (product_one (ha₁ _ _) (norm_nonneg _) (hr₁ _ _))
      (norm_nonneg _) (hf₁ _)) (norm_nonneg _) (hg₁ _)
  let H (q : B × X) := ∫ p, F p q ∂μ.prod ν
  have hH : Measurable H := (hm.stronglyMeasurable.integral_prod_left (μ := μ.prod ν)).measurable
  have hH₁ (q : B × X) : ‖H q‖ ≤ 1 := average_one _ (fun p => hb p q)
  have eq (q : B × X) : H q = ∫ x, R x q.2 * W q.1 x * g q ∂ν := by
    have hi : Integrable (fun p => F p q) (μ.prod ν) :=
      Integrable.of_bound (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        1 (Eventually.of_forall fun p => hb p q)
    unfold H
    rw [integral_prod_symm _ hi]
    apply integral_congr_ae
    filter_upwards with x
    unfold W
    rw [← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with b
    dsimp only [F]
    ring
  have hrow (c : B) :
      ‖∫ y, H (c,y) ∂ν‖^2 ≤ C^2 * ∫ x, ‖W c x‖^2 ∂ν := by
    simp_rw [eq]
    have h := real (W c) (fun y => g (c,y))
      (hw.comp (measurable_const.prodMk measurable_id)) (hg.comp (measurable_const.prodMk measurable_id))
      (hw₁ c) (fun y => hg₁ _)
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hh
  change ‖∫ q, H q ∂μ.prod ν‖ ≤ _
  rw [integral_prod _ (Integrable.of_bound hH.aestronglyMeasurable 1 (Eventually.of_forall hH₁))]
  have hrm : Measurable (fun c => ∫ y, H (c,y) ∂ν) :=
    (hH.stronglyMeasurable.integral_prod_right (ν := ν)).measurable
  have hrb (c : B) : ‖∫ y, H (c,y) ∂ν‖ ≤ 1 := average_one _ (fun _ => hH₁ _)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  have hl : 0 ≤ L := (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _).trans hav
  rw [mul_pow,Real.sq_sqrt hl]
  refine (mean_sq μ hrm hrb).trans ?_
  have hleft : Integrable (fun c => ‖∫ y, H (c,y) ∂ν‖^2) μ := by
    refine Integrable.of_bound (hrm.norm.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards with c
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (hrb c)
  have hright : Integrable (fun p => ‖Function.uncurry W p‖^2) (μ.prod ν) := by
    refine Integrable.of_bound (hw.norm.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (hw₁ _ _)
  have h := integral_mono hleft (hright.integral_prod_left.const_mul (C^2)) hrow
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hav (sq_nonneg _))

end FiniteBorsuk.RealSharp
