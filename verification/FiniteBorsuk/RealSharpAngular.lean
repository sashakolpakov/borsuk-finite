import FiniteBorsuk.RealSharpMajor
import LeanShadow.AngularNormalization
import LeanShadow.OrthogonalIncidence
import LeanShadow.OrthogonalFrame
import LeanShadow.SphericalRotation

/-!
# The scalar product of two independent uniform directions

The polar angle carries power d−2 of sine.
The substitution a = cos θ removes one factor of sine, leaving the
density proportional to the (d−3)-rd power of √(1 − a²) on [−1,1].
-/

noncomputable section
open MeasureTheory Set Real ShadowVerification.Spherical ShadowVerification.SphericalAngularMeasure
open scoped Classical ENNReal RealInnerProductSpace

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

def lat (p : Angle × Angle) : ℝ := inner ℝ (p.1.val : Eucl) p.2.val

def latWeight (a : ℝ) : ℝ := height * sqrt (1 - a ^ 2) ^ (d-3)

theorem lat_continuous : Continuous lat := by
  unfold lat
  fun_prop

theorem latWeight_continuous : Continuous latWeight := by
  unfold latWeight
  fun_prop

theorem latWeight_nonneg (a : ℝ) : 0 ≤ latWeight a := by
  exact mul_nonneg height_pos.le (pow_nonneg (sqrt_nonneg _) _)

theorem latWeight_zero : latWeight 0 = height := by
  norm_num [latWeight]

theorem latWeight_le (a : ℝ) : latWeight a ≤ height := by
  have hl : sqrt (1 - a ^ 2) ≤ 1 := by
    rw [sqrt_le_iff]
    exact ⟨zero_le_one,by nlinarith [sq_nonneg a]⟩
  exact mul_le_of_le_one_right height_pos.le (pow_le_one₀ (sqrt_nonneg _) hl)

theorem latWeight_outside {a : ℝ} (ha : a ∉ Ioo (-1 : ℝ) 1) :
    latWeight a = 0 := by
  have h : 1 - a ^ 2 ≤ 0 := by
    rw [mem_Ioo, not_and_or] at ha
    rcases ha with h | h <;> push Not at h <;> nlinarith
  have hn : d - 3 ≠ 0 := by have := d_ge; omega
  simp [latWeight,sqrt_eq_zero_of_nonpos h,zero_pow hn]

private theorem angular_weight_one :
    (angularIntegral (d-2) (fun _ => 1))⁻¹ = ENNReal.ofReal height := by
  rw [ShadowVerification.AngularNormalization.angularIntegral_one,
    ← ENNReal.ofReal_inv_of_pos (ShadowVerification.CapFunctions.sinPrimitive_pos _ _ pi_pos le_rfl)]
  rfl

private theorem angular_weight (f : ℝ → ℝ≥0∞) :
    (angularIntegral (d-2) (fun _ => 1))⁻¹ * angularIntegral (d-2) f =
      ∫⁻ a, ENNReal.ofReal (latWeight a) * f a := by
  let F := fun a => ENNReal.ofReal (latWeight a) * f a
  have hI : (∫⁻ a, F a) = ∫⁻ a in Ioo (-1 : ℝ) 1, F a := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun a => ?_
    by_cases h : a ∈ Ioo (-1 : ℝ) 1
    · exact (indicator_of_mem h F).symm
    · rw [indicator_of_notMem h]
      simp [F, latWeight_outside h]
  have hcos : cos '' Ioo 0 π = Ioo (-1 : ℝ) 1 :=
    cosPartialHomeomorph.image_source_eq_target
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := cos) (f' := fun θ => -sin θ) (s := Ioo 0 π) measurableSet_Ioo
    (fun θ _ => (hasDerivAt_cos θ).hasDerivWithinAt) cosPartialHomeomorph.injOn F
  rw [hcos] at hchange
  refine Eq.trans ?_ hI.symm
  rw [hchange, angular_weight_one, angularIntegral,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le
  dsimp only [F, latWeight]
  rw [abs_neg, abs_of_nonneg hs, ← sin_sq, sqrt_sq hs,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul height_pos.le,
    ← ENNReal.ofReal_mul hs]
  rw [show d-2 = (d-3)+1 by have := d_ge; omega,pow_succ]
  ring_nf

/-- Exact latitude law for independent probability directions in general dimension. -/
theorem lat_law :
    Measure.map lat ((probability (volume : Measure Eucl)).prod (probability (volume : Measure Eucl))) =
      (volume : Measure ℝ).withDensity (fun a => ENNReal.ofReal (latWeight a)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf lat_continuous.measurable,
    lintegral_prod (fun a => f (lat a)) (hf.comp lat_continuous.measurable).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ latWeight_continuous.measurable.ennreal_ofReal hf]
  have h (a : Angle) : (∫⁻ b : Angle, f (lat (a, b)) ∂probability (volume : Measure Eucl)) =
      (angularIntegral (d-2) (fun _ => 1))⁻¹ * angularIntegral (d-2) f := by
    simpa [lat, Eucl] using lintegral_coordinate (volume : Measure Eucl) (by simpa [Eucl] using
      (show 1 < d from lt_of_lt_of_le (by decide) d_ge)) a f hf
  simp only [h, lintegral_const, measure_univ, mul_one, Pi.mul_apply]
  exact angular_weight f

end FiniteBorsuk.RealSharp.System
end

/-!
# Scalar Fourier inversion for the normalized shell

Substitution u = rsa converts the latitude integral into an inverse
Fourier transform. At zero the Jacobian changes each power-(d−1)
radius law to a power-(d−2) law, with the two mass ratios canceled
by the square of the scale.
-/

noncomputable section
open MeasureTheory Set Filter FourierTransform Real
open scoped Classical RealInnerProductSpace

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

def oscillatory (H : ℝ × ℝ × ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, ∫ a : ℝ,
    Complex.exp (2 * Real.pi * Complex.I * t * ((p.1 * p.2 * a : ℝ) : ℂ)) *
      (H (p.1, p.2, a) : ℂ) * (latWeight a : ℂ) ∂volume
      ∂(radii (d-1) : Measure ℝ).prod (radii (d-1) : Measure ℝ)


private abbrev pairLaw (k : ℕ) := (radii k : Measure ℝ).prod (radii k : Measure ℝ)

private theorem pair_ae (k : ℕ) :
    ∀ᵐ p ∂pairLaw k, (1 / 4 : ℝ) ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ 1 := by
  have h₁ : ∀ᵐ p ∂pairLaw k, p.1 ∈ Icc (1 / 2 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (radii_ae k)
  have h₂ : ∀ᵐ p ∂pairLaw k, p.2 ∈ Icc (1 / 2 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (radii_ae k)
  filter_upwards [h₁, h₂] with p hp hq
  constructor
  · nlinarith [hp.1, hq.1]
  · nlinarith [hp.1, hp.2, hq.2]

private def sectionValue (H : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  H (p.1, p.2, u / (p.1 * p.2)) * latWeight (u / (p.1 * p.2)) / (p.1 * p.2)

private def scalarDensity (H : ℝ × ℝ × ℝ → ℝ) (u : ℝ) : ℂ :=
  ∫ p, (sectionValue H p u : ℂ) ∂pairLaw (d-1)

variable {H : ℝ × ℝ × ℝ → ℝ}

private theorem section_measurable (hm : Measurable H) :
    Measurable (Function.uncurry (sectionValue H)) := by
  have hw := latWeight_continuous.measurable
  unfold Function.uncurry sectionValue
  fun_prop

private theorem section_bound (hb : ∀ z, |H z| ≤ 1) (p : ℝ × ℝ)
    (hp : 1 / 4 ≤ p.1 * p.2) (u : ℝ) : ‖sectionValue H p u‖ ≤ 4 * height := by
  have hd : 0 < p.1 * p.2 := by linarith
  rw [sectionValue, Real.norm_eq_abs, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul,
    abs_of_nonneg (latWeight_nonneg _)]
  exact (mul_le_of_le_one_left (latWeight_nonneg _) (hb _)).trans
    ((latWeight_le _).trans (by nlinarith only [mul_le_mul_of_nonneg_right hp height_pos.le]))

private theorem section_zero (H : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hp : 1 / 4 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ 1) {u : ℝ} (hu : u ∉ Icc (-1 : ℝ) 1) :
    sectionValue H p u = 0 := by
  have hd : 0 < p.1 * p.2 := by linarith [hp.1]
  have ha : u / (p.1 * p.2) ∉ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
    exact fun h => hu ⟨by linarith [h.1, hp.2], by linarith [h.2, hp.2]⟩
  simp [sectionValue, latWeight_outside ha]

private theorem density_integrable (hm : Measurable H) (hb : ∀ z, |H z| ≤ 1) :
    Integrable (Function.uncurry (sectionValue H)) ((pairLaw (d-1)).prod volume) := by
  have hi : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ => (4 * height : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_ne_top)
  refine (hi.comp_snd (pairLaw (d-1))).mono' (section_measurable hm).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (pair_ae (d-1))] with p hp
  by_cases h : p.2 ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem h]
    exact section_bound hb p.1 hp.1 p.2
  · rw [indicator_of_notMem h, Function.uncurry_apply_pair, section_zero H p.1 hp h, norm_zero]

private theorem density_continuous (hm : Measurable H) (hb : ∀ z, |H z| ≤ 1)
    (hc : ∀ r s, Continuous (fun a => H (r, s, a))) :
    Continuous (scalarDensity H) := by
  unfold scalarDensity
  refine continuous_of_dominated (bound := fun _ => 4 * height) ?_ ?_ (integrable_const _) ?_
  · intro u
    have h := (section_measurable hm).comp (measurable_id.prodMk (measurable_const (a := u)))
    exact (Complex.continuous_ofReal.measurable.comp h).aestronglyMeasurable
  · intro u
    filter_upwards [pair_ae (d-1)] with p hp
    rw [Complex.norm_real]
    exact section_bound hb p hp.1 u
  · refine Eventually.of_forall fun p => ?_
    exact Complex.continuous_ofReal.comp
      ((((hc p.1 p.2).comp (continuous_id.div_const _)).mul
        (latWeight_continuous.comp (continuous_id.div_const _))).div_const _)

private theorem one_change (H : ℝ × ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ)
    (hp : 0 < p.1 * p.2) :
    (∫ a : ℝ, Complex.exp (2 * π * Complex.I * t * ((p.1 * p.2 * a : ℝ) : ℂ)) *
      (H (p.1, p.2, a) : ℂ) * (latWeight a : ℂ)) =
    ∫ u : ℝ, (fourierChar ⟪u, t⟫) • (sectionValue H p u : ℂ) := by
  let F := fun a : ℝ => Complex.exp (2 * π * Complex.I * t * ((p.1 * p.2 * a : ℝ) : ℂ)) *
    (H (p.1, p.2, a) : ℂ) * (latWeight a : ℂ)
  trans ∫ u : ℝ, F (u / (p.1 * p.2)) / ((p.1 * p.2 : ℝ) : ℂ)
  · rw [integral_div, Measure.integral_comp_div F, abs_of_pos hp, Complex.real_smul,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [F, sectionValue]
    rw [mul_div_cancel₀ _ hp.ne', Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, Real.inner_apply]
    push_cast
    ring_nf

private theorem oscillatory_eq (hm : Measurable H) (hb : ∀ z, |H z| ≤ 1) :
    oscillatory H = 𝓕⁻ (scalarDensity H) := by
  funext t
  have hI := density_integrable hm hb
  let K := fun p : ℝ × ℝ => fun u : ℝ =>
    (fourierChar ⟪u, t⟫) • (sectionValue H p u : ℂ)
  have hi : Integrable (Function.uncurry K) ((pairLaw (d-1)).prod volume) := by
    refine hI.norm.mono' ?_ ?_
    · have hm' := (section_measurable hm)
      have he : Continuous (fun z : (ℝ × ℝ) × ℝ => (fourierChar ⟪z.2, t⟫ : ℂ)) := by
        exact continuous_subtype_val.comp (continuous_fourierChar.comp
          (continuous_snd.inner continuous_const))
      exact (he.measurable.mul
        (Complex.continuous_ofReal.measurable.comp hm')).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        simp [K, Function.uncurry, Circle.norm_smul]
  trans ∫ p, ∫ u, K p u ∂volume ∂pairLaw (d-1)
  · apply integral_congr_ae
    filter_upwards [pair_ae (d-1)] with p hp
    exact one_change H t p (by linarith [hp.1])
  · rw [integral_integral_swap hi, Real.fourierInv_eq]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      simp only [K, scalarDensity, Circle.smul_def, smul_eq_mul, integral_const_mul]

private theorem inversion_zero (hm : Measurable H) (hb : ∀ z, |H z| ≤ 1)
    (hc : ∀ r s, Continuous (fun a => H (r, s, a))) (hi : Integrable (oscillatory H)) :
    (∫ t, oscillatory H t) = scalarDensity H 0 := by
  have hI : Integrable (fun z : (ℝ × ℝ) × ℝ => (sectionValue H z.1 z.2 : ℂ))
      ((pairLaw (d-1)).prod volume) := (density_integrable hm hb).ofReal
  have hu : Integrable (scalarDensity H) := hI.integral_prod_right
  rw [oscillatory_eq hm hb] at hi ⊢
  have hF : Integrable (𝓕 (scalarDensity H)) := by
    have hneg : Integrable (fun t : ℝ => 𝓕⁻ (scalarDensity H) (-t)) :=
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving.integrable_comp_of_integrable hi
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hneg
  have h := hu.fourier_fourierInv_eq hF ((density_continuous hm hb hc).continuousAt (x := 0))
  simpa only [Real.fourier_eq, inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
    using h

private theorem radius_change (f : ℝ → ℝ) :
    (∫ s, f s / s ∂(radii (d-1) : Measure ℝ)) =
      (radiusMass (d-2) / radiusMass (d-1)) * ∫ s, f s ∂(radii (d-2) : Measure ℝ) := by
  rw [integral_radii, integral_radii]
  have h : (∫ s in Icc (1 / 2 : ℝ) 1, s ^ (d-1) * (f s / s)) =
      ∫ s in Icc (1 / 2 : ℝ) 1, s ^ (d-2) * f s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs' : 0 < s := by linarith [hs.1]
    rw [show (d-1) = (d-2) + 1 by have := d_ge; omega, pow_succ, mul_assoc, mul_div_cancel₀ _ hs'.ne']
  rw [h]
  have h₇ := (radiusMass_pos (d-2)).ne'
  have h₈ := (radiusMass_pos (d-1)).ne'
  field_simp

private theorem density_zero (hm : Measurable H) (hb : ∀ z, |H z| ≤ 1) :
    scalarDensity H 0 =
      ((height * (radiusMass (d-2) / radiusMass (d-1)) ^ 2 *
        (∫ p : ℝ × ℝ, H (p.1, p.2, 0) ∂pairLaw (d-2)) : ℝ) : ℂ) := by
  have hi : Integrable (fun p => sectionValue H p 0) (pairLaw (d-1)) := by
    refine Integrable.of_bound ?_ (4 * height) ?_
    · exact ((section_measurable hm).comp
        (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))).aestronglyMeasurable
    · exact (pair_ae (d-1)).mono fun p hp => section_bound hb p hp.1 0
  have hi' : Integrable (fun p : ℝ × ℝ => H (p.1, p.2, 0)) (pairLaw (d-2)) := by
    refine Integrable.of_bound (hm.comp (by fun_prop)).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _
  rw [scalarDensity, integral_complex_ofReal, integral_prod _ hi, integral_prod _ hi']
  congr 1
  have h (r : ℝ) : (∫ s, sectionValue H (r,s) 0 ∂(radii (d-1) : Measure ℝ)) =
      (height * (radiusMass (d-2) / radiusMass (d-1))) *
        ((∫ s, H (r,s,0) ∂(radii (d-2) : Measure ℝ)) / r) := by
    have he (s : ℝ) : sectionValue H (r,s) 0 =
        (height / r) * (H (r,s,0) / s) := by
      simp only [sectionValue, zero_div, latWeight_zero]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    simp_rw [he]
    rw [integral_const_mul, radius_change (fun s => H (r,s,0))]
    ring
  simp_rw [h]
  rw [integral_const_mul, radius_change (fun r => ∫ s, H (r,s,0) ∂(radii (d-2) : Measure ℝ))]
  ring

/-- Fourier inversion at zero for the latitude integral with independent
radial variables. Only continuity in latitude is used. -/
theorem radial_inversion (H : ℝ × ℝ × ℝ → ℝ) (hm : Measurable H)
    (hb : ∀ z, |H z| ≤ 1) (hc : ∀ r s, Continuous (fun a => H (r,s,a)))
    (hi : Integrable (oscillatory H)) :
    (scale : ℂ)^2 * (∫ t, oscillatory H t) =
      ((∫ p : ℝ × ℝ, H (p.1,p.2,0) ∂(radii (d-2) : Measure ℝ).prod (radii (d-2) : Measure ℝ)) : ℂ) := by
  rw [inversion_zero hm hb hc hi, density_zero hm hb, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← mul_assoc, ← mul_assoc, scale_cancel, one_mul]
  exact (integral_complex_ofReal (f := fun p : ℝ × ℝ => H (p.1, p.2, 0)) (μ := pairLaw (d-2))).symm

end FiniteBorsuk.RealSharp.System
end

/-!
# Angular disintegration by simultaneous Haar rotation

A pair of unit vectors is classified up to rotations and reflections by
its inner product. Haar averaging over that orbit gives a continuous
function of the inner product even for bounded measurable marks. We
prove continuity by translation in L² on the rotation group and descent
through the continuous orbit map to the sphere.
-/

noncomputable section
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

open MeasureTheory Filter Topology ShadowVerification ShadowVerification.Spherical
open FiniteBorsuk.RealSharp ShadowVerification.OrthogonalHaar
open scoped Classical

private def clipLatitude (a : ℝ) := (Set.projIcc (-1 : ℝ) 1 (by norm_num) a).val

private lemma clip_of_abs {a : ℝ} (ha : |a| ≤ 1) : clipLatitude a = a := by
  unfold clipLatitude
  rw [Set.projIcc_of_mem _ (show a ∈ Set.Icc (-1 : ℝ) 1 from abs_le.mp ha)]

private lemma norm_sphere (x : Angle) : ‖(x : Eucl)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

/-- Representative on the signed latitude, extended constantly past
both poles. -/
def latitudePoint (a : ℝ) : Angle :=
  ⟨clipLatitude a • (axis 0 : Eucl) + Real.sqrt (1 - clipLatitude a ^ 2) • (axis 1 : Eucl), by
    have ha : clipLatitude a ∈ Set.Icc (-1 : ℝ) 1 :=
      (Set.projIcc (-1 : ℝ) 1 (by norm_num) a).property
    have h : 0 ≤ 1 - clipLatitude a ^ 2 := by nlinarith [ha.1, ha.2]
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, axes_orthogonal,
      norm_smul, norm_smul, norm_sphere, norm_sphere, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one, sq_abs, sq_abs, Real.sq_sqrt h]
    ring⟩

theorem continuous_latitudePoint : Continuous latitudePoint := by
  have hc : Continuous clipLatitude := continuous_subtype_val.comp continuous_projIcc
  apply Continuous.subtype_mk
  exact (hc.smul continuous_const).add
    ((continuous_const.sub (hc.pow 2)).sqrt.smul continuous_const)

theorem latitudePoint_zero : latitudePoint 0 = axis 1 := by
  apply Subtype.ext
  simp [latitudePoint, clip_of_abs (show |(0:ℝ)| ≤ 1 by simp)]

theorem latitudePoint_inner {a : ℝ} (ha : |a| ≤ 1) :
    inner ℝ (axis 0 : Eucl) (latitudePoint a : Eucl) = a := by
  simp only [latitudePoint, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_sphere, axes_orthogonal, clip_of_abs ha, one_pow, mul_one, mul_zero, add_zero]

def angularAverage (f g : Angle → ℝ) (a : ℝ) : ℝ :=
  ∫ R, f (rotate R (axis 0)) * g (rotate R (latitudePoint a)) ∂haar Eucl

private abbrev Rot := OrthogonalHaar.Group Eucl

private theorem continuous_orbit (x : Angle) : Continuous (fun R : Rot => rotate R x) :=
  rotate_continuous.comp (continuous_id.prodMk continuous_const)

private theorem on_orbits (f g : Angle → ℝ) (x y : Angle) :
    (∫ R, f (rotate R x) * g (rotate R y) ∂haar Eucl) =
      angularAverage f g (inner ℝ (x : Eucl) (y : Eucl)) := by
  have h : |inner ℝ (x : Eucl) (y : Eucl)| ≤ 1 := by
    simpa only [norm_sphere, mul_one] using abs_real_inner_le_norm (x : Eucl) (y : Eucl)
  obtain ⟨T, hx, hy⟩ := OrthogonalFrame.exists_pair_of_inner_eq
    (axis 0) (latitudePoint (inner ℝ (x : Eucl) (y : Eucl))) x y (latitudePoint_inner h)
  have he := integral_mul_right_eq_self (μ := haar Eucl)
    (fun R => f (rotate R (axis 0)) *
      g (rotate R (latitudePoint (inner ℝ (x : Eucl) (y : Eucl))))) T
  simpa only [rotate_mul, hx, hy, angularAverage] using he

theorem angularAverage_measurable {f g : Angle × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z : ℝ × ℝ × ℝ =>
      angularAverage (fun x => f (x,z.1)) (fun y => g (y,z.2.1)) z.2.2) := by
  let F (z : ℝ × ℝ × ℝ) (R : Rot) :=
    f (rotate R (axis 0), z.1) * g (rotate R (latitudePoint z.2.2), z.2.1)
  have hm : Measurable (Function.uncurry F) :=
    (hf.comp (((continuous_orbit _).comp continuous_snd).prodMk continuous_fst.fst).measurable).mul
      (hg.comp ((rotate_continuous.comp (continuous_snd.prodMk
        (continuous_latitudePoint.comp continuous_fst.snd.snd))).prodMk
        continuous_fst.snd.fst).measurable)
  exact (hm.stronglyMeasurable.integral_prod_right (f := F) (ν := haar Eucl)).measurable

private theorem translate_continuous (F G : Rot → ℝ) (hF : MemLp F 2 (haar Eucl))
    (hG : MemLp G 2 (haar Eucl)) :
    Continuous (fun T : Rot => ∫ R, F R * G (R*T) ∂haar Eucl) := by
  let τ (T : Rot) : C(Rot, Rot) := ⟨(· * T), continuous_mul_const T⟩
  have hτ : Continuous τ := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.mul continuous_fst
  have hmp (T : Rot) : MeasurePreserving (τ T) (haar Eucl) (haar Eucl) :=
    measurePreserving_mul_right (haar Eucl) T
  let u := hF.toLp F
  let v := hG.toLp G
  have hc : Continuous (fun T => Lp.compMeasurePreserving (τ T) (hmp T) v) :=
    continuous_const.compMeasurePreservingLp hτ hmp (by norm_num)
  have hi : Continuous (fun T => inner ℝ u (Lp.compMeasurePreserving (τ T) (hmp T) v)) :=
    continuous_const.inner hc
  refine hi.congr fun T => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  have he := (Lp.coeFn_compMeasurePreserving v (hmp T)).trans
    ((hmp T).quasiMeasurePreserving.ae_eq_comp hG.coeFn_toLp)
  filter_upwards [hF.coeFn_toLp, he] with R hr hr'
  rw [Real.inner_apply, hr']
  exact congrArg (fun t => t * G (R*T)) hr

variable {f g : Angle → ℝ} (hf : Measurable f) (hg : Measurable g)
  (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1)

include hf hg hf1 hg1 in
theorem angularAverage_continuous : Continuous (angularAverage f g) := by
  let orbit (R : Rot) := rotate R (axis 0)
  have ho : Continuous orbit := continuous_orbit _
  have hsur : Function.Surjective orbit := fun x =>
    (exists_exchange (axis 0) x).imp fun _ h => h.1
  let H := fun y : Angle => ∫ R, f (orbit R) * g (rotate R y) ∂haar Eucl
  have hH : Continuous H := by
    apply (ho.isClosedMap.isQuotientMap ho hsur).continuous_iff.mpr
    refine translate_continuous (f ∘ orbit) (g ∘ orbit) ?_ ?_
    · exact MemLp.of_bound (hf.comp ho.measurable).aestronglyMeasurable 1
        (Eventually.of_forall fun R => (Real.norm_eq_abs _).trans_le (hf1 _))
    · exact MemLp.of_bound (hg.comp ho.measurable).aestronglyMeasurable 1
        (Eventually.of_forall fun R => (Real.norm_eq_abs _).trans_le (hg1 _))
  exact hH.comp continuous_latitudePoint

theorem angularAverage_bound (_hf : Measurable f) (_hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) (a : ℝ) : |angularAverage f g a| ≤ 1 := by
  have h (R : Rot) : ‖f (rotate R (axis 0)) * g (rotate R (latitudePoint a))‖ ≤ 1 := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 _)).trans (hg1 _)
  simpa only [angularAverage, Real.norm_eq_abs, probReal_univ, one_mul, mul_one] using
    norm_integral_le_of_norm_le_const (μ := haar Eucl) (Eventually.of_forall h)

include hf hg in
theorem angularAverage_zero (_hf1 : ∀ x, |f x| ≤ 1) (_hg1 : ∀ x, |g x| ≤ 1) :
    angularAverage f g 0 =
      ∫ p, f p.1 * g p.2 ∂OrthogonalIncidence.measure (axis 0) (axis 1) := by
  have hm : Measurable (fun p : Angle × Angle => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  unfold angularAverage OrthogonalIncidence.measure
  rw [latitudePoint_zero, integral_map
    (OrthogonalIncidence.frame_continuous _ _).measurable.aemeasurable hm.aestronglyMeasurable]
  rfl


private abbrev sphereProb := probability (volume : Measure Eucl)
private abbrev pairProb := sphereProb.prod sphereProb

private def actPair (R : Rot) (p : Angle × Angle) := (rotate R p.1, rotate R p.2)

private theorem average_rotation (H : Angle × Angle → ℂ) (hH : Measurable H)
    {C : ℝ} (hb : ∀ p, ‖H p‖ ≤ C) :
    (∫ p, H p ∂pairProb) = ∫ p, ∫ R, H (actPair R p) ∂haar Eucl ∂pairProb := by
  have hm (R : Rot) : MeasurePreserving (actPair R) pairProb pairProb :=
    (SphericalRotation.measurePreserving_rotate volume R).prod
      (SphericalRotation.measurePreserving_rotate volume R)
  have he (R : Rot) : (∫ p, H (actPair R p) ∂pairProb) = ∫ p, H p ∂pairProb := by
    have h := integral_map (μ := pairProb) (hm R).measurable.aemeasurable
      hH.aestronglyMeasurable
    rw [(hm R).map_eq] at h
    exact h.symm
  have ha : Continuous (Function.uncurry actPair) :=
    (rotate_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (rotate_continuous.comp (continuous_fst.prodMk continuous_snd.snd))
  have hi : Integrable (Function.uncurry (fun R p => H (actPair R p)))
      ((haar Eucl).prod pairProb) :=
    Integrable.of_bound (hH.comp ha.measurable).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hb _)
  rw [← integral_integral_swap hi]
  simp_rw [he]
  simp

include hf hg hf1 hg1 in
/-- Simultaneous rotation retains every test of the inner product.
The remaining angular factor is the continuous orbit average. -/
theorem angularAverage_integral (k : ℝ → ℂ) (hk : Continuous k) :
    (∫ p : Angle × Angle, k (inner ℝ p.1.val p.2.val) * (f p.1 : ℂ) * (g p.2 : ℂ)
      ∂(probability (volume : Measure Eucl)).prod (probability (volume : Measure Eucl))) =
    ∫ p : Angle × Angle, k (inner ℝ p.1.val p.2.val) * angularAverage f g (inner ℝ p.1.val p.2.val)
      ∂(probability (volume : Measure Eucl)).prod (probability (volume : Measure Eucl)) := by
  let K := fun p : Angle × Angle => k (inner ℝ p.1.val p.2.val)
  let H := fun p : Angle × Angle => K p * (f p.1 : ℂ) * (g p.2 : ℂ)
  have hK : Continuous K :=
    hk.comp ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))
  have hH : Measurable H :=
    (hK.measurable.mul (Complex.measurable_ofReal.comp (hf.comp measurable_fst))).mul
      (Complex.measurable_ofReal.comp (hg.comp measurable_snd))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hb (p : Angle × Angle) : ‖H p‖ ≤ C := by
    unfold H
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (by positivity) (hg1 _)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hf1 _)).trans (hC p (Set.mem_univ _)))
  refine (average_rotation H hH hb).trans ?_
  apply integral_congr_ae
  filter_upwards with p
  rw [← on_orbits, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with R
  simp only [H, K, actPair, rotate_inner, Complex.ofReal_mul, mul_assoc]

end FiniteBorsuk.RealSharp.System
end

/-!
# The angular contribution to the oscillatory integral

Reorder the two radial variables outside the two directions. On the
support of their law, the coordinates in the compact cube are the
actual rescaled coordinates. For fixed radii the phase only sees the
inner product of the two directions. Its latitude law supplies the
one-dimensional density used in Fourier inversion.
-/

noncomputable section

open MeasureTheory Filter Topology ShadowVerification.Spherical
open scoped Classical

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

private abbrev directions := probability (volume : Measure Eucl)
private abbrev radiusLaw : Measure ℝ := radii (d-1)

private theorem group_radii (F : (Angle × ℝ) × Angle × ℝ → ℂ) (hf : Measurable F)
    (hb : ∀ x, ‖F x‖ ≤ 1) :
    (∫ y, ∫ x, F (x,y) ∂angularLaw ∂angularLaw) =
      ∫ p : ℝ × ℝ, ∫ q : Angle × Angle, F ((q.1,p.1),(q.2,p.2))
        ∂directions.prod directions ∂radiusLaw.prod radiusLaw := by
  unfold angularLaw
  have h := repack directions radiusLaw
  refine (integral_prod_symm F (integrable_unit hf hb)).symm.trans ?_
  refine (integro_swap h hf).symm.trans ?_
  exact integral_prod_symm _ (integrable_unit (hf.comp h.measurable) (fun _ => hb _))

private theorem lat_integral (k : ℝ → ℂ) (hk : Measurable k) :
    (∫ q : Angle × Angle, k (lat q) ∂directions.prod directions) =
      ∫ a : ℝ, k a * (latWeight a : ℂ) := by
  have hm : Measurable (fun a => ENNReal.ofReal (latWeight a)) :=
    latWeight_continuous.measurable.ennreal_ofReal
  unfold directions
  rw [← integral_map lat_continuous.measurable.aemeasurable hk.aestronglyMeasurable,
    lat_law, integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [ENNReal.toReal_ofReal (latWeight_nonneg a), Complex.real_smul, mul_comm]

private theorem pointOf_dot {r s : ℝ} (hr : r ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) (u v : Angle) :
    pointOf (u,r) ⬝ᵥ pointOf (v,s) = r * s * lat (u,v) := by
  rw [pointOf_eq (y := (u,r)) hr, pointOf_eq (y := (v,s)) hs]
  rw [lat, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (r • u.val.ofLp) ⬝ᵥ (s • v.val.ofLp) = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

private def angularIntegrand (f g : Angle × ℝ → ℝ) (t : ℝ) (p : (Angle × ℝ) × Angle × ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t * (pointOf p.1 ⬝ᵥ pointOf p.2 : ℝ)) *
    (f p.1 : ℂ) * (g p.2 : ℂ)

private theorem angularIntegrand_measurable {f g : Angle × ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (t : ℝ) : Measurable (angularIntegrand f g t) := by
  have h : Continuous (fun p : (Angle × ℝ) × Angle × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * t * (pointOf p.1 ⬝ᵥ pointOf p.2 : ℝ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((pointOf_continuous.comp continuous_fst).dotProduct
        (pointOf_continuous.comp continuous_snd))))
  exact (h.measurable.mul (Complex.continuous_ofReal.measurable.comp (hf.comp measurable_fst))).mul
    (Complex.continuous_ofReal.measurable.comp (hg.comp measurable_snd))

private theorem angularIntegrand_bound {f g : Angle × ℝ → ℝ}
    (hb : ∀ x, |f x| ≤ 1) (hg1 : ∀ y, |g y| ≤ 1)
    (t : ℝ) (p : (Angle × ℝ) × Angle × ℝ) : ‖angularIntegrand f g t p‖ ≤ 1 := by
  simp [angularIntegrand, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg1 _)).trans (hb _)

/-- The average over the two directions at a fixed pair of radii. -/
private theorem direction_integral {f g : Angle → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ y, |g y| ≤ 1) (k : ℝ → ℂ) (hk : Continuous k) :
    (∫ q : Angle × Angle, k (lat q) * (f q.1 : ℂ) * (g q.2 : ℂ) ∂directions.prod directions) =
      ∫ a : ℝ, k a * (angularAverage f g a : ℂ) * (latWeight a : ℂ) := by
  refine (angularAverage_integral hf hg hf1 hg1 k hk).trans ?_
  exact lat_integral (fun a => k a * (angularAverage f g a : ℂ))
    (hk.mul (Complex.continuous_ofReal.comp
      (angularAverage_continuous hf hg hf1 hg1))).measurable

/-- Disintegrate the weighted pair integral at a scalar Fourier parameter.
Both directional weights may be merely measurable. -/
theorem angular_oscillation (f g : Angle × ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, |f x| ≤ 1) (hg1 : ∀ y, |g y| ≤ 1) (t : ℝ) :
    (∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
      (f x : ℂ) * (g y : ℂ) ∂angularLaw ∂angularLaw) =
    oscillatory (fun z : ℝ × ℝ × ℝ =>
      angularAverage (fun x => f (x,z.1)) (fun y => g (y,z.2.1)) z.2.2) t := by
  refine (group_radii (angularIntegrand f g t) (angularIntegrand_measurable hf hg t)
    (angularIntegrand_bound hb hg1 t)).trans ?_
  unfold oscillatory
  apply integral_congr_ae
  have hr : ∀ᵐ p ∂radiusLaw.prod radiusLaw, p.1 ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (radii_ae (d-1))
  have hs : ∀ᵐ p ∂radiusLaw.prod radiusLaw, p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (radii_ae (d-1))
  filter_upwards [hr, hs] with p hp hp'
  let k (a : ℝ) := Complex.exp (2 * Real.pi * Complex.I * t * ((p.1 * p.2 * a : ℝ) : ℂ))
  have hk : Continuous k :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have h₁ : Measurable (fun x => f (x,p.1)) := hf.comp (measurable_id.prodMk measurable_const)
  have h₂ : Measurable (fun y => g (y,p.2)) := hg.comp (measurable_id.prodMk measurable_const)
  refine Eq.trans ?_ (direction_integral h₁ h₂ (fun x => hb (x,p.1)) (fun y => hg1 (y,p.2)) k hk)
  apply integral_congr_ae
  filter_upwards with q
  simp only [angularIntegrand, pointOf_dot hp hp', k]

end FiniteBorsuk.RealSharp.System
end
