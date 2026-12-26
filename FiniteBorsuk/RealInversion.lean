import FiniteBorsuk.RealLatitude
import FiniteBorsuk.Plancherel

/-!
# Scalar Fourier inversion for the normalized shell

Substitution u = rsa converts the latitude integral into an inverse
Fourier transform. At zero the Jacobian changes each power-eight
radius law to a power-seven law, with the two mass ratios canceled
by the square of the scale.
-/

noncomputable section
open MeasureTheory Set Filter FourierTransform Real
open scoped Classical RealInnerProductSpace

namespace FiniteBorsuk.RealTransfer.System

def oscillatory (H : ℝ × ℝ × ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, ∫ a : ℝ,
    Complex.exp (2 * Real.pi * Complex.I * t * ((p.1 * p.2 * a : ℝ) : ℂ)) *
      (H (p.1, p.2, a) : ℂ) * (latWeight a : ℂ) ∂volume
      ∂(radii 8 : Measure ℝ).prod (radii 8 : Measure ℝ)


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
  ∫ p, (sectionValue H p u : ℂ) ∂pairLaw 8

variable {H : ℝ × ℝ × ℝ → ℝ}

private theorem section_measurable (hm : Measurable H) :
    Measurable (Function.uncurry (sectionValue H)) := by
  have hw := latWeight_continuous.measurable
  unfold Function.uncurry sectionValue
  fun_prop

private theorem section_bound (hb : ∀ z, |H z| ≤ 1) (p : ℝ × ℝ)
    (hp : 1 / 4 ≤ p.1 * p.2) (u : ℝ) : ‖sectionValue H p u‖ ≤ 8 := by
  have hd : 0 < p.1 * p.2 := by linarith
  have hw (x : ℝ) : latWeight x ≤ 2 := by
    have hh : max (1 - x ^ 2) 0 ≤ 1 := max_le (by nlinarith [sq_nonneg x]) zero_le_one
    have h := pow_le_pow_left₀ (le_max_right _ _) hh 3
    unfold latWeight
    linarith
  rw [sectionValue, Real.norm_eq_abs, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul,
    abs_of_nonneg (latWeight_nonneg _)]
  exact (mul_le_of_le_one_left (latWeight_nonneg _) (hb _)).trans
    ((hw _).trans (by linarith))

private theorem section_zero (H : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hp : 1 / 4 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ 1) {u : ℝ} (hu : u ∉ Icc (-1 : ℝ) 1) :
    sectionValue H p u = 0 := by
  have hd : 0 < p.1 * p.2 := by linarith [hp.1]
  have ha : u / (p.1 * p.2) ∉ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
    exact fun h => hu ⟨by linarith [h.1, hp.2], by linarith [h.2, hp.2]⟩
  simp [sectionValue, latWeight_outside ha]

private theorem density_integrable (hm : Measurable H) (hb : ∀ z, |H z| ≤ 1) :
    Integrable (Function.uncurry (sectionValue H)) ((pairLaw 8).prod volume) := by
  have hi : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ => (8 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_ne_top)
  refine (hi.comp_snd (pairLaw 8)).mono' (section_measurable hm).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (pair_ae 8)] with p hp
  by_cases h : p.2 ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem h]
    exact section_bound hb p.1 hp.1 p.2
  · rw [indicator_of_notMem h, Function.uncurry_apply_pair, section_zero H p.1 hp h, norm_zero]

private theorem density_continuous (hm : Measurable H) (hb : ∀ z, |H z| ≤ 1)
    (hc : ∀ r s, Continuous (fun a => H (r, s, a))) :
    Continuous (scalarDensity H) := by
  unfold scalarDensity
  refine continuous_of_dominated (bound := fun _ => 8) ?_ ?_ (integrable_const _) ?_
  · intro u
    have h := (section_measurable hm).comp (measurable_id.prodMk (measurable_const (a := u)))
    exact (Complex.continuous_ofReal.measurable.comp h).aestronglyMeasurable
  · intro u
    filter_upwards [pair_ae 8] with p hp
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
  have hi : Integrable (Function.uncurry K) ((pairLaw 8).prod volume) := by
    refine hI.norm.mono' ?_ ?_
    · have hm' := (section_measurable hm)
      have he : Continuous (fun z : (ℝ × ℝ) × ℝ => (fourierChar ⟪z.2, t⟫ : ℂ)) := by
        exact continuous_subtype_val.comp (continuous_fourierChar.comp
          (continuous_snd.inner continuous_const))
      exact (he.measurable.mul
        (Complex.continuous_ofReal.measurable.comp hm')).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        simp [K, Function.uncurry, Circle.norm_smul]
  trans ∫ p, ∫ u, K p u ∂volume ∂pairLaw 8
  · apply integral_congr_ae
    filter_upwards [pair_ae 8] with p hp
    exact one_change H t p (by linarith [hp.1])
  · rw [integral_integral_swap hi, Real.fourierInv_eq]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      simp only [K, scalarDensity, Circle.smul_def, smul_eq_mul, integral_const_mul]

private theorem inversion_zero (hm : Measurable H) (hb : ∀ z, |H z| ≤ 1)
    (hc : ∀ r s, Continuous (fun a => H (r, s, a))) (hi : Integrable (oscillatory H)) :
    (∫ t, oscillatory H t) = scalarDensity H 0 := by
  have hI : Integrable (fun z : (ℝ × ℝ) × ℝ => (sectionValue H z.1 z.2 : ℂ))
      ((pairLaw 8).prod volume) := (density_integrable hm hb).ofReal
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
    (∫ s, f s / s ∂(radii 8 : Measure ℝ)) =
      (radiusMass 7 / radiusMass 8) * ∫ s, f s ∂(radii 7 : Measure ℝ) := by
  rw [integral_radii, integral_radii]
  have h : (∫ s in Icc (1 / 2 : ℝ) 1, s ^ 8 * (f s / s)) =
      ∫ s in Icc (1 / 2 : ℝ) 1, s ^ 7 * f s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs' : 0 < s := by linarith [hs.1]
    rw [show 8 = 7 + 1 from rfl, pow_succ, mul_assoc, mul_div_cancel₀ _ hs'.ne']
  rw [h]
  have h₇ := (radiusMass_pos 7).ne'
  have h₈ := (radiusMass_pos 8).ne'
  field_simp

private theorem density_zero (hm : Measurable H) (hb : ∀ z, |H z| ≤ 1) :
    scalarDensity H 0 =
      ((35 / 32 * (radiusMass 7 / radiusMass 8) ^ 2 *
        (∫ p : ℝ × ℝ, H (p.1, p.2, 0) ∂pairLaw 7) : ℝ) : ℂ) := by
  have hi : Integrable (fun p => sectionValue H p 0) (pairLaw 8) := by
    refine Integrable.of_bound ?_ 8 ?_
    · exact ((section_measurable hm).comp
        (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))).aestronglyMeasurable
    · exact (pair_ae 8).mono fun p hp => section_bound hb p hp.1 0
  have hi' : Integrable (fun p : ℝ × ℝ => H (p.1, p.2, 0)) (pairLaw 7) := by
    refine Integrable.of_bound (hm.comp (by fun_prop)).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _
  rw [scalarDensity, integral_complex_ofReal, integral_prod _ hi, integral_prod _ hi']
  congr 1
  have h (r : ℝ) : (∫ s, sectionValue H (r,s) 0 ∂(radii 8 : Measure ℝ)) =
      ((35 / 32) * (radiusMass 7 / radiusMass 8)) *
        ((∫ s, H (r,s,0) ∂(radii 7 : Measure ℝ)) / r) := by
    have he (s : ℝ) : sectionValue H (r,s) 0 =
        ((35 / 32) / r) * (H (r,s,0) / s) := by
      simp only [sectionValue, zero_div, latWeight_zero]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    simp_rw [he]
    rw [integral_const_mul, radius_change (fun s => H (r,s,0))]
    ring
  simp_rw [h]
  rw [integral_const_mul, radius_change (fun r => ∫ s, H (r,s,0) ∂(radii 7 : Measure ℝ))]
  ring

/-- Fourier inversion at zero for the latitude integral with independent
radial variables. Only continuity in latitude is used. -/
theorem radial_inversion (H : ℝ × ℝ × ℝ → ℝ) (hm : Measurable H)
    (hb : ∀ z, |H z| ≤ 1) (hc : ∀ r s, Continuous (fun a => H (r,s,a)))
    (hi : Integrable (oscillatory H)) :
    (scale : ℂ)^2 * (∫ t, oscillatory H t) =
      ((∫ p : ℝ × ℝ, H (p.1,p.2,0) ∂(radii 7 : Measure ℝ).prod (radii 7 : Measure ℝ)) : ℂ) := by
  rw [inversion_zero hm hb hc hi, density_zero hm hb, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← mul_assoc, ← mul_assoc, scale_cancel, one_mul]
  exact (integral_complex_ofReal (f := fun p : ℝ × ℝ => H (p.1, p.2, 0)) (μ := pairLaw 7)).symm

end FiniteBorsuk.RealTransfer.System
