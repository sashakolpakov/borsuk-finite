import FiniteBorsuk.RealSharpEmpirical

/-! The first transfer limit for every cylinder. Since its mass is
fixed in this passage, an arbitrary positive constant C in the
normalization C/N^d is allowed. No convergence of the omitted points
is required for this character identity. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped Classical
namespace FiniteBorsuk.RealSharp.System.Series
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] primeFact ambientMetric ambientMeas

namespace Sample

theorem masked_bound {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, ∀ (s : Sample) z,
      ‖(arcMask s.N z : ℂ) * kernel (s.empirical C) z‖ ≤ arcBound D z := by
  let A := (Sampling.sampleConstant 1 * (2 * 1 + 1)^2)^d
  have hA : 0 ≤ A := by unfold A Sampling.sampleConstant; positivity
  refine ⟨Real.sqrt A * C^2, ?_⟩
  rintro s ⟨χ,t⟩
  rw [s.empirical_kernel hC,arcBound,← center_den]
  let r := (centerEquiv χ).val
  change ‖(RealTransfer.Arc.mask s.N r t : ℂ) * Arc.boxSum s.N (s.weights C)
    (RealTransfer.Arc.point s.N r t)‖ ≤ _
  unfold RealTransfer.Arc.mask
  split
  next hm =>
    rw [Complex.ofReal_one,one_mul]
    let H := (r.den : ℝ) * (1 + ‖t‖)
    have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast r.den_pos) (le_add_of_nonneg_right (norm_nonneg _))
    have hpos : 0 < H := zero_lt_one.trans_le hH
    have hsq : (‖Arc.boxSum s.N (s.weights C) (RealTransfer.Arc.point s.N r t)‖ * H^3)^2 ≤
        A * C^4 := by
      rw [mul_pow, ← pow_mul, mul_comm]
      apply le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hH (show 3 * 2 ≤ d by have := d_ge; omega)) (sq_nonneg _))
      exact Arc.boxSum_arc s.pos (s.weights C) (s.weights_bound hC) s.box r t
        (RealTransfer.Arc.cell_subset s.N r hm)
    have h := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul hA, show C^4 = (C^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)] at h
    have he : ((r.den : ℝ)^3)⁻¹ * ((1 + ‖t‖)^3)⁻¹ = (H^3)⁻¹ := by
      rw [← mul_inv, ← mul_pow]
    change _ ≤ Real.sqrt A * C^2 * (((r.den : ℝ)^3)⁻¹ * ((1 + ‖t‖)^3)⁻¹)
    rw [he, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hpos _)).mpr h
  next =>
    rw [Complex.ofReal_zero,zero_mul,norm_zero]
    positivity

theorem masked_zero (s : Sample) {C : ℝ} (hC : 0 ≤ C) :
    (∫ z, (arcMask s.N z : ℂ) * kernel (s.empirical C) z ∂law) = 0 := by
  let k (z : Param) := (arcMask s.N z : ℂ) * kernel (s.empirical C) z
  let f := Arc.boxSum s.N (s.weights C)
  have hm : Measurable k :=
    (Complex.continuous_ofReal.measurable.comp (arcMask_measurable_helper s.N)).mul
      (kernel_measurable (s.empirical C))
  obtain ⟨D,hD⟩ := masked_bound hC
  have hi : Integrable k law :=
    (arcBound_integrable D).mono' hm.aestronglyMeasurable (Eventually.of_forall (hD s))
  have hc : Continuous f := Arc.boxSum_continuous _ _
  have hf : Integrable f (volume.restrict (Ico (0:ℝ) 1)) :=
    hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hz : (∫ θ in Ico (0:ℝ) 1, f θ) = 0 :=
    Arc.boxSum_integral_complex s.N _ (s.support C)
  have hp : Function.Periodic (fun θ => (f θ).im) 1 := by
    intro θ
    simp only [f,Arc.boxSum,Arc.phase_wave,Sampling.wave,
      AddCircle.coe_add,AddCircle.coe_period,add_zero]
  change (∫ z, k z ∂law) = 0
  have hre : (∫ z, (k z).re ∂law) = (∫ z, k z ∂law).re := integral_re hi
  have him : (∫ z, (k z).im ∂law) = (∫ z, k z ∂law).im := integral_im hi
  have hre' : (∫ θ in Ico (0:ℝ) 1, (f θ).re) = (∫ θ in Ico (0:ℝ) 1, f θ).re := integral_re hf
  have him' : (∫ θ in Ico (0:ℝ) 1, (f θ).im) = (∫ θ in Ico (0:ℝ) 1, f θ).im := integral_im hf
  apply Complex.ext
  · rw [← hre, RealTransfer.Arc.dissection_prod centerEquiv s.pos
      (Arc.boxSum_periodic s.N (s.weights C))
      (fun _ _ => (Complex.continuous_re.comp hc).integrableOn_Icc)
      (fun z => (k z).re) hi.re (fun χ t => by
        rw [show k (χ,t) = (arcMask s.N (χ,t):ℂ) * kernel (s.empirical C) (χ,t) from rfl,
          s.empirical_kernel hC,Complex.re_ofReal_mul];rfl),
      hre',hz,Complex.zero_re,mul_zero]
  · rw [← him, RealTransfer.Arc.dissection_prod centerEquiv s.pos hp
      (fun _ _ => (Complex.continuous_im.comp hc).integrableOn_Icc)
      (fun z => (k z).im) hi.im (fun χ t => by
        rw [show k (χ,t) = (arcMask s.N (χ,t):ℂ) * kernel (s.empirical C) (χ,t) from rfl,
          s.empirical_kernel hC,Complex.im_ofReal_mul];rfl),
      him',hz,Complex.zero_im,mul_zero]

end Sample

/-- Lemma 'circle'. Choose C=(ρ|D|)⁻¹ for a fixed positive-mass
cylinder, and take any independent sublists in the shell. The hypotheses
even allow arbitrary independent subsets of the whole box. -/
theorem circle (s : ℕ → Sample) (hs : Tendsto (fun n => (s n).N) atTop atTop)
    {C : ℝ} (hC : 0 ≤ C) {Q : FiniteMeasure Ambient}
    (h : Tendsto (fun n => (s n).empirical C) atTop (𝓝 Q)) : Zero Q := by
  obtain ⟨D,hD⟩ := Sample.masked_bound hC
  exact pass h (a := fun n z => arcMask (s n).N z)
    (fun z => by
      have ht : Tendsto (fun n => (arcMask (s n).N z:ℂ)) atTop (𝓝 ((1:ℝ):ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp ((arcMask_tendsto z).comp hs)
      rw [Complex.ofReal_one] at ht
      exact ht)
    (fun n => Complex.continuous_ofReal.measurable.comp (arcMask_measurable_helper _))
    (arcBound_integrable D) (fun n => hD (s n)) (fun n => (s n).masked_zero hC)

end FiniteBorsuk.RealSharp.System.Series
