module

public import FiniteBorsuk.HurwitzRadon
public import FiniteBorsuk.HurwitzSection

/-!
# Inversion of the quaternionic annulus section

The annulus cutoff is discontinuous only on its boundary spheres.
At zero in the first quaternion coordinate these become two null
spheres in the sixteen-dimensional tail. Consequently almost every
section is continuous at the inversion point.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Lattice.SectionIntegral

open FiniteBorsuk.Hurwitz.Lattice.Frame
open FiniteBorsuk.RealTransfer.System (radii_ae)
open MeasureTheory Filter Topology Set Metric
open scoped Classical Quaternion

variable {F G : E → ℝ}

theorem sectionValue_measurable (hF : Continuous F) (hG : Continuous G) :
    Measurable (Function.uncurry (sectionValue F G)) := by
  have hj : Continuous (fun p : Params × Arch => join p.2 p.1.2.2) :=
    continuous_join.comp (continuous_snd.prodMk continuous_fst.snd.snd)
  have hf : Continuous (fun p : Params × Arch =>
      F (rotate p.1.2.1 (p.1.1 • (axis 0).val))) :=
    hF.comp (continuous_rotate.comp (continuous_fst.snd.fst.prodMk
      (continuous_fst.fst.smul continuous_const)))
  have hg : Continuous (fun p : Params × Arch => G (rotate p.1.2.1 (join p.2 p.1.2.2))) :=
    hG.comp (continuous_rotate.comp (continuous_fst.snd.fst.prodMk hj))
  change Measurable (fun p : Params × Arch => sectionValue F G p.1 p.2)
  simp only [sectionValue, indicator_apply]
  exact Measurable.ite (hj.measurable annulus_measurable)
    (Complex.continuous_ofReal.comp (hf.mul hg)).measurable measurable_const

theorem sectionValue_bound (hf : ∀ x, |F x| ≤ 1) (hg : ∀ x, |G x| ≤ 1)
    (p : Params) (z : Arch) : ‖sectionValue F G p z‖ ≤ 1 := by
  unfold sectionValue
  by_cases h : join z p.2.2 ∈ annulus
  · rw [indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (hf _)
  · rw [indicator_of_notMem h, norm_zero]
    exact zero_le_one

theorem sectionValue_support (F G : E → ℝ) (p : Params) (z : Arch) (hz : 1 < ‖z‖) :
    sectionValue F G p z = 0 := by
  apply indicator_of_notMem
  intro h
  have h₁ : ‖join z p.2.2‖ ≤ 1 := h.2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [join_norm] at h₂
  nlinarith [sq_nonneg ‖p.2.2‖]

private theorem tail_boundary :
    ∀ᵐ w ∂tailLaw, join 0 w ∉ frontier annulus := by
  refine ae_restrict_of_ae ?_
  have he (r : ℝ) : ∀ᵐ w : Tail ∂volume, w ∉ sphere (0 : Tail) r :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume _ _)
  filter_upwards [he (1/2), he 1] with w h₁ h₂
  intro hw
  have hu : ‖join 0 w‖ ∈ frontier (Icc (1/2 : ℝ) 1) :=
    continuous_norm.frontier_preimage_subset _ hw
  rw [join_zero_norm, frontier_Icc (by norm_num)] at hu
  rcases hu with h|h
  · exact h₁ (mem_sphere_zero_iff_norm.mpr h)
  · exact h₂ (mem_sphere_zero_iff_norm.mpr h)

theorem sectionValue_continuousAt (F : E → ℝ) (hG : Continuous G) :
    ∀ᵐ p ∂law, ContinuousAt (sectionValue F G p) 0 := by
  have ha : ∀ᵐ p ∂law, join 0 p.2.2 ∉ frontier annulus :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae tail_boundary)
  filter_upwards [ha] with p hp
  have h : Continuous (fun x => (↑(F (rotate p.2.1 (p.1 • (axis 0).val)) *
      G (rotate p.2.1 x)) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (hG.comp (rotate p.2.1).continuous))
  have hj : Continuous (fun z => join z p.2.2) :=
    continuous_join.comp (continuous_id.prodMk continuous_const)
  exact (h.continuousOn.continuousAt_indicator hp).comp (f := fun z => join z p.2.2)
    hj.continuousAt

theorem section_inversion (F G : E → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ x, |F x| ≤ 1) (hg : ∀ x, |G x| ≤ 1) (k : Arch → ℂ) (hk : Integrable k)
    (he : ∀ t, k t = ∫ p, ∫ z : Arch,
      Lattice.phase (Arc.e.symm t) (Arc.e.symm (p.1 • z)) * sectionValue F G p z ∂volume ∂law) :
    (∫ t, k t) = ∫ p, ((p.1:ℂ)^4)⁻¹ * sectionValue F G p 0 ∂law :=
  inversion_scaled law Prod.fst measurable_fst (Measure.quasiMeasurePreserving_fst.ae
    (radii_ae 19)) (sectionValue F G) (sectionValue_measurable hF hG)
    (sectionValue_bound hf hg) (sectionValue_support F G)
    (sectionValue_continuousAt F hG) k hk he

end FiniteBorsuk.Hurwitz.Lattice.SectionIntegral
