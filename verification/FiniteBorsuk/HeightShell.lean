import LeanShadow.SphericalProjective
import FiniteBorsuk.HeightMeasure

/-!
Equal-radius perpendicular partners in the nine-dimensional annulus
of Section 7.1. All volumes in this file are ordinary Euclidean volumes.
-/
noncomputable section

open Set Metric MeasureTheory ShadowVerification ShadowVerification.Spherical
open scoped ENNReal

namespace FiniteBorsuk.Height

abbrev Direction := Sphere Space

private abbrev Radius := Ioi (0 : ℝ)
private def polar (p : Direction × Radius) : Space := p.2.val • p.1.val

private theorem polar_preserving :
    MeasurePreserving polar
      ((volume : Measure Space).toSphere.prod (Measure.volumeIoiPow 8)) volume := by
  have h := MeasurePreserving.symm (homeomorphUnitSphereProd Space).toMeasurableEquiv
    (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Space - 1 = 8 by simp [Space]] at h
  have hsub := measurePreserving_subtype_coe (μa := (volume : Measure Space))
    (measurableSet_singleton (0 : Space)).compl
  rw [restrict_compl_singleton] at hsub
  have he : polar = Subtype.val ∘ (homeomorphUnitSphereProd Space).symm := by
    funext p
    simp only [Function.comp_apply, homeomorphUnitSphereProd_symm_apply_coe, polar]
  rw [he]
  exact hsub.comp h

private def sectionAt (B : Set Space) (t : Radius) : Set Direction :=
  {x | t.val • x.val ∈ B}

private theorem section_norm (t : Radius) (x : Direction) :
    ‖t.val • x.val‖ = t.val := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos t.prop,
    mem_sphere_zero_iff_norm.mp x.prop, mul_one]

private theorem polar_volume {B : Set Space} (hB : MeasurableSet B) :
    volume B = ∫⁻ t, (volume : Measure Space).toSphere (sectionAt B t)
        ∂Measure.volumeIoiPow 8 := by
  rw [← polar_preserving.measure_preimage hB.nullMeasurableSet,
    Measure.prod_apply_symm (polar_preserving.measurable hB)]
  rfl

/-- Discarded directions avoid all orthogonal pairs. No antipodal
assumption is needed for the spherical cap theorem. -/
private theorem discarded_slice (G : Set Space) (t : Radius) :
    Avoids (sectionAt (G \ kept G) t) (sectionAt (G \ kept G) t) := by
  intro x hx y hy hxy
  exact hx.2 ⟨hx.1, t.val • y.val, hy.1, (section_norm t x).trans (section_norm t y).symm,
    by rw [real_inner_smul_left, real_inner_smul_right, hxy, mul_zero, mul_zero]⟩

private theorem unnormalize {A : Set Direction}
    (ha : area (volume : Measure Space) A ≤ alpha) :
    (volume : Measure Space).toSphere A ≤ ENNReal.ofReal alpha *
      (volume : Measure Space).toSphere univ := by
  let μ := (volume : Measure Space).toSphere
  have hn : μ univ ≠ 0 :=
    fun h => (volume : Measure Space).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)
  have hp : 0 < (μ univ).toReal := ENNReal.toReal_pos hn (measure_ne_top _ _)
  change ((μ univ)⁻¹ • μ : Measure Direction).real A ≤ alpha at ha
  rw [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← div_eq_inv_mul, div_le_iff₀ hp] at ha
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_toReal
    (measure_ne_top μ univ), ← ENNReal.ofReal_mul alpha_nonneg]
  exact ENNReal.ofReal_le_ofReal ha

theorem discarded_volume
    (cap : ∀ A : Set Direction, MeasurableSet A → Avoids A A →
      area (volume : Measure Space) A ≤ alpha)
    {G : Set Space} (hc : IsCompact G) (hs : G ⊆ shell) :
    volume.real (G \ kept G) ≤ alpha * V := by
  have hm := hc.measurableSet.diff (compact_kept hc).measurableSet
  have le : volume (G \ kept G) ≤ ENNReal.ofReal alpha * volume shell := by
    rw [polar_volume hm, polar_volume compact_shell.measurableSet,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    by_cases ht : t.val ∈ Icc (1/2 : ℝ) 1
    · have all : sectionAt shell t = univ := by
        exact eq_univ_of_forall fun x => (show ‖t.val • x.val‖ ∈ Icc (1/2 : ℝ) 1 by
          rw [section_norm]; exact ht)
      rw [all]
      apply unnormalize
      apply cap _ _ (discarded_slice G t)
      exact ((measurable_const (a := t.val)).smul (measurable_subtype_coe (p := fun x : Space => x ∈ Metric.sphere (0 : Space) 1))) hm
    · have none : sectionAt (G \ kept G) t = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have h : ‖t.val • x.val‖ ∈ Icc (1/2 : ℝ) 1 := hs hx.1
        exact ht ((section_norm t x) ▸ h)
      simp [none]
  have l := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (compact_shell.measure_ne_top (μ := volume))) le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal alpha_nonneg] at l

end FiniteBorsuk.Height
