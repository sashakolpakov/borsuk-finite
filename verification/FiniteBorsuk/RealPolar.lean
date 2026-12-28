import FiniteBorsuk.RealLaws

/-!
# Polar integration on the nine-dimensional lattice shell

The grid lives in a product of real lines. The map to Euclidean space
preserves product volume and identifies the defining quadratic form
with the square of the Euclidean norm. In polar coordinates, restricting
to the shell restricts the radius alone.
-/

noncomputable section

open MeasureTheory Filter Set WithLp ShadowVerification.Spherical
open FiniteBorsuk.RealCap
open scoped Classical

namespace FiniteBorsuk.RealTransfer.System

def shell : Set (Fin 9 → ℝ) :=
  {x | 1 ≤ 4 * ∑ i, (x i)^2 ∧ ∑ i, (x i)^2 ≤ 1}

theorem shell_bound {x : Fin 9 → ℝ} (hx : x ∈ shell) (i : Fin 9) : |x i| ≤ 1 := by
  have h : (x i)^2 ≤ 1 := le_trans
    (Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    hx.2
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem shell_iff (x : Fin 9 → ℝ) :
    x ∈ shell ↔ ‖toLp 2 x‖ ∈ Icc (1 / 2 : ℝ) 1 := by
  have he : ‖toLp 2 x‖ ^ 2 = ∑ i, (x i)^2 := by
    simpa only [ofLp_toLp, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (toLp 2 x)
  have hn := norm_nonneg (toLp 2 x)
  simp only [shell, mem_ofPred_eq, mem_Icc, ← he]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> nlinarith

private theorem shell_preimage :
    shell = (fun x : Fin 9 → ℝ => ‖toLp 2 x‖) ⁻¹' Icc (1 / 2 : ℝ) 1 :=
  Set.ext shell_iff

theorem shell_closed : IsClosed shell := by
  rw [shell_preimage]
  exact isClosed_Icc.preimage (PiLp.continuous_toLp 2 (fun _ : Fin 9 => ℝ)).norm

theorem shell_measurable : MeasurableSet shell := shell_closed.measurableSet

theorem shell_compact : IsCompact shell := by
  refine (isCompact_closedBall (0 : Fin 9 → ℝ) 1).of_isClosed_subset shell_closed ?_
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => by rw [Real.norm_eq_abs]; exact shell_bound hx i

theorem shell_finite : volume shell ≠ ⊤ := shell_compact.measure_ne_top

theorem shell_null : volume (frontier shell) = 0 := by
  have hn (r : ℝ) : volume {x : Fin 9 → ℝ | ‖toLp 2 x‖ = r} = 0 := by
    rw [show {x : Fin 9 → ℝ | ‖toLp 2 x‖ = r} =
      (toLp 2) ⁻¹' Metric.sphere (0 : E) r from
        Set.ext fun _ => mem_sphere_zero_iff_norm.symm]
    rw [(PiLp.volume_preserving_toLp (Fin 9)).measure_preimage
      (Metric.isClosed_sphere.measurableSet.nullMeasurableSet), Measure.addHaar_sphere]
  rw [shell_preimage]
  apply measure_mono_null
    ((PiLp.continuous_toLp 2 (fun _ : Fin 9 => ℝ)).norm.frontier_preimage_subset _)
  rw [frontier_Icc (by norm_num)]
  exact measure_union_null (hn _) (hn _)

private abbrev positiveRadii := Ioi (0 : ℝ)
private abbrev band := (Subtype.val : positiveRadii → ℝ) ⁻¹' Icc (1 / 2 : ℝ) 1

/-- Inverse polar coordinates followed by the map to raw real tuples. -/
private def unpack (p : S × positiveRadii) : Fin 9 → ℝ := fun i => p.2.val * p.1.val i

private theorem unpack_eq :
    unpack = (ofLp : E → Fin 9 → ℝ) ∘ Subtype.val ∘ (homeomorphUnitSphereProd E).symm := by
  funext p
  simp only [Function.comp_apply, homeomorphUnitSphereProd_symm_apply_coe]
  rfl

private theorem unpack_preserving :
    MeasurePreserving unpack
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow 8)) volume := by
  have h := MeasurePreserving.symm (homeomorphUnitSphereProd E).toMeasurableEquiv
    (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ E - 1 = 8 by simp [E]] at h
  have hsub := measurePreserving_subtype_coe (μa := (volume : Measure E))
    (measurableSet_singleton (0 : E)).compl
  rw [restrict_compl_singleton] at hsub
  rw [unpack_eq]
  exact (PiLp.volume_preserving_ofLp (Fin 9)).comp (hsub.comp h)

private theorem unpack_embedding : MeasurableEmbedding unpack := by
  rw [unpack_eq]
  exact (MeasurableEquiv.toLp 2 (Fin 9 → ℝ)).symm.measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comp
      (homeomorphUnitSphereProd E).symm.measurableEmbedding)

private theorem unpack_shell : unpack ⁻¹' shell = univ ×ˢ band := by
  ext p
  have h : ‖toLp 2 (unpack p)‖ = p.2.val := by
    rw [unpack_eq]
    simp only [Function.comp_apply, homeomorphUnitSphereProd_symm_apply_coe, toLp_ofLp]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.prop,
      mem_sphere_zero_iff_norm.mp p.1.prop, mul_one]
  simp only [mem_preimage, shell_iff, h, mem_prod, mem_univ, true_and, band]

private theorem unpack_restricted :
    MeasurePreserving unpack
      ((volume : Measure E).toSphere.prod ((Measure.volumeIoiPow 8).restrict band))
      (volume.restrict shell) := by
  have h := unpack_preserving.restrict_preimage shell_measurable
  rw [unpack_shell, ← Measure.prod_restrict, Measure.restrict_univ] at h
  exact h

private theorem band_integral (f : ℝ → ℝ) :
    (∫ r in band, f r.val ∂Measure.volumeIoiPow 8) =
      radiusMass 8 * ∫ r, f r ∂(radii 8 : Measure ℝ) := by
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ positiveRadii :=
    fun _ hr => (by norm_num : (0 : ℝ) < 1 / 2).trans_le hr.1
  have h := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0 : ℝ)))).restrict_preimage
      (measurableSet_Icc (a := (1 / 2 : ℝ)) (b := 1))
  rw [Measure.restrict_restrict_of_subset hsub] at h
  have hb : MeasurableSet band := measurable_subtype_coe measurableSet_Icc
  have hm : Measurable (fun r : positiveRadii => ENNReal.ofReal (r.val ^ 8)) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  rw [integral_radii, mul_div_cancel₀ _ (radiusMass_pos 8).ne',
    Measure.volumeIoiPow, restrict_withDensity hb,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ (h.integral_comp (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
    (fun x => x^8 * f x))
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    simp only [ENNReal.toReal_ofReal (pow_nonneg r.prop.le 8), smul_eq_mul]

private theorem shell_integral (g : (Fin 9 → ℝ) → ℝ) (hg : Continuous g) :
    (∫ x in shell, g x) = radiusMass 8 *
      ∫ u : S, ∫ r, g (fun i => r * u.val i) ∂(radii 8 : Measure ℝ)
        ∂(volume : Measure E).toSphere := by
  have hi : IntegrableOn g shell := hg.continuousOn.integrableOn_compact shell_compact
  have hc := (unpack_restricted.integrable_comp_emb unpack_embedding).mpr hi
  change Integrable (fun p => g (unpack p)) _ at hc
  rw [← unpack_restricted.integral_comp unpack_embedding g, integral_prod _ hc,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u =>
    band_integral (fun r => g (fun i => r * u.val i)))

theorem shell_volume_eq :
    volume.real shell = radiusMass 8 * (volume : Measure E).toSphere.real univ := by
  simpa [Measure.real, integral_const] using shell_integral (fun _ => 1) continuous_const

theorem shell_vol : 0 < volume.real shell := by
  rw [shell_volume_eq]
  apply mul_pos (radiusMass_pos 8)
  exact ENNReal.toReal_pos
    (fun h => (volume : Measure E).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h))
    (measure_ne_top _ _)

private theorem polar_integrable (g : (Fin 9 → ℝ) → ℝ) (hg : Continuous g) :
    Integrable (fun y : S × ℝ => g (fun i => y.2 * y.1.val i))
      ((probability (volume : Measure E)).prod (radii 8 : Measure ℝ)) := by
  have hc : Continuous (fun y : S × ℝ => g (fun i => y.2 * y.1.val i)) := by
    refine hg.comp (continuous_pi fun i => continuous_snd.mul ?_)
    exact (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_fst)
  have hi := hc.continuousOn.integrableOn_compact
    (μ := (probability (volume : Measure E)).prod (radii 8 : Measure ℝ))
    ((isCompact_univ (X := S)).prod (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)))
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_eq_self_of_ae_mem (radii_ae 8)] at hi
  exact hi

/-- Uniform product volume on the shell decomposes into independent angular
probability and the radial density proportional to the eighth power. -/
theorem polar_shell (g : (Fin 9 → ℝ) → ℝ) (hg : Continuous g) :
    (∫ x in shell, g x) / volume.real shell =
      ∫ y : S × ℝ, g (fun i => y.2 * y.1.val i)
        ∂(probability (volume : Measure E)).prod (radii 8 : Measure ℝ) := by
  rw [shell_integral g hg, shell_volume_eq, integral_prod _ (polar_integrable g hg),
    probability, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    mul_div_mul_left _ _ (radiusMass_pos 8).ne', div_eq_inv_mul]
  rfl

end FiniteBorsuk.RealTransfer.System
