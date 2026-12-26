module

public import FiniteBorsuk.RealRadii
public import FiniteBorsuk.HurwitzRiemann
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# From the angular cap inequality to the quaternionic annulus

The volume law on the annulus in real dimension twenty has radial
exponent 19. Fourier inversion in four dimensions changes the exponent
to 15 at each endpoint. A set of zero incidence projects, after
discarding null radial sections, to a set of zero angular incidence.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open FiniteBorsuk.RealTransfer.System (radiusMass radiusMass_pos radii radii_ac integral_radii)

namespace FiniteBorsuk.Hurwitz.Radial

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Attach an independent radial sample to each angular endpoint. -/
def attach (z : (S × S) × (T × T)) : (S × T) × (S × T) :=
  ((z.1.1, z.2.1), (z.1.2, z.2.2))

theorem measurable_attach : Measurable (attach (S := S) (T := T)) :=
  (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)

def paired (κ : Measure (S × S)) (ν : Measure T) : Measure ((S × T) × (S × T)) :=
  (κ.prod (ν.prod ν)).map attach

instance (κ : Measure (S × S)) [IsProbabilityMeasure κ]
    (ν : Measure T) [IsProbabilityMeasure ν] : IsProbabilityMeasure (paired κ ν) :=
  (Measure.isProbabilityMeasure_map_iff measurable_attach.aemeasurable).mpr inferInstance

/-- Only absolute continuity of the volume marginal with respect to the
incidence marginal is needed. Both may have nonconstant densities. -/
theorem cap_prod (σ : Measure S) [IsProbabilityMeasure σ] (κ : Measure (S × S))
    (μ ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hac : μ ≪ ν)
    {α : ℝ} (hcap : ∀ A : Set S, MeasurableSet A → κ (A ×ˢ A) = 0 → σ.real A ≤ α)
    (E : Set (S × T)) (hE : MeasurableSet E) (hz : paired κ ν (E ×ˢ E) = 0) :
    (σ.prod μ).real E ≤ α := by
  let A := {x | 0 < ν (Prod.mk x ⁻¹' E)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (measurable_measure_prodMk_left hE)
  have hn : κ (A ×ˢ A) = 0 := by
    rw [paired, Measure.map_apply measurable_attach (hE.prod hE)] at hz
    refine measure_mono_null ?_ (ae_iff.mp (Measure.measure_ae_null_of_prod_null hz))
    intro p hp h
    change ν.prod ν ((Prod.mk p.1 ⁻¹' E) ×ˢ (Prod.mk p.2 ⁻¹' E)) = 0 at h
    rw [Measure.prod_prod] at h
    exact mul_ne_zero (ne_of_gt hp.1) (ne_of_gt hp.2) h
  refine le_trans ?_ (hcap A hA hn)
  apply ENNReal.toReal_mono (measure_ne_top σ A)
  rw [Measure.prod_apply hE, ← lintegral_indicator_one hA]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    exact prob_le_one
  · rw [Set.indicator_of_notMem hx]
    exact (hac (nonpos_iff_eq_zero.mp (not_lt.mp hx))).le

abbrev volumeLaw (σ : Measure S) := σ.prod (radii 19 : Measure ℝ)
abbrev incidenceLaw (κ : Measure (S × S)) := paired κ (radii 15 : Measure ℝ)

/-- The measurable-set cap hypothesis in `quaternionic_from_slices`. -/
theorem cap (σ : Measure S) [IsProbabilityMeasure σ] (κ : Measure (S × S))
    (hcap : ∀ A : Set S, MeasurableSet A → κ (A ×ˢ A) = 0 → σ.real A ≤ 5 / 256) :
    ∀ E : Set (S × ℝ), MeasurableSet E → incidenceLaw κ (E ×ˢ E) = 0 →
      (volumeLaw σ).real E ≤ 5 / 256 :=
  cap_prod σ κ _ _ (radii_ac 19 15) hcap

/-- Jacobian conversion at one endpoint. -/
theorem radius_change (f : ℝ → ℝ) :
    (∫ r, f r / r^4 ∂(radii 19 : Measure ℝ)) =
      (radiusMass 15 / radiusMass 19) * ∫ r, f r ∂(radii 15 : Measure ℝ) := by
  rw [integral_radii, integral_radii]
  have he : (∫ r in Set.Icc (1 / 2 : ℝ) 1, r ^ 19 * (f r / r ^ 4)) =
      ∫ r in Set.Icc (1 / 2 : ℝ) 1, r ^ 15 * f r := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hp : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    field_simp
  rw [he]
  field_simp [(radiusMass_pos 15).ne', (radiusMass_pos 19).ne']

/-- Both Jacobian factors are absorbed into the independent incidence radii. -/
theorem pair_change (f : ℝ → ℝ → ℝ) :
    (∫ r, ∫ s, f r s / (r*s)^4 ∂(radii 19 : Measure ℝ) ∂(radii 19 : Measure ℝ)) =
      (radiusMass 15 / radiusMass 19)^2 *
        ∫ r, ∫ s, f r s ∂(radii 15 : Measure ℝ) ∂(radii 15 : Measure ℝ) := by
  have h (r : ℝ) : (∫ s, f r s / (r*s)^4 ∂(radii 19 : Measure ℝ)) =
      (radiusMass 15 / radiusMass 19) * ((∫ s, f r s ∂(radii 15 : Measure ℝ)) / r^4) := by
    simp_rw [mul_pow, mul_comm (r ^ 4), ← div_div]
    rw [integral_div, radius_change, mul_div_assoc]
  simp_rw [h]
  rw [integral_const_mul, radius_change, sq, mul_assoc]

end FiniteBorsuk.Hurwitz.Radial

namespace FiniteBorsuk.Hurwitz.Lattice

open Set WithLp Radial
open FiniteBorsuk.RealTransfer.System (radii_ae)

abbrev S := Metric.sphere (0 : E) 1

/-- Rotation-invariant angular probability in real dimension twenty. -/
def angular : Measure S :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

instance : IsProbabilityMeasure angular := by
  constructor
  rw [angular, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => (volume : Measure E).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h))
    (measure_ne_top _ _)

def polarLaw : ProbabilityMeasure (S × ℝ) := ⟨volumeLaw angular, inferInstance⟩

def fromPolar (y : S × ℝ) : Axis → ℝ := fun i => y.2 * y.1.val i

theorem continuous_fromPolar : Continuous fromPolar :=
  continuous_pi fun i => continuous_snd.mul <|
    (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_fst)

private abbrev positiveRadii := Ioi (0 : ℝ)
private abbrev band := (Subtype.val : positiveRadii → ℝ) ⁻¹' Icc (1 / 2 : ℝ) 1

/-- Inverse polar coordinates followed by the map to raw real tuples. -/
private def unpack (p : S × positiveRadii) : Axis → ℝ := fun i => p.2.val * p.1.val i

private theorem unpack_eq :
    unpack = (ofLp : E → Axis → ℝ) ∘ Subtype.val ∘ (homeomorphUnitSphereProd E).symm := by
  funext p
  simp only [Function.comp_apply, homeomorphUnitSphereProd_symm_apply_coe]
  rfl

private theorem unpack_preserving :
    MeasurePreserving unpack
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow 19)) volume := by
  have h := MeasurePreserving.symm (homeomorphUnitSphereProd E).toMeasurableEquiv
    (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ E - 1 = 19 by simp [E, Axis]] at h
  have hsub := measurePreserving_subtype_coe (μa := (volume : Measure E))
    (measurableSet_singleton (0 : E)).compl
  rw [restrict_compl_singleton] at hsub
  rw [unpack_eq]
  exact (PiLp.volume_preserving_ofLp Axis).comp (hsub.comp h)

private theorem unpack_embedding : MeasurableEmbedding unpack := by
  rw [unpack_eq]
  exact (MeasurableEquiv.toLp 2 (Axis → ℝ)).symm.measurableEmbedding.comp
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
      ((volume : Measure E).toSphere.prod ((Measure.volumeIoiPow 19).restrict band))
      (volume.restrict shell) := by
  have h := unpack_preserving.restrict_preimage shell_measurable
  rw [unpack_shell, ← Measure.prod_restrict, Measure.restrict_univ] at h
  exact h

private theorem band_integral (f : ℝ → ℝ) :
    (∫ r in band, f r.val ∂Measure.volumeIoiPow 19) =
      radiusMass 19 * ∫ r, f r ∂(radii 19 : Measure ℝ) := by
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ positiveRadii :=
    fun _ hr => (by norm_num : (0 : ℝ) < 1 / 2).trans_le hr.1
  have h := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0 : ℝ)))).restrict_preimage
      (measurableSet_Icc (a := (1 / 2 : ℝ)) (b := 1))
  rw [Measure.restrict_restrict_of_subset hsub] at h
  have hb : MeasurableSet band := measurable_subtype_coe measurableSet_Icc
  have hm : Measurable (fun r : positiveRadii => ENNReal.ofReal (r.val ^ 19)) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  rw [integral_radii, mul_div_cancel₀ _ (radiusMass_pos 19).ne',
    Measure.volumeIoiPow, restrict_withDensity hb,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ (h.integral_comp (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
    (fun x => x^19 * f x))
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    simp only [ENNReal.toReal_ofReal (pow_nonneg r.prop.le 19), smul_eq_mul]

private theorem shell_integral (g : (Axis → ℝ) → ℝ) (hg : Continuous g) :
    (∫ x in shell, g x) = radiusMass 19 *
      ∫ u : S, ∫ r, g (fun i => r * u.val i) ∂(radii 19 : Measure ℝ)
        ∂(volume : Measure E).toSphere := by
  have hi : IntegrableOn g shell := hg.continuousOn.integrableOn_compact shell_compact
  have hc := (unpack_restricted.integrable_comp_emb unpack_embedding).mpr hi
  change Integrable (fun p => g (unpack p)) _ at hc
  rw [← unpack_restricted.integral_comp unpack_embedding g, integral_prod _ hc,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u =>
    band_integral (fun r => g (fun i => r * u.val i)))

theorem shell_volume_eq :
    volume.real shell = radiusMass 19 * (volume : Measure E).toSphere.real univ := by
  simpa [Measure.real, integral_const] using shell_integral (fun _ => 1) continuous_const

private theorem polar_integrable (g : (Axis → ℝ) → ℝ) (hg : Continuous g) :
    Integrable (fun y : S × ℝ => g (fromPolar y))
      (angular.prod (radii 19 : Measure ℝ)) := by
  have hi := (hg.comp continuous_fromPolar).continuousOn.integrableOn_compact
    (μ := angular.prod (radii 19 : Measure ℝ))
    ((isCompact_univ (X := S)).prod (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)))
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_eq_self_of_ae_mem (radii_ae 19)] at hi
  exact hi

/-- Uniform product volume on the shell decomposes into independent angular
probability and the radial density proportional to the nineteenth power. -/
theorem polar_shell (g : (Axis → ℝ) → ℝ) (hg : Continuous g) :
    (∫ x in shell, g x) / volume.real shell =
      ∫ y : S × ℝ, g (fromPolar y) ∂(polarLaw : Measure (S × ℝ)) := by
  change _ = ∫ y : S × ℝ, g (fromPolar y) ∂angular.prod (radii 19 : Measure ℝ)
  rw [shell_integral g hg, shell_volume_eq, integral_prod _ (polar_integrable g hg),
    angular, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    mul_div_mul_left _ _ (radiusMass_pos 19).ne', div_eq_inv_mul]
  rfl

/-- The cap input on the polar presentation of the lattice shell. -/
theorem polar_cap (κ : Measure (S × S))
    (hcap : ∀ A : Set S, MeasurableSet A → κ (A ×ˢ A) = 0 → angular.real A ≤ 5 / 256) :
    ∀ E : Set (S × ℝ), MeasurableSet E → incidenceLaw κ (E ×ˢ E) = 0 →
      (polarLaw : Measure (S × ℝ)).real E ≤ 5 / 256 :=
  cap angular κ hcap

end FiniteBorsuk.Hurwitz.Lattice
