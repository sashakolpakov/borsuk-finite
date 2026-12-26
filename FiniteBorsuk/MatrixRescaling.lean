module

public import FiniteBorsuk.MatrixWeights
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Moving a compact matrix domain to the unit box

The factor in the pushforward of Lebesgue measure cancels against the
normalizing volume. The rescaled set stays compact, has null frontier
and avoids zero whenever the original set has those properties.
-/

@[expose] public noncomputable section

open MeasureTheory Module
open scoped ENNReal

namespace FiniteBorsuk.MatrixModel.Gauss

variable {k ℓ : ℕ} {K S : Set (Fin k × Fin ℓ → ℝ)} {R : ℝ}

/-- Inverse dilation carries the normalized restriction to the normalized
restriction on the rescaled domain. -/
theorem uniform_scale (hK : IsCompact K) (hp : 0 < volume K) (hR : 0 < R)
    (hs : MeasurableSet S) (he : ∀ x, x ∈ S ↔ R • x ∈ K) :
    MeasurePreserving (fun x => R⁻¹ • x) (uniform K) (uniform S) := by
  let f (x : Fin k × Fin ℓ → ℝ) := R⁻¹ • x
  let d := ENNReal.ofReal |((R⁻¹) ^ finrank ℝ (Fin k × Fin ℓ → ℝ))⁻¹|
  have hf : Measurable f := measurable_const_smul _
  have hfk : f ⁻¹' S = K := by
    ext x
    rw [Set.mem_preimage, he, show f x = R⁻¹ • x from rfl, smul_inv_smul₀ hR.ne']
  have hvol : volume K = d * volume S := by
    rw [← hfk]
    exact Measure.addHaar_preimage_smul volume (inv_ne_zero hR.ne') S
  have hc : (volume K)⁻¹ * d = (volume S)⁻¹ := by
    apply ENNReal.eq_inv_of_mul_eq_one_left
    rw [mul_assoc, ← hvol, ENNReal.inv_mul_cancel hp.ne' hK.measure_lt_top.ne]
  have hm : (volume.restrict K).map f = d • volume.restrict S := by
    rw [← hfk, ← Measure.restrict_map hf hs]
    unfold f
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hR.ne'), Measure.restrict_smul]
  refine ⟨hf, ?_⟩
  change (uniform K).map f = uniform S
  rw [uniform, uniform, Measure.map_smul _ hf.aemeasurable, hm, smul_smul, hc]

/-- The geometric and measure conditions for sampling in the unit box. -/
theorem scaled_region (hK : IsCompact K) (hp : 0 < volume K) (hR : 0 < R)
    (he : ∀ x, x ∈ S ↔ R • x ∈ K) (h0 : 0 ∉ K) (hn : volume (frontier K) = 0)
    (hb : ∀ x ∈ K, ∀ i, |x i| ≤ R) :
    IsCompact S ∧ 0 ∉ S ∧ MeasurableSet S ∧ 0 < volume.real S ∧
      volume (frontier S) = 0 ∧ ∀ x ∈ S, ∀ i, |x i| ≤ 1 := by
  have hpre : S = (R • ·) ⁻¹' K := Set.ext he
  have hs : IsCompact S := by
    rw [hpre]
    exact (Homeomorph.smul (isUnit_iff_ne_zero.mpr hR.ne').unit).isCompact_preimage.mpr hK
  have hpos : 0 < volume S := by
    rw [hpre, Measure.addHaar_preimage_smul volume hR.ne']
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity), hp⟩
  refine ⟨hs, ?_, hs.measurableSet, ENNReal.toReal_pos hpos.ne' hs.measure_lt_top.ne, ?_, ?_⟩
  · rwa [he, smul_zero]
  · have hc : Continuous (fun x : Fin k × Fin ℓ → ℝ => R • x) := by fun_prop
    rw [hpre]
    apply measure_mono_null (hc.frontier_preimage_subset K)
    rw [Measure.addHaar_preimage_smul volume hR.ne', hn, mul_zero]
  · intro x hx i
    have hi := hb (R • x) ((he x).mp hx) i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hR] at hi
    exact (mul_le_mul_iff_right₀ hR).mp (hi.trans_eq (mul_one _).symm)

end FiniteBorsuk.MatrixModel.Gauss
