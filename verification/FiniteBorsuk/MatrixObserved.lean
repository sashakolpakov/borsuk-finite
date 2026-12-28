module

public import FiniteBorsuk.MatrixRowFourier
public import FiniteBorsuk.MatrixSubmersionBasic

/-!
# Distribution of the marked incidence equations

This finite measure retains the mass of the two marks. Its transform is
the marked box transform. When both marks are bounded below, the mass
of an observation set controls the volume of any measurable subset
of its preimage inside the corresponding superlevel sets.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

variable {k ℓ h : ℕ} (M : Equations k h) (R : ℝ)

local notation "K₀" => Gauss.realBox k ℓ
local notation "σ₀" => Gauss.uniform (Gauss.realBox k ℓ)

def observed (f g : Space k ℓ → ℝ) : Measure (Fin h → ℝ) :=
  (((σ₀).prod σ₀).withDensity (fun p => ENNReal.ofReal (f p.1 * g p.2))).map
    (Function.uncurry (incidentMap M R))

variable [IsProbabilityMeasure (Gauss.uniform (Gauss.realBox k ℓ))]

theorem observed_finite (f g : Space k ℓ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (uf : ∀ x, f x ∈ Set.Icc 0 1) (ug : ∀ x, g x ∈ Set.Icc 0 1) :
    IsFiniteMeasure (observed M R f g) := by
  let w (p : Space k ℓ × Space k ℓ) := f p.1 * g p.2
  have hm : Measurable w := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hi : Integrable w ((σ₀).prod σ₀) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    dsimp only [w]
    rw [Real.norm_of_nonneg (mul_nonneg (uf _).1 (ug _).1)]
    exact (mul_le_of_le_one_right (uf _).1 (ug _).2).trans (uf _).2
  have hfin : IsFiniteMeasure (((σ₀).prod σ₀).withDensity (fun p => ENNReal.ofReal (w p))) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_le_lintegral_enorm w).trans_lt hi.2).ne
  exact Measure.isFiniteMeasure_map (((σ₀).prod σ₀).withDensity
    (fun p => ENNReal.ofReal (w p))) (Function.uncurry (incidentMap M R))

omit [IsProbabilityMeasure (Gauss.uniform (Gauss.realBox k ℓ))] in
theorem observed_wave (f g : Space k ℓ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (uf : ∀ x, f x ∈ Set.Icc 0 1) (ug : ∀ x, g x ∈ Set.Icc 0 1) (β : Fin h → ℝ) :
    (∫ z, wave (∑ i, β i * z i) ∂observed M R f g) = boxTransform M R f g β := by
  have hw : Measurable (fun z : Fin h → ℝ => wave (∑ i, β i * z i)) :=
    (continuous_wave.comp (by fun_prop)).measurable
  have hd : Measurable (fun p : Space k ℓ × Space k ℓ => ENNReal.ofReal (f p.1 * g p.2)) :=
    ENNReal.measurable_ofReal.comp ((hf.comp measurable_fst).mul (hg.comp measurable_snd))
  rw [observed, integral_map (continuous_incidentMap M R).measurable.aemeasurable
    hw.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Function.uncurry, incidentMap_dot, ENNReal.toReal_ofReal
    (mul_nonneg (uf _).1 (ug _).1), Complex.real_smul, boxWave]

theorem observed_lower (f : Space k ℓ → ℝ) (hf : Measurable f) (uf : ∀ x, f x ∈ Set.Icc 0 1)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ a : ℝ, 0 < a ∧ ∀ Z : Set (Fin h → ℝ), MeasurableSet Z →
      ∀ U : Set (Space k ℓ × Space k ℓ), MeasurableSet U →
        U ⊆ ({x ∈ K₀ | θ ≤ f x} ×ˢ {x ∈ K₀ | θ ≤ f x}) →
        U ⊆ Function.uncurry (incidentMap M R) ⁻¹' Z →
        a * (volume.prod volume).real U ≤ (observed M R f f).real Z := by
  have hpos : volume K₀ ≠ 0 := by
    intro hz
    have ht := measure_univ (μ := Gauss.uniform (Gauss.realBox k ℓ))
    rw [Gauss.uniform, Measure.smul_apply, Measure.restrict_apply_univ, hz, smul_zero] at ht
    exact zero_ne_one ht
  have hv : 0 < (volume K₀).toReal :=
    ENNReal.toReal_pos hpos (Gauss.realBox_compact k ℓ).measure_lt_top.ne
  have hfin := observed_finite M R f f hf hf uf uf
  refine ⟨θ * θ * ((volume K₀).toReal)⁻¹ * ((volume K₀).toReal)⁻¹, by positivity, ?_⟩
  intro Z hZ U hU hUK hUZ
  have hsub : U ⊆ K₀ ×ˢ K₀ := fun p hp => ⟨(hUK hp).1.1, (hUK hp).2.1⟩
  have hl : ENNReal.ofReal (θ * θ) * ((σ₀).prod σ₀) U ≤ observed M R f f Z := by
    rw [observed, Measure.map_apply (continuous_incidentMap M R).measurable hZ]
    refine le_trans ?_ (measure_mono hUZ)
    rw [withDensity_apply _ hU, ← setLIntegral_const]
    refine setLIntegral_mono' hU (fun p hp => ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (hUK hp).1.2 (hUK hp).2.2 hθ.le (uf _).1
  have ht := ENNReal.toReal_mono (measure_ne_top (observed M R f f) Z) hl
  rw [Gauss.uniform, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
    Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hU,
    Set.inter_eq_self_of_subset_left hsub] at ht
  simpa only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_pos hθ hθ).le,
    ENNReal.toReal_inv, measureReal_def, mul_assoc] using ht

end FiniteBorsuk.MatrixModel.Pivot.Mesh
