import FiniteBorsuk.HeightSlice

/-!
Rescaling a finite incidence measure by the reciprocal of a common
upper bound on its two marginal densities. All ordinary measures
here are finite, apart from the ambient Lebesgue measure.
-/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace FiniteBorsuk.Height

abbrev PairSpace := Space × Space

structure Divisor (Λ : Measure PairSpace) where
  finite : IsFiniteMeasure Λ
  value : PairSpace → ℝ
  measurable : Measurable value
  cutoff : ℝ
  positive : 0 < cutoff
  lower : ∀ z, cutoff ≤ value z

namespace Divisor
variable {Λ : Measure PairSpace} (d : Divisor Λ)

def scaled := Λ.withDensity (fun z => ENNReal.ofReal (d.value z)⁻¹)

theorem pos (z : PairSpace) : 0 < d.value z := d.positive.trans_le (d.lower z)

theorem bound (z : PairSpace) : (d.value z)⁻¹ ≤ d.cutoff⁻¹ :=
  (inv_le_inv₀ (d.pos _) d.positive).mpr (d.lower z)

theorem finite_scaled : IsFiniteMeasure d.scaled := by
  have := d.finite
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  have h : (∫⁻ z, ENNReal.ofReal (d.value z)⁻¹ ∂Λ) ≤
      ∫⁻ _ : PairSpace, ENNReal.ofReal d.cutoff⁻¹ ∂Λ :=
    lintegral_mono fun z => ENNReal.ofReal_le_ofReal (d.bound z)
  apply h.trans_lt
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Λ _)

theorem apply_real {B : Set PairSpace} (h : MeasurableSet B) :
    d.scaled.real B = ∫ z, B.indicator (fun z => (d.value z)⁻¹) z ∂Λ := by
  have hm : Measurable (fun z => (d.value z)⁻¹) := d.measurable.inv
  rw [← integral_indicator_one h,scaled,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (d.pos z).le),smul_eq_mul]
  by_cases hz : z ∈ B <;> simp [hz]

theorem integrable : Integrable (fun z => (d.value z)⁻¹) Λ := by
  have := d.finite
  have hm : Measurable (fun z => (d.value z)⁻¹) := d.measurable.inv
  apply Integrable.of_bound hm.aestronglyMeasurable d.cutoff⁻¹
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (d.pos _))]
    exact d.bound z

theorem compare {B : Set PairSpace} (hb : MeasurableSet B) :
    d.cutoff * d.scaled.real B ≤ Λ.real B := by
  have := d.finite
  rw [d.apply_real hb,← integral_const_mul,← integral_indicator_one hb]
  refine integral_mono ((d.integrable.indicator hb).const_mul _)
    ((integrable_const 1).indicator hb) fun z => ?_
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz,indicator_of_mem hz,Pi.one_apply,← div_eq_mul_inv,
      div_le_iff₀ (d.pos z),one_mul]
    exact d.lower z
  simp [hz]

theorem marginal {π : PairSpace → Space} (mp : Measurable π) {A : Space → ℝ}
    (ma : Measurable A) (ha : ∀ z, 0 ≤ A z) {x : Space} {s : ℝ}
    (upper : ∀ z, A (π z) ≤ d.value z)
    (formula : ∀ (f : Space → ℝ) (C : ℝ), Measurable f → (∀ z, |f z| ≤ C) →
      (∫ z, f (π z) ∂Λ) = ∫ z in ball x s, f z * A z)
    (B : Set Space) (mb : MeasurableSet B) :
    d.scaled.real (π ⁻¹' B) ≤ volume.real (B ∩ ball x s) := by
  have := d.finite
  let f := B.indicator (fun z => (max (A z) d.cutoff)⁻¹)
  have mf : Measurable f := ((ma.max measurable_const).inv).indicator mb
  have hp (z) := lt_of_lt_of_le d.positive (le_max_right (A z) d.cutoff)
  have hf (z) : |f z| ≤ d.cutoff⁻¹ := by
    by_cases hz : z ∈ B
    · rw [show f z = _ from indicator_of_mem hz _,abs_of_pos (inv_pos.mpr (hp z))]
      exact (inv_le_inv₀ (hp _) d.positive).mpr (le_max_right _ _)
    simp only [f,indicator_of_notMem hz,abs_zero]
    exact (inv_pos.mpr d.positive).le
  have hi : Integrable (fun z => f (π z)) Λ := by
    apply Integrable.of_bound (mf.comp mp).aestronglyMeasurable d.cutoff⁻¹
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hf _
  rw [d.apply_real (mp mb)]
  apply le_trans (b := ∫ z, f (π z) ∂Λ)
  · apply integral_mono (d.integrable.indicator (mp mb)) hi
    intro z
    by_cases hz : π z ∈ B
    · change (π ⁻¹' B).indicator (fun z => (d.value z)⁻¹) z ≤ f (π z)
      rw [indicator_of_mem (show z ∈ π ⁻¹' B from hz),show f (π z) = _ from indicator_of_mem hz _]
      exact (inv_le_inv₀ (d.pos _) (hp _)).mpr (max_le (upper _) (d.lower _))
    simp [f,hz]
  rw [formula f _ mf hf,← measureReal_restrict_apply mb,← integral_indicator_one mb]
  have : IsFiniteMeasure (volume.restrict (ball x s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have bound (z : Space) : f z * A z ∈ Icc 0 (B.indicator (1 : Space → ℝ) z) := by
    by_cases hz : z ∈ B
    · rw [show f z = _ from indicator_of_mem hz _,indicator_of_mem hz,Pi.one_apply]
      exact ⟨mul_nonneg (inv_pos.mpr (hp z)).le (ha z), by
        rw [← div_eq_inv_mul,div_le_iff₀ (hp z),one_mul]; exact le_max_left _ _⟩
    simp [f,hz]
  have ih : IntegrableOn (fun z => f z * A z) (ball x s) := by
    apply Integrable.of_bound (mf.mul ma).aestronglyMeasurable 1
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (bound z).1]
      exact (bound z).2.trans (indicator_le_self' (fun _ _ => zero_le_one) z)
  exact integral_mono ih ((integrable_const 1).indicator mb) fun z => (bound z).2

end Divisor
end FiniteBorsuk.Height
