import FiniteBorsuk.RealNine

/-!
# The scalar product of two independent uniform directions

In dimension nine the polar angle carries the seventh power of sine.
The substitution a = cos θ removes one factor of sine, leaving the
polynomial density proportional to (1 − a²)³ on [−1,1].
-/

noncomputable section
open MeasureTheory Set Real ShadowVerification.Spherical ShadowVerification.SphericalAngularMeasure
open FiniteBorsuk.RealCap
open scoped Classical ENNReal RealInnerProductSpace

namespace FiniteBorsuk.RealTransfer.System

def lat (p : S × S) : ℝ := inner ℝ (p.1.val : E) p.2.val

def latWeight (a : ℝ) : ℝ := (35 / 32) * (max (1 - a ^ 2) 0) ^ 3

theorem lat_continuous : Continuous lat := by
  unfold lat
  fun_prop

theorem latWeight_continuous : Continuous latWeight := by
  unfold latWeight
  fun_prop

theorem latWeight_nonneg (a : ℝ) : 0 ≤ latWeight a := by
  unfold latWeight
  positivity

theorem latWeight_zero : latWeight 0 = 35 / 32 := by
  norm_num [latWeight]

theorem latWeight_outside {a : ℝ} (ha : a ∉ Ioo (-1 : ℝ) 1) :
    latWeight a = 0 := by
  have h : 1 - a ^ 2 ≤ 0 := by
    rw [mem_Ioo, not_and_or] at ha
    rcases ha with h | h <;> push Not at h <;> nlinarith
  simp [latWeight, max_eq_right h]

private theorem angular_seven_one :
    (angularIntegral 7 (fun _ => 1))⁻¹ = ENNReal.ofReal (35 / 32) := by
  have h : ShadowVerification.CapFunctions.sinPrimitive 7 π = 32 / 35 := by
    unfold ShadowVerification.CapFunctions.sinPrimitive
    rw [show 7 = 2 * 3 + 1 from rfl, integral_sin_pow_odd]
    norm_num [Finset.prod_range_succ]
  rw [ShadowVerification.AngularNormalization.angularIntegral_one, h,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 32 / 35)]
  norm_num

private theorem angular_seven (f : ℝ → ℝ≥0∞) :
    (angularIntegral 7 (fun _ => 1))⁻¹ * angularIntegral 7 f =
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
  rw [hchange, angular_seven_one, angularIntegral,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le
  dsimp only [F, latWeight]
  rw [abs_neg, abs_of_nonneg hs, ← sin_sq, max_eq_left (sq_nonneg _),
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 35 / 32),
    ← ENNReal.ofReal_mul hs]
  ring_nf

/-- Exact latitude law for independent probability directions in dimension nine. -/
theorem lat_law :
    Measure.map lat ((probability (volume : Measure E)).prod (probability (volume : Measure E))) =
      (volume : Measure ℝ).withDensity (fun a => ENNReal.ofReal (latWeight a)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf lat_continuous.measurable,
    lintegral_prod (fun a => f (lat a)) (hf.comp lat_continuous.measurable).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ latWeight_continuous.measurable.ennreal_ofReal hf]
  have h (a : S) : (∫⁻ b : S, f (lat (a, b)) ∂probability (volume : Measure E)) =
      (angularIntegral 7 (fun _ => 1))⁻¹ * angularIntegral 7 f := by
    simpa [lat, E] using lintegral_coordinate (volume : Measure E) (by simp [E]) a f hf
  simp only [h, lintegral_const, measure_univ, mul_one, Pi.mul_apply]
  exact angular_seven f

end FiniteBorsuk.RealTransfer.System
