module

public import FiniteBorsuk.MatrixPivot
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Density at zero from an integrable characteristic function

Convolve a continuous test function with the reflected finite measure.
Fourier inversion at zero identifies its integral against the measure
with its integral against the continuous inverse transform. Continuous
approximations give the same equality on closed balls, including their
boundaries. Finally the means of a continuous function converge to its
value at the center.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology FourierTransform Metric
open scoped RealInnerProductSpace

namespace FiniteBorsuk.MatrixModel.Pivot

variable {h : ℕ}

private def osc (β x : (Fin h → ℝ)) := wave (-(∑ i, β i * x i))

private def ft (F : (Fin h → ℝ) → ℂ) (β : (Fin h → ℝ)) := ∫ x, osc β x * F x

private theorem ft_inversion {F : (Fin h → ℝ) → ℂ} (hf : Integrable F)
    (hc : Continuous F) (hi : Integrable (ft F)) :
    (∫ β, ft F β) = F 0 := by
  let e := (MeasurableEquiv.toLp 2 (Fin h → ℝ)).symm
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin h)
  have hF : Integrable (F ∘ e) := he.integrable_comp_of_integrable hf
  have hcont : Continuous (F ∘ e) := hc.comp (PiLp.continuous_ofLp _ _)
  have heq : 𝓕 (F ∘ e) = ft F ∘ e := by
    funext β
    rw [Real.fourier_eq, Function.comp_apply, ft, ← he.integral_comp e.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, osc, wave,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial, Function.comp_apply, smul_eq_mul]
    rfl
  have ht : Integrable (𝓕 (F ∘ e)) := heq.symm ▸ he.integrable_comp_of_integrable hi
  have hz := hF.fourierInv_fourier_eq ht (hcont.continuousAt (x := 0))
  rw [← he.integral_comp e.measurableEmbedding]
  have he0 : e 0 = 0 := by rfl
  simp only [Real.fourierInv_eq, heq, inner_zero_right, AddChar.map_zero_eq_one,
    one_smul, Function.comp_apply, he0] at hz
  exact hz

variable (μ : Measure (Fin h → ℝ)) [IsFiniteMeasure μ]

private def chi (μ : Measure (Fin h → ℝ)) (β : (Fin h → ℝ)) : ℂ := ∫ z : (Fin h → ℝ), wave (∑ i, β i * z i) ∂μ

private def invDensity (μ : Measure (Fin h → ℝ)) (x : (Fin h → ℝ)) : ℂ := ∫ β : (Fin h → ℝ), chi μ β * osc β x

private theorem continuous_chi : Continuous (chi μ) := by
  unfold chi
  refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · intro β
    apply Measurable.aestronglyMeasurable
    unfold wave
    fun_prop
  · exact fun β => Eventually.of_forall fun z => (norm_wave _).le
  · refine Eventually.of_forall fun z => ?_
    unfold wave
    fun_prop

private theorem continuous_invDensity (hi : Integrable (chi μ)) : Continuous (invDensity μ) := by
  unfold invDensity
  refine continuous_of_dominated (bound := fun β => ‖chi μ β‖) ?_ ?_ hi.norm ?_
  · intro x
    apply Measurable.aestronglyMeasurable
    have hc := continuous_chi μ
    unfold osc wave
    fun_prop
  · intro x
    exact Eventually.of_forall fun β => by rw [norm_mul, osc, norm_wave, mul_one]
  · refine Eventually.of_forall fun β => ?_
    unfold osc wave
    fun_prop

private theorem ft_average (f : (Fin h → ℝ) → ℂ) (hc : Continuous f) (hi : Integrable f)
    (β : (Fin h → ℝ)) :
    ft (fun x => ∫ z, f (x+z) ∂μ) β = chi μ β * ft f β := by
  let G (z x : (Fin h → ℝ)) := osc β x * f (x+z)
  have hG : Integrable (Function.uncurry G) (μ.prod volume) := by
    rw [integrable_prod_iff]
    · simp only [Function.uncurry, G]
      constructor
      · refine Eventually.of_forall fun z => ?_
        refine ((measurePreserving_add_right volume z).integrable_comp_of_integrable hi).norm.mono'
          ?_ (Eventually.of_forall fun x => by simp [osc, norm_wave])
        apply Measurable.aestronglyMeasurable
        unfold osc wave
        fun_prop
      · simp only [norm_mul, osc, norm_wave, one_mul]
        simp_rw [integral_add_right_eq_self (fun x => ‖f x‖)]
        exact integrable_const _
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry G osc wave
      fun_prop
  unfold ft chi
  trans ∫ z, ∫ x, G z x ∂volume ∂μ
  · rw [integral_integral_swap hG]
    simp only [G, integral_const_mul]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_add_right_eq_self
    (fun x => wave (∑ i, β i * z i) * (osc β x * f x)) z)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [G, osc]
  rw [← mul_assoc, ← wave_add]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring_nf

private theorem test_identity (hi : Integrable (chi μ)) {f : (Fin h → ℝ) → ℂ}
    (hf : Continuous f) (hif : Integrable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x, f x ∂μ) = ∫ x, invDensity μ x * f x := by
  let F (x : (Fin h → ℝ)) := ∫ z, f (x+z) ∂μ
  have hc : Continuous F := by
    unfold F
    refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
    · intro x
      apply Measurable.aestronglyMeasurable
      fun_prop
    · exact fun x => Eventually.of_forall fun z => hb _
    · exact Eventually.of_forall fun z => hf.comp (continuous_id.add continuous_const)
  have hiF : Integrable F := by
    apply Integrable.integral_prod_right (μ := μ) (f := fun p : (Fin h → ℝ) × (Fin h → ℝ) => f (p.2+p.1))
    rw [integrable_prod_iff]
    · refine ⟨Eventually.of_forall fun z =>
        (measurePreserving_add_right volume z).integrable_comp_of_integrable hif, ?_⟩
      simp_rw [integral_add_right_eq_self (fun x => ‖f x‖)]
      exact integrable_const _
    · apply Measurable.aestronglyMeasurable
      fun_prop
  let H (β x : (Fin h → ℝ)) := chi μ β * (osc β x * f x)
  have hH : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine (hi.norm.mul_prod hif.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · apply Measurable.aestronglyMeasurable
      have hχ := continuous_chi μ
      unfold Function.uncurry H osc wave
      fun_prop
    · simp only [Function.uncurry, H, norm_mul, osc, norm_wave, one_mul, le_refl]
  have he : ft F = fun β => ∫ x, H β x := by
    funext β
    unfold F
    rw [ft_average μ f hf hif]
    simp only [H, ft, integral_const_mul]
  have hi' : Integrable (ft F) := by
    rw [he]
    exact hH.integral_prod_left
  have hz := ft_inversion hiF hc hi'
  rw [he, integral_integral_swap hH] at hz
  simpa only [F, H, zero_add, invDensity, ← mul_assoc, integral_mul_const] using hz.symm

private def bump (r t : ℝ) (x : (Fin h → ℝ)) : ℂ :=
  (max 0 (min 1 (1 + (r - ‖x‖) / t)) : ℝ)

private theorem bump_continuous (r t : ℝ) : Continuous (bump (h := h) r t) := by
  unfold bump
  fun_prop

private theorem bump_bound (r t : ℝ) (x : (Fin h → ℝ)) : ‖bump r t x‖ ≤ 1 := by
  rw [bump, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

private theorem bump_zero {r t : ℝ} (ht : 0 < t) {x : (Fin h → ℝ)} (hx : r+t ≤ ‖x‖) :
    bump r t x = 0 := by
  have hh : (r-‖x‖)/t ≤ -1 := (div_le_iff₀ ht).mpr (by linarith)
  have he : min 1 (1+(r-‖x‖)/t) ≤ 0 := (min_le_right _ _).trans (by linarith)
  simp only [bump, max_eq_left he, Complex.ofReal_zero]

private theorem bump_limit (r : ℝ) (x : (Fin h → ℝ)) :
    Tendsto (fun t => bump r t x) (𝓝[>] 0)
      (𝓝 ((closedBall (0 : (Fin h → ℝ)) r).indicator (fun _ => (1 : ℂ)) x)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hx : x ∈ closedBall (0 : (Fin h → ℝ)) r
  · rw [Set.indicator_of_mem hx]
    rw [mem_closedBall, dist_zero_right] at hx
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hh := div_nonneg (sub_nonneg.mpr hx) (show 0 < t from ht).le
    simp [bump, min_eq_left (le_add_of_nonneg_right hh : 1 ≤ 1+(r-‖x‖)/t)]
  · rw [Set.indicator_of_notMem hx]
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (sub_pos.mpr hx)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact (bump_zero (show 0 < t from ht) (by linarith : r+t ≤ ‖x‖)).symm

private theorem bump_support {r t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (x : (Fin h → ℝ))
    (hx : x ∉ closedBall (0 : (Fin h → ℝ)) (r+1)) : bump r t x = 0 := by
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  exact bump_zero ht (by linarith)

private theorem bump_integrable (r : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    Integrable (bump (h := h) r t) := by
  refine (bump_continuous _ _).integrable_of_hasCompactSupport ?_
  apply HasCompactSupport.intro (isCompact_closedBall (0 : (Fin h → ℝ)) (r+1))
  exact fun x hx => bump_support ht ht' x hx

private theorem ball_identity (hi : Integrable (chi μ)) (r : ℝ) :
    (μ.real (closedBall (0 : (Fin h → ℝ)) r) : ℂ) =
      ∫ x in closedBall (0 : (Fin h → ℝ)) r, invDensity μ x := by
  let S := closedBall (0 : (Fin h → ℝ)) r
  let B := closedBall (0 : (Fin h → ℝ)) (r+1)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hS : MeasurableSet S := measurableSet_closedBall
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t h h'
    exact ⟨h,h'.le⟩
  have h₁ := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := 𝓝[>] (0:ℝ)) (F := fun t => bump r t) (f := S.indicator (fun _ => (1 : ℂ)))
    (fun _ => (1 : ℝ)) (Eventually.of_forall fun t => (bump_continuous r t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (bump_bound r t)) (integrable_const _)
    (Eventually.of_forall (bump_limit r))
  have hc := continuous_invDensity μ hi
  have hb : Integrable (B.indicator (fun x => ‖invDensity μ x‖)) :=
    (hc.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator hB
  have h₂ : Tendsto (fun t => ∫ x, invDensity μ x * bump r t x) (𝓝[>] 0)
      (𝓝 (∫ x, S.indicator (invDensity μ) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb ?_
    · exact Eventually.of_forall fun t => (hc.mul (bump_continuous r t)).aestronglyMeasurable
    · refine ht.mono fun t ht => Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (bump_bound _ _ _)
      · rw [Set.indicator_of_notMem hx, bump_support ht.1 ht.2 x hx, mul_zero, norm_zero]
    · refine Eventually.of_forall fun x => ?_
      have hv := (bump_limit r x).const_mul (invDensity μ x)
      unfold S
      by_cases hx : x ∈ closedBall 0 r <;> simpa [hx] using hv
  have h₃ := h₁.congr' (f₂ := fun t => ∫ x, invDensity μ x * bump r t x)
    (ht.mono fun t ht => test_identity μ hi (bump_continuous r t)
      (bump_integrable r ht.1 ht.2) (bump_bound r t))
  have he := tendsto_nhds_unique h₃ h₂
  rw [integral_indicator hS, integral_indicator hS, setIntegral_const, Complex.real_smul, mul_one] at he
  exact he

private theorem continuous_means (d : (Fin h → ℝ) → ℝ) (hd : Continuous d) :
    Tendsto (fun t : ℝ => (∫ x in closedBall 0 t, d x) /
      volume.real (closedBall (0 : Fin h → ℝ) t)) (𝓝[>] 0) (𝓝 (d 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp (hd.continuousAt (x := 0)) (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with t ht hlt
  change 0 < t at ht
  change t < δ at hlt
  let S := closedBall (0 : Fin h → ℝ) t
  have hS : IsCompact S := isCompact_closedBall _ _
  have hp : 0 < volume.real S :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ ht).ne' hS.measure_lt_top.ne
  have hf : IntegrableOn d S := hd.continuousOn.integrableOn_compact hS
  have hc : IntegrableOn (fun _ => d 0) S := continuous_const.continuousOn.integrableOn_compact hS
  have heq : (∫ x in S, d x) / volume.real S - d 0 =
      (∫ x in S, d x - d 0) / volume.real S := by
    rw [integral_sub hf hc, setIntegral_const, smul_eq_mul, sub_div,
      mul_comm (volume.real S), mul_div_cancel_right₀ _ hp.ne']
  rw [dist_eq_norm, heq, norm_div, Real.norm_of_nonneg hp.le]
  refine lt_of_le_of_lt ((div_le_iff₀ hp).mpr ?_) (half_lt_self hε)
  refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun x hx => ?_
  rw [← dist_eq_norm]
  exact (he ((mem_closedBall.mp hx).trans_lt hlt)).le

/-- An integrable positive-sign Fourier transform of a finite measure
recovers its density at zero using ordinary coordinate closed balls. -/
theorem fourier_density (μ : Measure (Fin h → ℝ)) [IsFiniteMeasure μ]
    (hi : Integrable (fun β : Fin h → ℝ =>
      ∫ z : Fin h → ℝ, wave (∑ i, β i * z i) ∂μ)) :
    Tendsto (fun t : ℝ => μ.real (closedBall 0 t) /
      volume.real (closedBall (0 : Fin h → ℝ) t)) (𝓝[>] 0)
      (𝓝 (∫ β : Fin h → ℝ, ∫ z : Fin h → ℝ, wave (∑ i, β i * z i) ∂μ).re) := by
  have hc := continuous_invDensity μ hi
  have hz : invDensity μ 0 = ∫ β, chi μ β := by
    simp [invDensity, osc, wave]
  change Tendsto _ _ (𝓝 (∫ β, chi μ β).re)
  rw [← hz]
  refine (continuous_means (fun x => (invDensity μ x).re) (Complex.continuous_re.comp hc)).congr'
    (Eventually.of_forall fun t => ?_)
  have hint : IntegrableOn (invDensity μ) (closedBall (0 : Fin h → ℝ) t) volume :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hr := integral_re hint
  exact congrArg (· / volume.real (closedBall (0 : Fin h → ℝ) t))
    (hr.trans (congrArg Complex.re (ball_identity μ hi t).symm))

end FiniteBorsuk.MatrixModel.Pivot
