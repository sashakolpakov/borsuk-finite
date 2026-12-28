module

public import FiniteBorsuk.HurwitzPolarDecay

/-!
# Dilation and inversion for a family of four-dimensional slices

Change variables in each slice before averaging. This yields a single
integrable density continuous at the origin. Only the averaged Fourier
transform is required to be integrable.
-/

@[expose] public noncomputable section

open MeasureTheory Filter FourierTransform Real Set
open scoped RealInnerProductSpace ENNReal

namespace FiniteBorsuk.Hurwitz.Lattice

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {r : Y → ℝ} {F : Y → Arch → ℂ}

private def dilated (r : Y → ℝ) (F : Y → Arch → ℂ) (y : Y) (u : Arch) :=
  ((r y : ℂ)^4)⁻¹ * F y ((r y)⁻¹ • u)

private theorem dilated_measurable (hr : Measurable r)
    (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (dilated r F)) := by
  have hr' : Measurable (fun p : Y × Arch => r p.1) := hr.comp measurable_fst
  exact (((Complex.continuous_ofReal.measurable.comp hr').pow_const 4).inv).mul
    (hm.comp (measurable_fst.prodMk (hr'.inv.smul measurable_snd)))

omit [MeasurableSpace Y] in
private theorem dilated_bound (hu : ∀ y z, ‖F y z‖ ≤ 1) (y : Y)
    (hy : r y ∈ Icc (1/2 : ℝ) 1) (u : Arch) :
    ‖dilated r F y u‖ ≤ 16 := by
  have hp : 0 < r y := (by norm_num : (0:ℝ) < 1/2).trans_le hy.1
  rw [dilated, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.le]
  refine (mul_le_of_le_one_right (by positivity) (hu _ _)).trans ?_
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)^4)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hy.1 4)
  norm_num [one_div] at h
  exact h

private theorem dilated_integrable (hr : Measurable r) (hb : ∀ᵐ y ∂μ, r y ∈ Icc (1/2:ℝ) 1)
    (hm : Measurable (Function.uncurry F)) (hu : ∀ y z, ‖F y z‖ ≤ 1)
    (hs : ∀ y z, 1 < ‖z‖ → F y z = 0) :
    Integrable (Function.uncurry (dilated r F)) (μ.prod volume) := by
  let B := Metric.closedBall (0 : Arch) 1
  have hi : Integrable (B.indicator (fun _ => (16 : ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  refine (hi.comp_snd μ).mono' (dilated_measurable hr hm).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb] with p hp
  by_cases h : p.2 ∈ B
  · rw [indicator_of_mem h]
    exact dilated_bound hu _ hp _
  · have h₁ : 1 < ‖p.2‖ := by
      simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le] using h
    have hrp : 0 < r p.1 := (by norm_num : (0:ℝ) < 1/2).trans_le hp.1
    have h₂ : 1 < ‖(r p.1)⁻¹ • p.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le),
        lt_inv_mul_iff₀ hrp, mul_one]
      exact hp.2.trans_lt h₁
    rw [indicator_of_notMem h, Function.uncurry_apply_pair, dilated, hs _ _ h₂,
      mul_zero, norm_zero]

private theorem dilated_continuous (hr : Measurable r) (hb : ∀ᵐ y ∂μ, r y ∈ Icc (1/2:ℝ) 1)
    (hm : Measurable (Function.uncurry F)) (hu : ∀ y z, ‖F y z‖ ≤ 1)
    (hc : ∀ᵐ y ∂μ, ContinuousAt (F y) 0) :
    ContinuousAt (fun u => ∫ y, dilated r F y u ∂μ) 0 := by
  refine continuousAt_of_dominated (bound := fun _ => 16)
    (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
    (integrable_const _) ?_
  · exact ((dilated_measurable hr hm).comp
      (measurable_id.prodMk (measurable_const (a := u)))).aestronglyMeasurable
  · exact hb.mono fun y hy => dilated_bound hu y hy u
  · filter_upwards [hc] with y hy
    have h₁ : ContinuousAt (F y) ((r y)⁻¹ • (0 : Arch)) := by simpa using hy
    have h₂ : Continuous (fun z : Arch => (r y)⁻¹ • z) := by fun_prop
    exact continuousAt_const.mul (h₁.comp h₂.continuousAt)

omit [MeasurableSpace Y] in
private theorem dilated_change (F : Y → Arch → ℂ) (t : Arch) (y : Y) (hp : 0 < r y) :
    (∫ z : Arch, phase (Arc.e.symm t) (Arc.e.symm (r y • z)) * F y z) =
      ∫ u : Arch, (fourierChar ⟪u,t⟫) • dilated r F y u := by
  let G (u : Arch) := (fourierChar ⟪u,t⟫ : ℂ) * F y ((r y)⁻¹ • u)
  trans ∫ z : Arch, G (r y • z)
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [G]
    rw [inv_smul_smul₀ hp.ne', phase, Arc.e.symm.inner_map_map, real_inner_comm,
      Real.fourierChar_apply]
    push_cast
    ring_nf
  · rw [Measure.integral_comp_smul_of_nonneg volume G (r y) (hR := hp.le),
      finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_pow, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [G, Circle.smul_def, smul_eq_mul, dilated]
    ring

/-- The inverse fourth power is the Jacobian of the four real coordinates.
No pointwise Fourier decay of the individual slices is assumed. -/
theorem inversion_scaled {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (r : Y → ℝ) (hr : Measurable r) (hb : ∀ᵐ y ∂μ, r y ∈ Set.Icc (1/2:ℝ) 1)
    (F : Y → Arch → ℂ) (hm : Measurable (Function.uncurry F))
    (hu : ∀ y z, ‖F y z‖ ≤ 1) (hs : ∀ y z, 1 < ‖z‖ → F y z = 0)
    (hc : ∀ᵐ y ∂μ, ContinuousAt (F y) 0) (k : Arch → ℂ) (hk : Integrable k)
    (he : ∀ t, k t = ∫ y, ∫ z : Arch,
      Lattice.phase (Arc.e.symm t) (Arc.e.symm (r y • z)) * F y z ∂volume ∂μ) :
    (∫ t, k t) = ∫ y, ((r y:ℂ)^4)⁻¹ * F y 0 ∂μ := by
  let f (u : Arch) := ∫ y, dilated r F y u ∂μ
  have hi := dilated_integrable hr hb hm hu hs
  have hf : Integrable f := hi.integral_prod_right
  have hf₀ : ContinuousAt f 0 := dilated_continuous hr hb hm hu hc
  have htransform : k = 𝓕⁻ f := by
    funext t
    let K (y : Y) (u : Arch) := (fourierChar ⟪u,t⟫) • dilated r F y u
    have hK : Integrable (Function.uncurry K) (μ.prod volume) := by
      refine hi.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
      · have h : Continuous (fun u : Arch => (fourierChar ⟪u,t⟫ : ℂ)) :=
          continuous_subtype_val.comp (continuous_fourierChar.comp
            (continuous_id.inner continuous_const))
        exact ((h.measurable.comp measurable_snd).mul
          (dilated_measurable hr hm)).aestronglyMeasurable
      · simp [Function.uncurry, K, Circle.norm_smul]
    rw [he]
    trans ∫ y, ∫ u, K y u ∂volume ∂μ
    · refine integral_congr_ae (hb.mono fun y hy =>
        dilated_change F t y ((by norm_num : (0:ℝ) < 1/2).trans_le hy.1))
    · rw [integral_integral_swap hK, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [K, f, Circle.smul_def, smul_eq_mul, integral_const_mul]
  rw [htransform] at hk ⊢
  have hF : Integrable (𝓕 f) := by
    have hneg : Integrable (fun t : Arch => 𝓕⁻ f (-t)) :=
      (LinearIsometryEquiv.neg ℝ : Arch ≃ₗᵢ[ℝ] Arch).measurePreserving.integrable_comp_of_integrable hk
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hneg
  have h := hf.fourier_fourierInv_eq hF hf₀
  simpa only [Real.fourier_eq, inner_zero_right, neg_zero, AddChar.map_zero_eq_one,
    one_smul, f, dilated, smul_zero] using h

end FiniteBorsuk.Hurwitz.Lattice
