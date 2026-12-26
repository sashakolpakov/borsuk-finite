module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The real Fourier estimate

The classical Fourier integral agrees almost everywhere with the Hilbert
space Fourier transform on L¹ ∩ L². This lets us apply Plancherel directly
to the oscillatory bilinear form, including zero extensions of functions
on a bounded measurable set.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer

open MeasureTheory FourierTransform SchwartzMap Real
open scoped RealInnerProductSpace ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f g : E → ℂ}

private theorem fourier_continuous (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner hf

/-- Agreement of the two Fourier transforms, by testing against smooth
functions of compact support and using the symmetry of the integral. -/
theorem fourier_ae (hf : Integrable f) (h₂ : MemLp f 2) :
    ((𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (fourier_continuous hf).locallyIntegrable
  intro u hu hu'
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ u) := hu'.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ u) := by fun_prop
  let ψ := hc.toSchwartzMap hd
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h₂.toLp f)) ψ := by simp [ψ]
    _ = ∫ x, 𝓕 ψ x • f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, ψ x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
        Real.continuous_fourierChar continuous_inner ψ.integrable hf
    _ = _ := by simp [ψ]

theorem lpNorm_fourier (hf : Integrable f) (h₂ : MemLp f 2) :
    lpNorm (𝓕 f) 2 volume = lpNorm f 2 volume := by
  simpa only [← toReal_eLpNorm, Lp.norm_def, eLpNorm_congr_ae (fourier_ae hf h₂),
    eLpNorm_congr_ae h₂.coeFn_toLp] using Lp.norm_fourier_eq (h₂.toLp f)

private theorem lpNorm_dilate {t : ℝ} (ht : t ≠ 0) (hf : Continuous f) :
    lpNorm (fun x => f (t • x)) 2 volume =
      |t| ^ (-(Module.finrank ℝ E : ℝ) / 2) * lpNorm f 2 volume := by
  have hm : Measurable (fun x : E => t • x) := by fun_prop
  change lpNorm (f ∘ (fun x : E => t • x)) 2 volume = _
  rw [← toReal_eLpNorm, ← eLpNorm_map_measure hf.aestronglyMeasurable hm.aemeasurable,
    Measure.map_addHaar_smul _ ht,
    eLpNorm_smul_measure_of_ne_top (by simp) _ _ hf.aestronglyMeasurable,
    smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_inv, abs_pow, toReal_eLpNorm]
  congr 1
  rw [neg_div, div_eq_mul_one_div (Module.finrank ℝ E : ℝ), Real.rpow_neg (abs_nonneg _),
    Real.rpow_mul (abs_nonneg _), Real.rpow_natCast, Real.inv_rpow (by positivity)]
  simp

private theorem cs_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, ‖a x‖ * ‖b x‖ ∂μ) ≤ lpNorm a 2 μ * lpNorm b 2 μ := by
  simp only [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp) ha.aestronglyMeasurable, lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp) hb.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (f := a) (g := b) (μ := μ) (by simpa using ha) (by simpa using hb)

private theorem cs_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ‖∫ x, a x * b x ∂μ‖ ≤ lpNorm a 2 μ * lpNorm b 2 μ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul] using cs_norm ha hb

private theorem integral_norm_le_lpNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a : X → ℂ} (ha : MemLp a 2 μ) :
    (∫ x, ‖a x‖ ∂μ) ≤ lpNorm a 2 μ := by
  have h := cs_norm ha (memLp_const (1 : ℂ))
  simpa [lpNorm_const (by norm_num : (2 : ℝ≥0∞) ≠ 0) (NeZero.ne μ)] using h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For a probability measure the bound by one on the kernel works even at
zero frequency, without any absolute continuity assumption on the law. -/
theorem bilinear_probability {μ : Measure E} [IsProbabilityMeasure μ] (t : ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) * f x * g y ∂μ ∂μ‖ ≤
      lpNorm f 2 μ * lpNorm g 2 μ := by
  have hn (x y : E) : ‖Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  refine (norm_integral_le_of_norm_le
    ((hg.integrable (by norm_num)).norm.const_mul (lpNorm f 2 μ)) ?_).trans ?_
  · refine Filter.Eventually.of_forall fun y => ?_
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, hn, one_mul, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (integral_norm_le_lpNorm hf) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_le_lpNorm hg) lpNorm_nonneg

/-- Plancherel and the determinant of the dilation x ↦ −t x. The second
function only needs to be square integrable. -/
theorem bilinear_plancherel {t : ℝ} (ht : t ≠ 0) (hf : Integrable f)
    (h₂ : MemLp f 2) (hg : MemLp g 2) :
    ‖∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) * f x * g y‖ ≤
      |t| ^ (-(Module.finrank ℝ E : ℝ) / 2) * lpNorm f 2 volume * lpNorm g 2 volume := by
  have hc := fourier_continuous hf
  have hF := (memLp_congr_ae (p := 2) (fourier_ae hf h₂)).mp (Lp.memLp _)
  have hm : Measurable (fun x : E => -t • x) := by fun_prop
  have hFt : MemLp ((𝓕 f) ∘ fun y => -t • y) 2 volume := by
    rw [← memLp_map_measure_iff hc.aestronglyMeasurable hm.aemeasurable,
      Measure.map_addHaar_smul _ (neg_ne_zero.mpr ht)]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have he (y : E) :
      (∫ x, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) * f x * g y) =
      𝓕 f (-t • y) * g y := by
    rw [integral_mul_const, Real.fourier_eq]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_smul_right]
    push_cast
    ring_nf
  simp_rw [he]
  refine (cs_integral hFt hg).trans_eq ?_
  rw [Function.comp_def, lpNorm_dilate (neg_ne_zero.mpr ht) hc,
    abs_neg, lpNorm_fourier hf h₂]

/-- Zero extension to the ambient Euclidean space. -/
theorem bilinear_plancherel_set {t : ℝ} (ht : t ≠ 0) {D : Set E}
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    (hf : MemLp f 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D)) :
    ‖∫ y in D, ∫ x in D, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) * f x * g y‖ ≤
      |t| ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        lpNorm f 2 (volume.restrict D) * lpNorm g 2 (volume.restrict D) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hfin
  have hi : IntegrableOn f D := hf.integrable (by norm_num)
  have h := bilinear_plancherel ht (hi.integrable_indicator hD)
    ((memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr hf)
    ((memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr hg)
  have hI (a b : E → ℂ) : (∫ x, a x * D.indicator b x) = ∫ x in D, a x * b x := by
    rw [← integral_indicator hD]
    simp only [Set.indicator_mul_right]
  simp only [integral_mul_const, hI,
    ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet] at h ⊢
  exact h

private theorem lpNorm_normalize {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℂ) {d : ℝ≥0∞} (hd : d ≠ ⊤) :
    lpNorm f 2 (d⁻¹ • μ) = Real.sqrt d.toReal⁻¹ * lpNorm f 2 μ := by
  rw [← toReal_eLpNorm, eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr hd),
    smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv,
    Real.sqrt_eq_rpow, toReal_eLpNorm]
  simp

/-- The normalized domain estimate, with the exact volume and frequency
factors. Applies in particular to the spherical shell of the real argument. -/
theorem bilinear_plancherel_normalized {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} {t : ℝ} (ht : t ≠ 0)
    (hD : MeasurableSet D) (hpos : volume D ≠ 0) (hfin : volume D ≠ ⊤)
    (hμ : μ = (volume D)⁻¹ • volume.restrict D) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) * f x * g y ∂μ ∂μ‖ ≤
      (volume.real D)⁻¹ * |t| ^ (-(n : ℝ) / 2) * lpNorm f 2 μ * lpNorm g 2 μ := by
  subst μ
  have hr : volume.restrict D ≤ volume D • ((volume D)⁻¹ • volume.restrict D) := by
    rw [smul_smul, ENNReal.mul_inv_cancel hpos hfin, one_smul]
  have h := bilinear_plancherel_set ht hD hfin
    (hf.of_measure_le_smul hfin hr) (hg.of_measure_le_smul hfin hr)
  rw [finrank_euclideanSpace_fin] at h
  simp only [integral_smul_measure, integral_smul, norm_smul, ENNReal.toReal_inv,
    lpNorm_normalize _ hfin, Measure.real]
  generalize hd : (volume D).toReal⁻¹ = d
  have hd₀ : 0 ≤ d := hd ▸ by positivity
  rw [Real.norm_of_nonneg hd₀]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hd₀) hd₀).trans_eq ?_
  calc
    _ = d * |t| ^ (-(n : ℝ) / 2) * (lpNorm f 2 (volume.restrict D)) *
        (lpNorm g 2 (volume.restrict D)) * d := by ring
    _ = _ := by
      conv_lhs => arg 2; rw [← Real.sq_sqrt hd₀]
      ring

end FiniteBorsuk.RealTransfer
