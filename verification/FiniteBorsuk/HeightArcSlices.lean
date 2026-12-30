module

public import FiniteBorsuk.Plancherel
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
The one-dimensional stage in the localized two-ball estimate of
Section 7.2. The seven remaining transverse coordinates use ordinary
Lebesgue measure. Both Plancherel and the Jacobian of frequency
dilation enter the exact energy identity.
-/
@[expose] public noncomputable section
open MeasureTheory FourierTransform Filter Metric Set
open scoped RealInnerProductSpace ENNReal Classical
namespace FiniteBorsuk.HeightArc.Smooth
open RealTransfer

abbrev E := EuclideanSpace ℝ (Fin 7)
abbrev Slice := E → ℝ → ℂ

def osc (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem osc_unit (t : ℝ) : ‖osc t‖ = 1 := by
  simp [osc,Complex.norm_exp]

def signal (f : Slice) (c t : ℝ) (z : E) :=
  ∫ u, osc (c*t*u) * f z u

def energy (f : Slice) (c t : ℝ) := ∫ z, ‖signal f c t z‖^2

def mass (f : Slice) := ∫ z, ∫ u, ‖f z u‖^2

structure Supported (r : ℝ) (f : Slice) : Prop where
  measurable : Measurable (Function.uncurry f)
  bounded : ∃ b : ℝ, ∀ z u, ‖f z u‖ ≤ b
  zero : ∀ z u, z ∉ closedBall (0:E) r ∨ u ∉ Icc (-r) r → f z u = 0

theorem limited {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {μ : Measure X} {D : Set X} (hd : MeasurableSet D)
    (hD : μ D ≠ ⊤) {f : X → V} (hf : AEStronglyMeasurable f μ) {b : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ b) (hz : ∀ x ∉ D, f x = 0) :
    Integrable f μ ∧ ‖∫ x, f x ∂μ‖ ≤ b * μ.real D := by
  have : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.mpr hD
  have eq : D.indicator f = f := by
    funext x
    by_cases h : x ∈ D
    · simp [h]
    · simp [h,hz x h]
  constructor
  · have hi : IntegrableOn f D μ :=
      Integrable.of_bound hf.restrict b (Eventually.of_forall hb)
    rwa [← integrable_indicator_iff hd,eq] at hi
  · have h := norm_setIntegral_le_of_norm_le_const (μ:=μ) (s:=D) (f:=f)
      (lt_top_iff_ne_top.mpr hD) (fun x _ => hb x)
    rw [← integral_indicator hd,eq] at h
    exact h

theorem norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (h : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖^2 ∂μ := by
  have eq : lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p:=2) (by norm_num) (by simp) h,Real.sqrt_eq_rpow]
    simp only [show (2 : ENNReal).toReal = (2:ℝ) by norm_num,Real.rpow_two,one_div]
  rw [eq,Real.sq_sqrt (by positivity)]

theorem signal_fourier (f : Slice) (c t : ℝ) (z : E) :
    signal f c t z = 𝓕 (f z) (-c*t) := by
  rw [signal, Real.fourier_eq]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,Real.inner_apply,osc]
  push_cast
  ring_nf

variable {f : Slice} {r : ℝ}

theorem Supported.line (h : Supported r f) (z : E) :
    Integrable (f z) ∧ MemLp (f z) 2 := by
  obtain ⟨b,hb⟩ := h.bounded
  have hm : Measurable (f z) := h.measurable.comp (measurable_const.prodMk measurable_id)
  have hz (u : ℝ) (hu : u ∉ Icc (-r) r) := h.zero z u (Or.inr hu)
  have hi := (limited (μ:=volume) measurableSet_Icc isCompact_Icc.measure_lt_top.ne
    hm.aestronglyMeasurable (hb z) hz).1
  refine ⟨hi,(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_⟩
  refine (limited (D:=Icc (-r) r) measurableSet_Icc isCompact_Icc.measure_lt_top.ne
    ((hm.norm.pow_const 2).aestronglyMeasurable) (b:=b^2) ?_ ?_).1
  · intro u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb z u) _
  · intro u hu
    simp [hz u hu]

theorem Supported.frequency (h : Supported r f) (z : E) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t => ‖signal f c t z‖^2) ∧
    (∫ t, ‖signal f c t z‖^2) = c⁻¹ * ∫ u, ‖f z u‖^2 := by
  obtain ⟨hi,h₂⟩ := h.line z
  have hF : MemLp (𝓕 (f z)) 2 :=
    (memLp_congr_ae (p:=2) (fourier_ae hi h₂)).mp (Lp.memLp _)
  have hsq := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  simp only [signal_fourier]
  constructor
  · exact hsq.comp_mul_left' (neg_ne_zero.mpr hc.ne')
  rw [Measure.integral_comp_mul_left (fun t => ‖𝓕 (f z) t‖^2), abs_inv,abs_neg,
    abs_of_pos hc,smul_eq_mul,← norm_sq hF.aestronglyMeasurable, lpNorm_fourier hi h₂,
    norm_sq hi.aestronglyMeasurable]

theorem Supported.signal_measurable (h : Supported r f) (c : ℝ) :
    Measurable (fun p : E × ℝ => signal f c p.2 p.1) := by
  let G := fun (p : E × ℝ) (u : ℝ) => osc (c*p.2*u) * f p.1 u
  have hm : Measurable (Function.uncurry G) := by
    apply Measurable.mul
    · unfold osc
      fun_prop
    · exact h.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right (f := G) (ν:=volume)).measurable

theorem Supported.slice_weight (h : Supported r f) :
    Integrable (fun z => ∫ u, ‖f z u‖^2) := by
  obtain ⟨b,hb⟩ := h.bounded
  have H : Integrable (fun p : E × ℝ => ‖f p.1 p.2‖^2) := by
    refine (limited (D:=closedBall (0:E) r ×ˢ Icc (-r) r)
      (measurableSet_closedBall.prod measurableSet_Icc)
      ((isCompact_closedBall _ _).prod isCompact_Icc).measure_lt_top.ne
      (h.measurable.norm.pow_const 2).aestronglyMeasurable (b:=b^2) ?_ ?_).1
    · intro p
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb _ _) _
    · intro p hp
      have hz := h.zero p.1 p.2 (not_and_or.mp hp)
      simp [Function.uncurry,hz]
  exact H.integral_prod_left

theorem Supported.plancherel (h : Supported r f) {c : ℝ} (hc : 0 < c) :
    Integrable (energy f c) ∧ (∫ t, energy f c t) = c⁻¹ * mass f := by
  let G := fun z t => ‖signal f c t z‖^2
  have H : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hg : Measurable (Function.uncurry G) := (h.signal_measurable c).norm.pow_const 2
    rw [integrable_prod_iff hg.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z => (h.frequency z hc).1,?_⟩
    simp only [Function.uncurry,G,Real.norm_of_nonneg (sq_nonneg _)]
    simp_rw [fun z => (h.frequency z hc).2]
    exact h.slice_weight.const_mul _
  refine ⟨H.integral_prod_right,?_⟩
  unfold energy mass
  rw [← integral_integral_swap H,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => (h.frequency z hc).2)

end FiniteBorsuk.HeightArc.Smooth
