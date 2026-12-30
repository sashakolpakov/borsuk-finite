module

public import FiniteBorsuk.HeightArcSmooth

/-!
The two-ball localization estimates in rotated coordinates. The two
center axes are integrated on intervals of length 2.02s. The resulting
constants for the absolute tail and first moment are 10 and 50. The
ambient variables in the transverse slices use unnormalized Lebesgue
measure.
-/
@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped RealInnerProductSpace ENNReal Classical
namespace FiniteBorsuk.HeightArc.Smooth

/-- Move a nonnegative Fourier weight through an average and then
apply a pointwise L¹ estimate. -/
theorem integrate_parameter {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {K : X → ℝ → ℂ} {w : ℝ → ℝ} {e : X → ℝ}
    (hm : Measurable (Function.uncurry K)) (hw : Measurable w)
    (hn : ∀ t, 0 ≤ w t) (he : Integrable e μ)
    (h : ∀ᵐ x ∂μ, Integrable (fun t => w t * ‖K x t‖) ∧
      (∫ t, w t * ‖K x t‖) ≤ e x) :
    Integrable (fun t => w t * ‖∫ x, K x t ∂μ‖) ∧
      (∫ t, w t * ‖∫ x, K x t ∂μ‖) ≤ ∫ x, e x ∂μ := by
  let F : X → ℝ → ℝ := fun x t => w t * ‖K x t‖
  have hf : Measurable (Function.uncurry F) := (hw.comp measurable_snd).mul hm.norm
  have hF (x : X) (t : ℝ) : 0 ≤ F x t := mul_nonneg (hn _) (norm_nonneg _)
  have hi : Integrable (Function.uncurry F) (μ.prod volume) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    refine ⟨h.mono fun _ hx => hx.1, he.mono' ?_ ?_⟩
    · exact (hf.stronglyMeasurable.norm.integral_prod_right' (ν:=volume)).aestronglyMeasurable
    · filter_upwards [h] with x hx
      simp only [Function.uncurry,Real.norm_of_nonneg (hF x _)]
      rw [Real.norm_of_nonneg (integral_nonneg (hF x))]
      exact hx.2
  have le (t : ℝ) : w t * ‖∫ x, K x t ∂μ‖ ≤ ∫ x, F x t ∂μ := by
    unfold F
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hn _)
  have hk : Measurable (fun t => ∫ x, K x t ∂μ) :=
    (hm.stronglyMeasurable.integral_prod_left (μ:=μ)).measurable
  have hk' : Integrable (fun t => w t * ‖∫ x, K x t ∂μ‖) := by
    apply hi.integral_prod_right.mono' (hw.mul hk.norm).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hn _) (norm_nonneg _))]
    exact le t
  refine ⟨hk',(integral_mono hk' hi.integral_prod_right le).trans ?_⟩
  dsimp only [Function.uncurry]
  rw [← integral_integral_swap hi]
  exact integral_mono_ae hi.integral_prod_left he (h.mono fun _ hx => hx.2)

abbrev Sheet := ℝ → Slice

structure SheetSupport (s : ℝ) (F : Sheet) : Prop where
  measurable : Measurable (fun p : ℝ × E × ℝ => F p.1 p.2.1 p.2.2)
  bounded : ∃ b : ℝ, ∀ a z u, ‖F a z u‖ ≤ b
  zero : ∀ a z u, z ∉ closedBall (0:E) (radius s) ∨ u ∉ Icc (-(radius s)) (radius s) →
      F a z u = 0

variable {F G : Sheet} {s x y : ℝ}

theorem SheetSupport.slice (hf : SheetSupport s F) (a : ℝ) :
    Supported (radius s) (F a) := by
  obtain ⟨b,hb⟩ := hf.bounded
  exact ⟨hf.measurable.comp (measurable_const.prodMk measurable_id), ⟨b,hb a⟩,hf.zero a⟩

def interval (s x : ℝ) := Icc (x - radius s) (x + radius s)
def strip (s x : ℝ) : Measure ℝ := volume.restrict (interval s x)
instance (s x : ℝ) : IsFiniteMeasure (strip s x) :=
  isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne

def pairLaw (s x y : ℝ) := (strip s x).prod (strip s y)
instance (s x y : ℝ) : IsFiniteMeasure (pairLaw s x y) := by unfold pairLaw; infer_instance

def cost (s x : ℝ) (F : Sheet) := Real.sqrt (∫ a, mass (F a) ∂strip s x)
def both (s x y : ℝ) (F G : Sheet) (t : ℝ) :=
  ∫ p, fixed (F p.1) (G p.2) p.1 p.2 t ∂pairLaw s x y

theorem strip_size (hs : 0 < s) (x : ℝ) :
    (strip s x).real univ = 2 * radius s := by
  rw [strip,measureReal_restrict_apply_univ,interval,Real.volume_real_Icc,
    show x + radius s - (x - radius s) = 2*radius s by ring,
    max_eq_left (show 0 ≤ 2*radius s by unfold radius; positivity)]

theorem SheetSupport.mass_integrable (hf : SheetSupport s F) (x : ℝ) :
    Integrable (fun a => mass (F a)) (strip s x) := by
  obtain ⟨b,hb⟩ := hf.bounded
  let G := fun (p : ℝ × E) (u : ℝ) => ‖F p.1 p.2 u‖^2
  have hm : Measurable (Function.uncurry G) :=
    (hf.measurable.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).norm.pow_const 2
  have hg : StronglyMeasurable (fun p : ℝ × E => ∫ u, G p u) :=
    hm.stronglyMeasurable.integral_prod_right (ν:=volume)
  let r := radius s
  let I := Icc (-r) r
  let D := closedBall (0:E) r
  have hi (p : ℝ × E) : ‖∫ u, G p u‖ ≤ b^2 * volume.real I := by
    refine (limited (f:=G p) measurableSet_Icc isCompact_Icc.measure_lt_top.ne
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_ ?_).2
    · intro u
      unfold G
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb _ _ _) _
    · intro u hu
      simp [G,hf.zero _ _ _ (Or.inr hu)]
  refine Integrable.of_bound (hg.integral_prod_right' (ν:=volume)).aestronglyMeasurable
    (b^2 * volume.real I * volume.real D) (Eventually.of_forall fun a => ?_)
  refine (limited (f:=fun z => ∫ u, G (a,z) u) measurableSet_closedBall
    measure_closedBall_lt_top.ne (hg.measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (fun z => hi (a,z)) ?_).2
  intro z hz
  simp [G,hf.zero a z _ (Or.inl hz)]

theorem SheetSupport.sqrt_mass (hf : SheetSupport s F) (hs : 0 < s) (x : ℝ) :
    Integrable (fun a => Real.sqrt (mass (F a))) (strip s x) ∧
    (∫ a, Real.sqrt (mass (F a)) ∂strip s x) ≤ Real.sqrt (2 * radius s) * cost s x F := by
  let μ := strip s x
  let U := fun a => Real.sqrt (mass (F a))
  have h := hf.mass_integrable x
  have hm : AEStronglyMeasurable U μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable
  have nn (a : ℝ) : 0 ≤ mass (F a) := by unfold mass; positivity
  have sq (a : ℝ) : U a ^ 2 = mass (F a) := Real.sq_sqrt (nn _)
  have hU : MemLp U 2 μ := (memLp_two_iff_integrable_sq hm).mpr (by simpa only [sq] using h)
  have hi : Integrable U μ := hU.integrable (by norm_num)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun _ => 1) (g:=U) (μ:=μ) (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (memLp_const _) (by simpa using hU)
  refine ⟨hi,?_⟩
  simp only [Real.rpow_two,sq] at hh
  simpa only [one_mul,one_pow,integral_const,smul_eq_mul,mul_one,
    μ,strip_size hs,cost,Real.sqrt_eq_rpow,one_div,U] using hh

theorem SheetSupport.joint_signal (hf : SheetSupport s F) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × E) => signal (F p.1.1) p.1.2 p.2.1 p.2.2) := by
  let H := fun (p : (ℝ × ℝ) × (ℝ × E)) (u : ℝ) =>
    osc (p.1.2 * p.2.1 * u) * F p.1.1 p.2.2 u
  have hm : Measurable (Function.uncurry H) := by
    apply Measurable.mul
    · unfold osc
      fun_prop
    · exact hf.measurable.comp (measurable_fst.fst.fst.prodMk
        (measurable_fst.snd.snd.prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right (f:=H) (ν:=volume)).measurable

theorem joint_fixed (hf : SheetSupport s F) (hg : SheetSupport s G) :
    Measurable (Function.uncurry (fun p : ℝ × ℝ => fixed (F p.1) (G p.2) p.1 p.2)) := by
  let H := fun (p : ((ℝ × ℝ) × ℝ) × E) (z : E) =>
    Complex.exp (2 * Real.pi * Complex.I * p.1.2 * ⟪z,p.2⟫) *
      signal (F p.1.1.1) p.1.1.2 p.1.2 z * signal (G p.1.1.2) p.1.1.1 p.1.2 p.2
  have hm : Measurable (Function.uncurry H) := by
    apply Measurable.mul
    · apply Measurable.mul
      · fun_prop
      · exact hf.joint_signal.comp (f:=fun p : (((ℝ × ℝ) × ℝ) × E) × E =>
          (p.1.1.1,(p.1.1.2,p.2))) (by fun_prop)
    · exact hg.joint_signal.comp (f:=fun p : (((ℝ × ℝ) × ℝ) × E) × E =>
        ((p.1.1.1.2,p.1.1.1.1),(p.1.1.2,p.1.2))) (by fun_prop)
  exact ((hm.stronglyMeasurable.integral_prod_right (f:=H) (ν:=volume)).integral_prod_right'
    (ν:=volume)).measurable


theorem strip_ae (hx : 1/3 ≤ x - radius s) :
    ∀ᵐ a ∂strip s x, 1/3 ≤ a :=
  (ae_restrict_mem measurableSet_Icc).mono (fun _ ha => hx.trans ha.1)

theorem both_weighted (hf : SheetSupport s F) (hg : SheetSupport s G)
    (hs : 0 < s) (hx : 1/3 ≤ x - radius s) (hy : 1/3 ≤ y - radius s)
    {w : ℝ → ℝ} {C : ℝ} (hm : Measurable w) (hn : ∀ t, 0 ≤ w t)
    (hp : 0 ≤ C) (hw : Accept (radius s) w C) :
    Integrable (fun t => w t * ‖both s x y F G t‖) ∧
      (∫ t, w t * ‖both s x y F G t‖) ≤
        3*C*(2*radius s)*cost s x F*cost s y G := by
  let U := fun a => Real.sqrt (mass (F a))
  let V := fun a => Real.sqrt (mass (G a))
  let K := fun p : ℝ × ℝ => fixed (F p.1) (G p.2) p.1 p.2
  let e := fun p : ℝ × ℝ => 3*C*(U p.1 * V p.2)
  obtain ⟨hU,hU'⟩ := hf.sqrt_mass hs x
  obtain ⟨hV,hV'⟩ := hg.sqrt_mass hs y
  have he : Integrable e (pairLaw s x y) :=
    (hU.mul_prod hV).const_mul _
  have h : ∀ᵐ p ∂pairLaw s x y, Integrable (fun t => w t * ‖K p t‖) ∧
      (∫ t, w t * ‖K p t‖) ≤ e p := by
    unfold pairLaw
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (strip_ae hx),
      Measure.quasiMeasurePreserving_snd.ae (strip_ae hy)] with p ha hc
    obtain ⟨hi,hle⟩ := fixed_weighted (hf.slice p.1) (hg.slice p.2) ha hc hm hn hp hw
    exact ⟨hi,hle.trans_eq (mul_assoc _ _ _)⟩
  obtain ⟨hi,hle⟩ := integrate_parameter (joint_fixed hf hg) hm hn he h
  refine ⟨hi,hle.trans ?_⟩
  unfold e pairLaw
  rw [integral_const_mul, integral_prod_mul]
  have hr : 0 ≤ 2*radius s := by unfold radius; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hU' hV'
    (integral_nonneg fun _ => Real.sqrt_nonneg _) (by unfold cost; positivity))
      (by positivity : 0 ≤ 3*C)).trans ?_
  rw [mul_mul_mul_comm (Real.sqrt (2*radius s)),← sq, Real.sq_sqrt hr]
  exact le_of_eq (by ring)

theorem both_tail (hf : SheetSupport s F) (hg : SheetSupport s G)
    (hs : 0 < s) (hx : 1/3 ≤ x - radius s) (hy : 1/3 ≤ y - radius s)
    {W : ℝ} (hW : 0 < W) :
    IntegrableOn (fun t => ‖both s x y F G t‖) {t : ℝ | W < |t|} ∧
      (∫ t in {t : ℝ | W < |t|}, ‖both s x y F G t‖) ≤
        10*s*W^((-7:ℝ)/2)*cost s x F*cost s y G := by
  let D := {t : ℝ | W < |t|}
  have hd : MeasurableSet D := measurableSet_lt measurable_const (show Measurable (fun t : ℝ => |t|) by fun_prop)
  have hw : Measurable (D.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hd
  have hn (t : ℝ) : 0 ≤ D.indicator (fun _ => (1:ℝ)) t :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  obtain ⟨hi,h⟩ := both_weighted hf hg hs hx hy hw hn (by positivity) (tail_ok _ hW)
  have eq (t : ℝ) : D.indicator (fun _ => (1:ℝ)) t * ‖both s x y F G t‖ =
      D.indicator (fun z => ‖both s x y F G z‖) t := by
    by_cases h : t ∈ D <;> simp [h]
  simp only [eq] at hi h
  rw [integral_indicator hd] at h
  refine ⟨(integrable_indicator_iff hd).mp hi,h.trans ?_⟩
  have hc (X : Sheet) (z : ℝ) : 0 ≤ cost s z X := Real.sqrt_nonneg _
  have hp : 0 ≤ W^((-7:ℝ)/2) := by positivity
  unfold radius
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hs.le hp) (hc F x)) (hc G y)]

theorem both_moment (hf : SheetSupport s F) (hg : SheetSupport s G)
    (hs : 0 < s) (hx : 1/3 ≤ x - radius s) (hy : 1/3 ≤ y - radius s) :
    Integrable (fun t => |t| * ‖both s x y F G t‖) ∧
      (∫ t, |t| * ‖both s x y F G t‖) ≤ 50*s^6*cost s x F*cost s y G := by
  obtain ⟨hi,h⟩ := both_weighted hf hg hs hx hy (show Measurable (fun t : ℝ => |t|) by fun_prop) abs_nonneg
    (by positivity) (moment_ok hs)
  refine ⟨hi,h.trans ?_⟩
  have hc (X : Sheet) (z : ℝ) : 0 ≤ cost s z X := Real.sqrt_nonneg _
  unfold radius
  nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg hs.le 6) (hc F x)) (hc G y)]

end FiniteBorsuk.HeightArc.Smooth
