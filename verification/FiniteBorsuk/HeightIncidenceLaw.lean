import FiniteBorsuk.RealSharpTransfer
import FiniteBorsuk.HeightMeasure
import FiniteBorsuk.HeightArcSlices

/-!
# Perpendicular incidence in the order-nine annulus

The probability on orthogonal frames and the two radial laws of order
seven give a concrete positive measure. Its normalization is fixed by
real Fourier inversion using the angular laws of order eight for the
volume integrals.
-/

noncomputable section
open MeasureTheory Filter Set WithLp ShadowVerification
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height
open RealSharp RealSharp.System RealTransfer.System HeightArc.Smooth

local instance dimensionNine : Dimension := ⟨9, by decide⟩

namespace Incidence

abbrev Frames := Angle × Angle
abbrev Sample := Frames × ℝ × ℝ
abbrev frameLaw : Measure Frames := OrthogonalIncidence.measure (axis 0) (axis 1)
abbrev radialPair : Measure (ℝ × ℝ) :=
  (radii (d-2) : Measure ℝ).prod (radii (d-2) : Measure ℝ)
abbrev law : Measure Sample := frameLaw.prod radialPair

def draw (p : Sample) : Space × Space :=
  (p.2.1 • p.1.1.val,p.2.2 • p.1.2.val)

theorem draw_continuous : Continuous draw :=
  (continuous_snd.fst.smul (continuous_subtype_val.comp continuous_fst.fst)).prodMk
    (continuous_snd.snd.smul (continuous_subtype_val.comp continuous_fst.snd))

theorem draw_support :
    ∀ᵐ p ∂law, (draw p).1 ∈ Height.shell ∧ (draw p).2 ∈ Height.shell ∧
      ⟪(draw p).1,(draw p).2⟫ = 0 := by
  have ho : ∀ᵐ p ∂law, ⟪(p.1.1.val:Eucl), p.1.2.val⟫ = 0 :=
    Measure.quasiMeasurePreserving_fst.ae
      (OrthogonalIncidence.orthogonal_ae _ _ axes_orthogonal)
  have hr : ∀ᵐ u ∂radialPair, u.1 ∈ Icc (1/2:ℝ) 1 ∧ u.2 ∈ Icc (1/2:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae (radii_ae _)).and
      (Measure.quasiMeasurePreserving_snd.ae (radii_ae _))
  have he {t : ℝ} (a : Angle) (ht : t ∈ Icc (1/2:ℝ) 1) : t • a.val ∈ Height.shell := by
    change ‖t • a.val‖ ∈ Icc (1/2:ℝ) 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [ht.1]),
      mem_sphere_zero_iff_norm.mp a.prop,mul_one]
    exact ht
  filter_upwards [ho, Measure.quasiMeasurePreserving_snd.ae hr] with p hp h
  refine ⟨he _ h.1,he _ h.2,?_⟩
  simp only [draw,real_inner_smul_left,real_inner_smul_right,hp,mul_zero]

theorem bounded_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {f : X → F} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

theorem radial_ct : Continuous radial :=
  continuous_snd.smul (continuous_subtype_val.comp continuous_fst)

private theorem e_shell :
    Height.shell = (ofLp : Eucl → Fin d → ℝ) ⁻¹' RealSharp.System.shell := by
  ext x
  change ‖x‖ ∈ Icc (1/2:ℝ) 1 ↔ ofLp x ∈ RealSharp.System.shell
  rw [shell_iff,toLp_ofLp]

theorem polar_law :
    volume.restrict Height.shell = ENNReal.ofReal V • angularLaw.map radial := by
  have hfin : IsFiniteMeasure (volume.restrict Height.shell) :=
    isFiniteMeasure_restrict.mpr compact_shell.measure_ne_top
  have hfin' : IsFiniteMeasure (ENNReal.ofReal V • angularLaw.map radial) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have he := (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage shell_measurable
  have hv : V = volume.real RealSharp.System.shell := by
    rw [V,e_shell]
    exact (PiLp.volume_preserving_ofLp (Fin d)).measureReal_preimage
      shell_measurable.nullMeasurableSet
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have h := polar_shell (fun x => F (toLp 2 x))
    (F.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)))
  rw [← he.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding,
    ← e_shell, ← hv, div_eq_iff V_pos.ne'] at h
  rw [integral_smul_measure, ENNReal.toReal_ofReal V_pos.le,smul_eq_mul,mul_comm]
  exact h.trans (congrArg (· * V)
    (integral_map (μ := angularLaw) radial_ct.measurable.aemeasurable
      F.continuous.aestronglyMeasurable).symm)

end Incidence
open Incidence

/-- Unnormalized real incidence over the entire shell. -/
def incidence : Measure (Space × Space) :=
  ENNReal.ofReal ((V / scale)^2) • law.map draw

instance finite_incidence : IsFiniteMeasure incidence := by
  constructor
  rw [incidence, Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem incidence_support :
    ∀ᵐ p ∂incidence, p.1 ∈ Height.shell ∧ p.2 ∈ Height.shell ∧ ⟪p.1,p.2⟫ = 0 := by
  apply Measure.ae_smul_measure
  have h : MeasurableSet {p : Space × Space | p.1 ∈ Height.shell ∧
      p.2 ∈ Height.shell ∧ ⟪p.1,p.2⟫ = 0} :=
    (compact_shell.measurableSet.preimage measurable_fst).inter
      ((compact_shell.measurableSet.preimage measurable_snd).inter
        (isClosed_eq (by fun_prop) continuous_const).measurableSet)
  exact (ae_map_iff draw_continuous.measurable.aemeasurable h).mpr draw_support

namespace Incidence

def wave (f g : Space → ℂ) (t : ℝ) :=
  ∫ p : Space × Space, osc (t * ⟪p.1,p.2⟫) * f p.1 * g p.2

structure Test (f : Space → ℂ) : Prop where
  measurable : Measurable f
  bounded : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C
  zero : ∀ x ∉ Height.shell, f x = 0

variable {f g : Space → ℂ}

theorem Test.integrable (hf : Test f) : Integrable f := by
  obtain ⟨C,hC⟩ := hf.bounded
  have h : IsFiniteMeasure (volume.restrict Height.shell) :=
    isFiniteMeasure_restrict.mpr compact_shell.measure_ne_top
  have hI : IntegrableOn f Height.shell := bounded_integrable hf.measurable hC
  exact (integrable_indicator_iff compact_shell.measurableSet).mpr hI |>.congr
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ Height.shell
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,hf.zero _ hx])

theorem amplitude (hf : Test f) (hg : Test g) (t : ℝ) :
    Integrable (fun p : Space × Space => osc (t*⟪p.1,p.2⟫)*f p.1*g p.2) := by
  apply (hf.integrable.norm.mul_prod hg.integrable.norm).mono'
  · refine (Measurable.mul (Measurable.mul ?_ (hf.measurable.comp measurable_fst))
      (hg.measurable.comp measurable_snd)).aestronglyMeasurable
    unfold osc
    fun_prop
  · exact Eventually.of_forall fun p => by simp only [norm_mul,osc_unit,one_mul,le_refl]

theorem test_pair (hf : Test f) (hg : Test g) :
    Integrable (fun p => f p.1 * g p.2) incidence := by
  obtain ⟨a,ha⟩ := hf.bounded
  obtain ⟨b,hb⟩ := hg.bounded
  refine bounded_integrable ((hf.measurable.comp measurable_fst).mul
    (hg.measurable.comp measurable_snd)) (C := a*b) ?_
  intro p
  rw [norm_mul]
  exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha p.1))

def Identity (f g : Space → ℂ) : Prop :=
  Integrable (wave f g) ∧ (∫ p, f p.1 * g p.2 ∂incidence) = ∫ t, wave f g t

private theorem volume_moment (f g : Space → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1)
    (hf0 : ∀ x ∉ Height.shell, f x = 0) (hg0 : ∀ x ∉ Height.shell, g x = 0) (t : ℝ) :
    wave (fun x => f x) (fun x => g x) t =
      (V:ℂ)^2 * moment (f ∘ radial) (g ∘ radial) t := by
  let K (p : Space × Space) := osc (t*⟪p.1,p.2⟫) * (f p.1:ℂ) * g p.2
  have hK : Measurable K := by
    unfold K osc
    fun_prop
  have he : ∀ p ∉ Height.shell ×ˢ Height.shell, K p = 0 := by
    intro p hp
    by_cases hx : p.1 ∈ Height.shell
    · have hy : p.2 ∉ Height.shell := fun h => hp ⟨hx,h⟩
      simp [K,hg0 _ hy]
    · simp [K,hf0 _ hx]
  let P := Prod.map radial radial
  have hm : Measurable P := radial_ct.measurable.prodMap radial_ct.measurable
  have hi : Integrable (fun p => K (P p)) (angularLaw.prod angularLaw) := by
    refine bounded_integrable (hK.comp hm) (C := 1) fun p => ?_
    simp only [K,Function.comp_apply,norm_mul,osc_unit,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_one₀ (hf1 _) (abs_nonneg _) (hg1 _)
  have em : (∫ x : Space × Space, K x ∂Measure.map (Prod.map radial radial) (angularLaw.prod angularLaw)) =
      ∫ p, K (P p) ∂angularLaw.prod angularLaw :=
    integral_map hm.aemeasurable hK.aestronglyMeasurable
  change (∫ p, K p ∂volume.prod volume) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he, ← Measure.prod_restrict,
    polar_law, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.map_prod_map _ _ radial_ct.measurable radial_ct.measurable,
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal V_pos.le,
    em, integral_prod_symm _ hi, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← sq]
  apply congrArg (_ * ·)
  apply integral_congr_ae
  filter_upwards [angular_ae] with y hy
  apply integral_congr_ae
  filter_upwards [angular_ae] with x hx
  simp only [K,P,Prod.map,Function.comp_apply,osc,Complex.ofReal_mul,pointOf_eq hx,
    pointOf_eq hy,mul_assoc]
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

private theorem frame_moment (f g : Space → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) :
    (∫ p, f p.1 * g p.2 ∂incidence) =
      (V/scale)^2 * incidenceMoment (f ∘ radial) (g ∘ radial) := by
  let K (p : Space × Space) := f p.1 * g p.2
  have hK : Measurable K := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hi : Integrable (fun p => K (draw p)) law := by
    refine bounded_integrable (hK.comp draw_continuous.measurable) (C := 1) fun p => ?_
    simp only [K,Function.comp_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (hf1 _) (abs_nonneg _) (hg1 _)
  change (∫ p, K p ∂incidence) = _
  rw [incidence, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,
    integral_map draw_continuous.measurable.aemeasurable hK.aestronglyMeasurable,
    integral_prod _ hi]
  apply congrArg (_ * ·)
  apply integral_congr_ae
  exact Eventually.of_forall fun p => integral_prod_mul
    (fun r => f (r • p.1.val)) (fun r => g (r • p.2.val))

theorem identity_real_unit (f g : Space → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1)
    (hf0 : ∀ x ∉ Height.shell, f x = 0) (hg0 : ∀ x ∉ Height.shell, g x = 0) :
    Identity (fun x => f x) (fun x => g x) := by
  have hF := hf.comp radial_ct.measurable
  have hG := hg.comp radial_ct.measurable
  have h1 : ∀ p, |(f ∘ radial) p| ≤ 1 := fun p => hf1 _
  have h2 : ∀ p, |(g ∘ radial) p| ≤ 1 := fun p => hg1 _
  have e := moment_formula _ _ hF hG h1 h2
  have hi := moment_integrable hF hG h1 h2
  have hw := funext (volume_moment f g hf hg hf1 hg1 hf0 hg0)
  rw [Identity,hw]
  refine ⟨hi.const_mul _,?_⟩
  simp_rw [← Complex.ofReal_mul]
  rw [integral_const_mul,integral_complex_ofReal]
  rw [frame_moment f g hf hg hf1 hg1, Complex.ofReal_mul, ← e,
    Complex.ofReal_pow,Complex.ofReal_div]
  have hs : (scale:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr scale_pos.ne'
  field_simp

end Incidence
end FiniteBorsuk.Height
