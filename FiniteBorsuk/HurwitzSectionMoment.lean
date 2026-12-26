module

public import FiniteBorsuk.HurwitzOrbit
public import FiniteBorsuk.HurwitzSection

/-!
# Writing a polar moment as an average of four-dimensional sections

The unnormalized volume of the annulus cancels the normalization on
the second endpoint. The tail is then confined to the unit ball, and
the quaternionic phase sees only the first four coordinates.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric WithLp
open FiniteBorsuk.RealTransfer.System (radii)
open scoped Classical Quaternion

namespace FiniteBorsuk.Hurwitz.Lattice.SectionIntegral

open FiniteBorsuk.Hurwitz.Lattice.Frame

private def integrand (B : E × E → ℂ) (p : Params) (z : Arch) : ℂ :=
  annulus.indicator (fun y => B (rotate p.2.1 (p.1 • (axis 0).val),rotate p.2.1 y))
    (join z p.2.2)

private lemma coord_bound {z : Arch} {w : Tail} (h : join z w ∈ annulus) :
    z ∈ closedBall 0 1 ∧ w ∈ closedBall 0 1 := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) h.2 2
  rw [join_norm] at hs
  rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff]
  constructor <;> nlinarith [sq_nonneg ‖z‖,sq_nonneg ‖w‖]

private lemma measurable_integrand {B : E × E → ℂ} (hm : Measurable B) :
    Measurable (Function.uncurry (integrand B)) := by
  let v (a : Params × Arch) := join a.2 a.1.2.2
  have hv : Measurable v := continuous_join.measurable.comp
    (measurable_snd.prodMk measurable_fst.snd.snd)
  have hg : Measurable (fun p : Params × Arch => p.1.2.1) := measurable_fst.snd.fst
  have hx : Measurable (fun a : Params × Arch => rotate a.1.2.1 (a.1.1 • (axis 0).val)) :=
    continuous_rotate.measurable.comp
      (hg.prodMk (measurable_fst.fst.smul measurable_const))
  have hy : Measurable (fun a : Params × Arch => rotate a.1.2.1 (v a)) :=
    continuous_rotate.measurable.comp (hg.prodMk hv)
  have he := (hm.comp (hx.prodMk hy)).indicator (annulus_measurable.preimage hv)
  exact he

private lemma integrable_inner {B : E × E → ℂ} (hm : Measurable B) (hb : ∀ z, ‖B z‖ ≤ 1) :
    Integrable (fun p => ∫ z, integrand B p z) law := by
  have hi := (measurable_integrand hm).stronglyMeasurable.integral_prod_right
    (f := integrand B) (ν := (volume : Measure Arch))
  let D := closedBall (0:Arch) 1
  have hd : Integrable (D.indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  refine Integrable.of_bound hi.aestronglyMeasurable (∫ z, D.indicator (fun _ => (1:ℝ)) z) (Eventually.of_forall ?_)
  intro p
  refine norm_integral_le_of_norm_le hd (Eventually.of_forall fun z => ?_)
  by_cases he : join z p.2.2 ∈ annulus
  · rw [integrand,indicator_of_mem he,indicator_of_mem (show z ∈ D from (coord_bound he).1)]
    exact hb _
  · rw [integrand,indicator_of_notMem he,norm_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

private lemma scale_annulus (b : E → ℂ) (hm : Measurable b) (hb : ∀ y, ‖b y‖ ≤ 1) :
    (vol:ℂ) * (∫ y, b y ∂annulusLaw) =
    ∫ w, ∫ z : Arch, annulus.indicator b (join z w) ∂volume ∂tailLaw := by
  have hvol : 0 < (volume : Measure E).real annulus := vol_pos
  have ha : (vol:ℂ) * (∫ y, b y ∂annulusLaw) = ∫ y, annulus.indicator b y := by
    rw [annulusLaw,integral_smul_measure,Complex.real_smul,ENNReal.toReal_inv,
      Complex.ofReal_inv,integral_indicator annulus_measurable]
    exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hvol.ne') _
  have hi : Integrable (annulus.indicator b) volume := by
    let _ : IsFiniteMeasure ((volume : Measure E).restrict annulus) :=
      isFiniteMeasure_restrict.mpr annulus_fin
    have hi' : IntegrableOn b annulus volume :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hb)
    exact hi'.integrable_indicator annulus_measurable
  have hi' := join_preserving.integrable_comp_of_integrable hi
  rw [ha,← join_preserving.map_eq,integral_map join_preserving.measurable.aemeasurable
      (hm.indicator annulus_measurable).aestronglyMeasurable,
    integral_prod_symm (fun x => annulus.indicator b (Function.uncurry join x)) hi',tailLaw,
    ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ closedBall (0:Tail) 1
  · rw [indicator_of_mem hw]
    rfl
  · rw [indicator_of_notMem hw]
    have he (z : Arch) : join z w ∉ annulus := fun h => hw (coord_bound h).2
    simp only [Function.uncurry,indicator_of_notMem (he _),integral_zero]

private theorem section_decomposition (B : E × E → ℂ) (hm : Measurable B)
    (hb : ∀ z, ‖B z‖ ≤ 1) :
    (vol:ℂ) * (∫ p, B p ∂annulusLaw.prod annulusLaw) =
      ∫ p, ∫ z, integrand B p z ∂volume ∂law := by
  have hi := integrable_inner hm hb
  rw [orbit_split B hm hb,← integral_const_mul,law,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with r hr
  rw [← integral_const_mul,integral_prod _ hr]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  exact scale_annulus (fun y => B (rotate g (r • (axis 0).val),rotate g y))
    (hm.comp (measurable_const.prodMk (rotate g).continuous.measurable)) (fun _ => hb _)


private lemma aligned_H (p : Params) (z : Arch) :
    Frame.H (rotate p.2.1 (p.1 • (axis 0).val)) (rotate p.2.1 (join z p.2.2)) =
      Arc.e.symm (p.1 • z) := by
  rw [rotate_H,map_smul,← join_H z p.2.2,Frame.H,Frame.H,← form_smul_left]
  exact congrArg (fun x => Chart.form x (block (join z p.2.2)))
    (funext (block_smul _ _))

theorem section_moment (F G : E → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ x, |F x| ≤ 1) (hg : ∀ x, |G x| ≤ 1) (t : Arch) :
    (vol:ℂ) * polarMoment (F ∘ polarPoint) (G ∘ polarPoint) t =
      ∫ p, ∫ z : Arch, Lattice.phase (Arc.e.symm t) (Arc.e.symm (p.1 • z)) *
        sectionValue F G p z ∂volume ∂law := by
  let B (p : E × E) := realWave t p.1 p.2 * (F p.1 : ℂ) * (G p.2 : ℂ)
  have hc : Continuous block := continuous_pi fun i =>
    Arc.e.symm.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun k => PiLp.continuous_apply 2 _ (i,k)))
  have hw : Continuous (fun p : E × E => realWave t p.1 p.2) :=
    wave_continuous continuous_const (hc.comp continuous_fst) (hc.comp continuous_snd)
  have hm : Measurable B := ((hw.mul (Complex.continuous_ofReal.comp
    (hF.comp continuous_fst))).mul (Complex.continuous_ofReal.comp
      (hG.comp continuous_snd))).measurable
  have hb (p) : ‖B p‖ ≤ 1 := by
    have he : ‖realWave t p.1 p.2‖ = 1 := by simp [realWave,phase,Complex.norm_exp]
    unfold B
    rw [norm_mul,norm_mul,he,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (hf _)
  have hp := polarPoint_preserving.prod polarPoint_preserving
  have he : polarMoment (F ∘ polarPoint) (G ∘ polarPoint) t =
      ∫ p, B p ∂annulusLaw.prod annulusLaw := by
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
    rfl
  rw [he,section_decomposition B hm hb]
  refine integral_congr_ae (Eventually.of_forall fun p =>
    integral_congr_ae (Eventually.of_forall fun z => ?_))
  by_cases hz : join z p.2.2 ∈ annulus
  · simp only [integrand,B,sectionValue,indicator_of_mem hz,
      Complex.ofReal_mul,← mul_assoc]
    rw [← aligned_H p z]
    rfl
  · simp only [integrand,sectionValue,indicator_of_notMem hz,mul_zero]

end FiniteBorsuk.Hurwitz.Lattice.SectionIntegral
