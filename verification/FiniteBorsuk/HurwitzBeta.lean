module

public import FiniteBorsuk.HurwitzBetaRaw

/-!
# The beta law of a quaternionic projection

The squared projection onto any unit quaternionic line in quaternionic
dimension five has density 72 r (1 − r)⁷ on [0,1]. Integrating the
positive part above a threshold gives the cap moment.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set WithLp
open FiniteBorsuk.RealTransfer.System (radii radii_ae)
open scoped Quaternion

namespace FiniteBorsuk.Hurwitz.Lattice
open FiniteBorsuk.Hurwitz.Lattice.Frame

namespace Beta

private lemma continuous_pair (e : E) : Continuous (H e) := by
  have h (i : Fin 5) : Continuous (fun x : E => block x i) :=
    Arc.e.symm.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun k => PiLp.continuous_apply 2 _ (i,k)))
  unfold H Chart.form
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (h i)

private lemma scale (e : E) (x : E) (c : ℝ) :
    H e (c • x) = c • H e x := by
  rw [H,H,← form_smul_right]
  exact congrArg (Chart.form (block e)) (funext (block_smul _ _))

private def ratio (x : E) := ‖H (axis 0).val x‖^2 / ‖x‖^2

private lemma measurable_ratio : Measurable ratio :=
  ((continuous_pair _).norm.pow 2).measurable.div (continuous_norm.pow 2).measurable

private lemma radial (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : S, f (‖H (axis 0).val x.val‖^2) ∂angular) =
      ∫ x, f (ratio x) ∂annulusLaw := by
  have hp : MeasurePreserving Prod.fst (polarLaw : Measure Polar) angular :=
    measurePreserving_fst (μ := angular) (ν := (radii 19 : Measure ℝ))
  have hg : Continuous (fun x : S => f (‖H (axis 0).val x.val‖^2)) :=
    hf.comp (((continuous_pair _).comp continuous_subtype_val).norm.pow 2)
  have hm : Measurable (fun x => f (ratio x)) := hf.measurable.comp measurable_ratio
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable,
    ← polarPoint_preserving.map_eq,integral_map polarPoint_preserving.measurable.aemeasurable
      hm.aestronglyMeasurable]
  have ht : ∀ᵐ x ∂(polarLaw : Measure Polar), x.2 ∈ Icc (1/2:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (radii_ae 19)
  apply integral_congr_ae
  filter_upwards [ht] with p h
  have ht' : 0 < p.2 := (by norm_num : (0:ℝ) < 1/2).trans_le h.1
  dsimp only [ratio]
  rw [polarPoint_eq h,scale,norm_smul,norm_smul,mem_sphere_zero_iff_norm.mp p.1.prop,
    mul_one,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht'.ne'))]

private lemma annulus_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f (ratio x) ∂annulusLaw) =
      (volume annulus).toReal⁻¹ * (mass * ∫ r in (0:ℝ)..1, r * (1-r)^7 * f r) := by
  have hc : IsCompact annulus :=
    (isCompact_closedBall (0:E) 1).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun _ hx => mem_closedBall_zero_iff.mpr hx.2
  have hg : ContinuousOn (fun x => f (ratio x)) annulus := by
    apply hf.comp_continuousOn
    refine ((continuous_pair _).norm.pow 2).continuousOn.div
      (continuous_norm.pow 2).continuousOn ?_
    intro x hx
    exact pow_ne_zero 2 ((by norm_num : (0:ℝ) < 1/2).trans_le hx.1).ne'
  have hi := (hg.integrableOn_compact (μ := volume) hc).integrable_indicator annulus_measurable
  have hi' := join_preserving.integrable_comp_of_integrable hi
  have hm : Measurable (fun x => f (ratio x)) := hf.measurable.comp measurable_ratio
  rw [annulusLaw,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ← integral_indicator annulus_measurable,← join_preserving.map_eq,
    integral_map join_preserving.measurable.aemeasurable
      (hm.indicator annulus_measurable).aestronglyMeasurable,
    integral_prod (fun p => annulus.indicator (fun x => f (ratio x))
      (Function.uncurry join p)) hi',← join_integral f hf]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  have he : join z w ∈ annulus ↔ ‖z‖^2 + ‖w‖^2 ∈ Icc (1/4:ℝ) 1 := by
    rw [← join_norm]
    change ‖join z w‖ ∈ Icc (1/2:ℝ) 1 ↔ _
    rw [mem_Icc,mem_Icc]
    have h := norm_nonneg (join z w)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith
  simp only [Function.uncurry_apply_pair,indicator,he,ratio,join_H,
    LinearIsometryEquiv.norm_map,join_norm,value]

private lemma normalize :
    (volume annulus).toReal⁻¹ * mass = 72 := by
  have h := radial (fun _ => 1) continuous_const
  rw [annulus_integral _ continuous_const,integral_one] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith

lemma move (e : S) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : S, f (‖H e.val x.val‖^2) ∂angular) =
      ∫ x : S, f (‖H (axis 0).val x.val‖^2) ∂angular := by
  obtain ⟨g,hg,_⟩ := move_unit (axis 0) e
  have hm : Continuous (fun x : S => f (‖H e.val x.val‖^2)) :=
    hf.comp (((continuous_pair _).comp continuous_subtype_val).norm.pow 2)
  conv_lhs => rw [← (act_preserving g).map_eq,
    integral_map (act_preserving g).measurable.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← hg,act_H]

end Beta

/-- Squared projections onto quaternionic lines have law Beta(2,8). -/
theorem beta_law (e : S) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : S, f (‖H e.val x.val‖^2) ∂angular) =
      ∫ r in (0:ℝ)..1, f r * (72*r*(1-r)^7) := by
  rw [Beta.move e f hf,Beta.radial f hf,Beta.annulus_integral f hf,← mul_assoc,
    Beta.normalize,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  ring

/-- The positive-part moment in the cap rearrangement inequality. -/
theorem beta_moment (e : S) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ x : S, max (‖H e.val x.val‖^2 - s) 0 ∂angular) =
      ∫ r in s..1, (r-s)*(72*r*(1-r)^7) := by
  rw [beta_law e (fun u => max (u-s) 0) (by fun_prop)]
  let g := fun r : ℝ => max (r-s) 0 * (72*r*(1-r)^7)
  have hc : Continuous g := by unfold g; fun_prop
  have hzero : (∫ r in (0:ℝ)..s, g r) = ∫ _ in (0:ℝ)..s, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs0] at hr
    exact (congrArg (fun a => a * (72*r*(1-r)^7))
      (max_eq_right (sub_nonpos.mpr hr.2))).trans (zero_mul _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s 1),hzero,
    intervalIntegral.integral_zero,zero_add]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs1] at hr
  exact congrArg (fun a => a * (72*r*(1-r)^7)) (max_eq_left (sub_nonneg.mpr hr.1))

end FiniteBorsuk.Hurwitz.Lattice
