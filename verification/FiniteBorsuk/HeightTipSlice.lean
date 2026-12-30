import FiniteBorsuk.HeightTips
import FiniteBorsuk.HeightBalance
import FiniteBorsuk.HeightArcSwap
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Slicing the two tips in §7.2

At signed height q between 0.899s and s, the radius of a slice
is at most √(2s(s-q)). Integrating the resulting fourth power
gives the decimal bound in the paper.
-/

noncomputable section
open Set MeasureTheory Metric WithLp
open scoped RealInnerProductSpace
namespace FiniteBorsuk.Height
open HeightArc.Smooth

private abbrev Slice8 := EuclideanSpace ℝ (Fin 8)

private theorem split_tip {e : Space} (he : ‖e‖ = 1) :
    ∃ P : Space ≃ᵐ ℝ × Slice8, MeasurePreserving P ∧
      (∀ w, ⟪w,e⟫ = (P w).1) ∧
      ∀ w, ‖w‖^2 = (P w).1^2 + ‖(P w).2‖^2 := by
  let v : Space := EuclideanSpace.single 0 1
  let U : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ {e-v})ᗮ.reflection
  have hv : ‖e‖ = ‖v‖ := by simp [v,he]
  have hu : U e = v := Submodule.reflection_sub hv
  let D := (splitAxis 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 8 → ℝ)))
  have hD : MeasurePreserving D :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 8))).comp
      (split_vol 0)
  have eq (w : Space) : D w = (w 0,toLp 2 (fun i : Fin 8 => w i.succ)) := by
    change (w 0,toLp 2 (fun i : Fin 8 => w ((0:Fin 9).succAbove i))) = _
    simp
  refine ⟨U.toMeasurableEquiv.trans D,hD.comp U.measurePreserving,?_,?_⟩
  · intro w
    change ⟪w,e⟫ = (D (U w)).1
    rw [← U.inner_map_map w e,hu,eq]
    simp [v,EuclideanSpace.inner_single_right]
  · intro w
    change ‖w‖^2 = (D (U w)).1^2 + ‖(D (U w)).2‖^2
    rw [← U.norm_map w,eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,
      EuclideanSpace.real_norm_sq_eq]

private def capLimit (s : ℝ) := Ioc ((899/1000)*s) s

private def capUpper (s q : ℝ) := 5*(2*s)^4*(s-q)^4

private theorem cap_integral {s : ℝ} (hs : 0 < s) :
    (∫ q in capLimit s, capUpper s q) = 16*(101/1000)^5*s^9 := by
  have hl : 899/1000*s ≤ s := by linarith
  rw [capLimit,← intervalIntegral.integral_of_le hl]
  unfold capUpper
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => x^4),integral_pow]
  norm_num
  ring

private theorem slice_bound {s q : ℝ} (hs : 0 < s) (hq : q ∈ capLimit s) :
    volume.real (ball (0:Slice8) (Real.sqrt (2*s*(s-q)))) ≤ capUpper s q := by
  have ht := sub_nonneg.mpr hq.2
  have h := Real.sqrt_nonneg (2*s*(s-q))
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    Measure.addHaar_real_closedBall _ _ h,show Module.finrank ℝ Slice8 = 2*4 by simp [Slice8],
    pow_mul,Real.sq_sqrt (by positivity),mul_pow]
  change (2*s)^4 * (s-q)^4 * omega8 ≤ _
  unfold capUpper
  rw [mul_assoc (5:ℝ),mul_comm (5:ℝ)]
  exact mul_le_mul_of_nonneg_left omega8_bounds.2 (by positivity)

private theorem cap_upper {e : Space} (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) :
    volume.real (tip 0 e s) ≤ 16*(101/1000)^5*s^9 := by
  obtain ⟨P,hP,eq,norm⟩ := split_tip he
  have hm : MeasurableSet (tip 0 e s) :=
    measurableSet_ball.inter (measurableSet_lt measurable_const
      ((continuous_id.sub continuous_const).inner continuous_const).measurable)
  let F : Space → ℝ := (tip 0 e s).indicator 1
  have hf : Integrable F := (integrable_indicator_iff hm).mpr
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne))
  let G (p : ℝ × Slice8) := F (P.symm p)
  have hg : Integrable G := (hP.symm P).integrable_comp_of_integrable hf
  have hq : Integrable ((capLimit s).indicator (capUpper s)) := by
    have hc : Continuous (capUpper s) := by unfold capUpper; fun_prop
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [← integral_indicator_one hm,← (hP.symm P).integral_comp' F,← cap_integral hs,
    ← integral_indicator (show MeasurableSet (capLimit s) from measurableSet_Ioc)]
  change (∫ p, G p ∂volume.prod volume) ≤ _
  rw [integral_prod _ hg]
  refine integral_mono_ae hg.integral_prod_left hq (hg.prod_right_ae.mono fun q hi => ?_)
  have point (v : Slice8) (hv : P.symm (q,v) ∈ tip 0 e s) :
      q ∈ capLimit s ∧ v ∈ ball (0:Slice8) (Real.sqrt (2*s*(s-q))) := by
    obtain ⟨ha,hb⟩ := hv
    rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) hs.le,norm,
      P.apply_symm_apply] at ha
    change (899/1000)*s < ⟪P.symm (q,v)-0,e⟫ at hb
    rw [sub_zero,eq,P.apply_symm_apply] at hb
    change q^2 + ‖v‖^2 < s^2 at ha
    refine ⟨⟨hb,?_⟩,?_⟩
    · nlinarith [sq_nonneg ‖v‖]
    · rw [mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _)]
      nlinarith [sq_nonneg (s-q)]
  by_cases h : q ∈ capLimit s
  · let E := ball (0:Slice8) (Real.sqrt (2*s*(s-q)))
    rw [indicator_of_mem h]
    refine le_trans ?_ (slice_bound hs h)
    rw [← integral_indicator_one (show MeasurableSet E from measurableSet_ball)]
    apply integral_mono hi ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne))
    intro v
    simp only [G,F,indicator,Pi.one_apply]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact False.elim (h₂ (point v h₁).2)
    · exact zero_le_one
    · exact le_rfl
  · have zero : (fun v => G (q,v)) = 0 := by
      funext v
      exact indicator_of_notMem (fun hv => h (point v hv).1) _
    dsimp only
    rw [zero,indicator_of_notMem h]
    simp

/-- The two-tip loss with the printed constant, from the one-coordinate integral. -/
theorem tip_volume_sharp {e : Space} (he : ‖e‖ = 1) (x : Space) {s : ℝ} (hs : 0 < s) :
    volume.real (tip x e s ∪ tip x (-e) s) < 0.00012 * volume.real (ball x s) := by
  have bound (v : Space) (hv : ‖v‖ = 1) :
      volume.real (tip x v s) ≤ 16*(101/1000)^5*s^9 := by
    have h : (fun w => x+w) ⁻¹' tip x v s = tip 0 v s := by
      ext w
      simp [tip,mem_ball,dist_eq_norm]
    apply le_trans _ (cap_upper hv hs)
    rw [← h,Measure.real,Measure.real,measure_preimage_add]
  refine ((measureReal_union_le _ _).trans
    (add_le_add (bound e he) (bound (-e) (by rwa [norm_neg])))).trans_lt ?_
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,ball_volume _ hs.le,
    ← add_mul,mul_comm _ (volume.real (ball (0:Space) 1)),← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith only [unit_ball_bounds.1]) (pow_pos hs _)

end FiniteBorsuk.Height
