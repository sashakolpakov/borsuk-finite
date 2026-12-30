module

public import FiniteBorsuk.RankCapFrame
public import FiniteBorsuk.RankCapSplit
public import FiniteBorsuk.RankCapParams
public import FiniteBorsuk.RankCapBetaRaw

/-!
# The beta law of a right-line projection

There are two evaluations of the integral over an annulus. In full polar
coordinates one obtains the spherical average times a radial constant.
Splitting off the first block instead gives the beta average times another
constant. The test function 1 fixes the ratio of normalizations.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set WithLp
namespace FiniteBorsuk.RankCap

variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K]
  [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

omit [InnerProductSpace ℝ K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K]
  [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] in
lemma continuous_H (e : V K n) : Continuous (H e) :=
  (continuous_pair (K:=K) (n:=n)).comp (continuous_const.prodMk continuous_id)

namespace Split
open Beta

local notation "E" => V K (n+1)
local notation "S" => U K (n+1)
local notation "Tail" => V K n
local notation "σ" => angular K (n+1)
local notation "e₀" => Subtype.val (axis K (0 : Fin (n+1)))

private def ratio (x : E) := ‖H e₀ x‖^2 / ‖x‖^2

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] in
private lemma measurable_ratio : Measurable (ratio (K:=K) (n:=n)) :=
  ((continuous_H e₀).norm.pow 2).measurable.div (continuous_norm.pow 2).measurable

private def annulus : Set E := {x | ‖x‖ ∈ Icc (1/2 : ℝ) 1}

omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] in
private lemma annulus_measurable : MeasurableSet (annulus (K:=K) (n:=n)) :=
  measurable_norm measurableSet_Icc

omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] in
private lemma annulus_compact : IsCompact (annulus (K:=K) (n:=n)) :=
  (isCompact_closedBall (0:E) 1).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun _ hx => mem_closedBall_zero_iff.mpr hx.2

private lemma annulus_pos : 0 < (volume : Measure E).real annulus := by
  apply ENNReal.toReal_pos _ (annulus_compact.measure_ne_top)
  let W : Set E := {x | ‖x‖ ∈ Ioo (1/2:ℝ) 1}
  have ho : IsOpen W := isOpen_Ioo.preimage continuous_norm
  have he : W.Nonempty := by
    refine ⟨(3/4:ℝ) • e₀, ?_⟩
    change ‖(3/4:ℝ) • e₀‖ ∈ Ioo (1/2:ℝ) 1
    rw [norm_smul,mem_sphere_zero_iff_norm.mp (axis K (0:Fin (n+1))).property]
    norm_num
  exact (lt_of_lt_of_le (ho.measure_pos volume he)
    (measure_mono (show W ⊆ annulus from fun _ hx => Ioo_subset_Icc_self hx))).ne'

private lemma radial (f : ℝ → ℝ) :
    (∫ x in annulus, f (ratio x) ∂(volume : Measure E)) =
      (∫ x : S, f (‖H e₀ x.val‖^2) ∂(volume : Measure E).toSphere) *
      ∫ r : Ioi (0:ℝ), (Icc (1/2:ℝ) 1).indicator (fun _ => (1:ℝ)) r.val
        ∂Measure.volumeIoiPow (Module.finrank ℝ E-1) := by
  let F := annulus.indicator (fun x : E => f (ratio x))
  let G := fun r : Ioi (0:ℝ) => (Icc (1/2:ℝ) 1).indicator (fun _ => (1:ℝ)) r.val
  have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _)
    (fun x : S × Ioi (0:ℝ) => f (‖H e₀ x.1.val‖^2) * G x.2)
  have heq : (fun x : ({0}ᶜ : Set E) =>
      f (‖H e₀ (homeomorphUnitSphereProd E x).1.val‖^2) *
      G (homeomorphUnitSphereProd E x).2) = fun x => F x.val := by
    funext x
    simp only [homeomorphUnitSphereProd_apply_fst_coe,homeomorphUnitSphereProd_apply_snd_coe,
      hs_right,norm_smul,norm_inv,norm_norm,← div_eq_inv_mul,div_pow,G,F,ratio]
    by_cases hx : ‖x.val‖ ∈ Icc (1/2:ℝ) 1
    · rw [indicator_of_mem hx,mul_one,indicator_of_mem (show x.val ∈ annulus from hx)]
    · rw [indicator_of_notMem hx,mul_zero,indicator_of_notMem (show x.val ∉ annulus from hx)]
  rw [heq, integral_subtype_comap (measurableSet_singleton (0:E)).compl F,
    restrict_compl_singleton,integral_indicator annulus_measurable] at hp
  exact hp.trans (integral_prod_mul (fun x : S => f (‖H e₀ x.val‖^2)) G)

private lemma radial_prob (f : ℝ → ℝ) :
    (∫ x in annulus, f (ratio x) ∂(volume : Measure E)) =
      (volume : Measure E).real annulus * ∫ x : S, f (‖H e₀ x.val‖^2) ∂σ := by
  have h := radial (K:=K) (n:=n) (fun _ => 1)
  rw [setIntegral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  rw [radial,h,angular,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  have hm : (volume : Measure E).toSphere.real univ ≠ 0 :=
    (ENNReal.toReal_pos (fun h => (volume : Measure E).toSphere_ne_zero
      (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)).ne'
  unfold Measure.real at hm ⊢
  field_simp

variable [NeZero n] [Fact (3 ≤ n+1)]

local notation "β₀" => params K (n+1)

private abbrev massFac := coeff K * coeff Tail * (β₀).radialMass

private lemma annulus_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in annulus, f (ratio x) ∂(volume : Measure E)) =
      massFac (K:=K) (n:=n) * ∫ r in (0:ℝ)..1, r^(β₀).u * (1-r)^(β₀).v * f r := by
  have hc := annulus_compact (K:=K) (n:=n)
  have hg : ContinuousOn (fun x : E => f (ratio x)) annulus := by
    apply hf.comp_continuousOn
    refine ((continuous_H e₀).norm.pow 2).continuousOn.div
      (continuous_norm.pow 2).continuousOn ?_
    intro x hx
    exact pow_ne_zero 2 ((by norm_num : (0:ℝ) < 1/2).trans_le hx.1).ne'
  have hi := (hg.integrableOn_compact (μ := volume) hc).integrable_indicator annulus_measurable
  have hi' := (join_preserving (K:=K) (n:=n)).integrable_comp_of_integrable hi
  have hm : Measurable (fun x : E => f (ratio x)) := hf.measurable.comp measurable_ratio
  have hz := params_left K (n+1)
  have hw : Module.finrank ℝ Tail = 2*(β₀).v+2 := by
    rw [dim]
    exact params_right K (n+1)
  have hj := join_preserving (K:=K) (n:=n)
  rw [← integral_indicator annulus_measurable,← hj.map_eq,
    integral_map hj.measurable.aemeasurable
      (hm.indicator annulus_measurable).aestronglyMeasurable,
    integral_prod (fun p => annulus.indicator (fun x : E => f (ratio x))
      (Function.uncurry join p)) hi',massFac,← join_integral (β₀) hz hw f hf]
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
  simp only [Function.uncurry_apply_pair,indicator,he,ratio,axis_H,join_zero,join_norm,value]


private lemma proportional (f : ℝ → ℝ) (hf : Continuous f) :
    (volume : Measure E).real annulus * (β₀).c *
      (∫ x : S, f (‖H e₀ x.val‖^2) ∂σ) =
      massFac (K:=K) (n:=n) * ∫ r in (0:ℝ)..1, f r * (β₀).f r := by
  rw [mul_right_comm,← radial_prob,annulus_integral f hf,mul_assoc,
    ← intervalIntegral.integral_mul_const]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  unfold Beta.f
  ring

theorem calibrated (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : S, f (‖H e₀ x.val‖^2) ∂σ) = ∫ r in (0:ℝ)..1, f r * (β₀).f r := by
  have he := proportional (K:=K) (n:=n) (fun _ => 1) continuous_const
  simp only [integral_const,probReal_univ,one_smul,one_mul,mul_one,integral_f,B_zero] at he
  have h := proportional (K:=K) (n:=n) f hf
  rw [← he] at h
  exact mul_left_cancel₀ (mul_pos annulus_pos (β₀).c_pos).ne' h

end Split
variable [NeZero n] [Fact (3 ≤ n)]

local notation "S" => U K n
local notation "σ" => angular K n
local notation "β₀" => params K n

theorem beta_law (e : S) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : S, f (‖H e.val x.val‖^2) ∂σ) = ∫ r in (0:ℝ)..1, f r * (β₀).f r := by
  obtain ⟨g,hg,_⟩ := move_unit (axis K 0) e
  have hm : Continuous (fun x : S => f (‖H e.val x.val‖^2)) :=
    hf.comp (((continuous_H e.val).comp continuous_subtype_val).norm.pow 2)
  conv_lhs => rw [← (act_preserving g).map_eq,
    integral_map (act_preserving g).measurable.aemeasurable hm.aestronglyMeasurable]
  suffices h : (∫ x : S, f (‖H (axis K 0).val x.val‖^2) ∂σ) =
      ∫ r in (0:ℝ)..1, f r * (β₀).f r by
    refine Eq.trans ?_ h
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [← hg,act_H]
  have hn : 3 ≤ n := Fact.out
  cases n with
  | zero => omega
  | succ n =>
    have : NeZero n := ⟨by omega⟩
    exact Split.calibrated f hf

/-- The positive-part moment in the cap rearrangement inequality. -/
theorem beta_moment (e : S) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ x : S, max (‖H e.val x.val‖^2 - s) 0 ∂σ) =
      ∫ r in s..1, (r-s)*(β₀).f r := by
  rw [beta_law e (fun u => max (u-s) 0) (by fun_prop)]
  let g := fun r : ℝ => max (r-s) 0 * (β₀).f r
  have hc : Continuous g := by unfold g Beta.f; fun_prop
  have hzero : (∫ r in (0:ℝ)..s, g r) = ∫ _ in (0:ℝ)..s, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs0] at hr
    exact (congrArg (fun a => a * (β₀).f r)
      (max_eq_right (sub_nonpos.mpr hr.2))).trans (zero_mul _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s 1),hzero,
    intervalIntegral.integral_zero,zero_add]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs1] at hr
  exact congrArg (fun a => a * (β₀).f r) (max_eq_left (sub_nonneg.mpr hr.1))

end FiniteBorsuk.RankCap
