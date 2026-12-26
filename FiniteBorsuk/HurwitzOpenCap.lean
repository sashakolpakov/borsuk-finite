module

public import FiniteBorsuk.HurwitzBeta
public import FiniteBorsuk.HurwitzProfile
public import FiniteBorsuk.HurwitzRankOne

/-!
# Open caps realize the quaternionic bound

The continuous beta law determines the measure of every open cap,
by squeezing with continuous ramps at the threshold. Two orthogonal
unit vectors cannot both project to squared length greater than 1/2.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Set Metric WithLp
open scoped Quaternion RealInnerProductSpace

namespace FiniteBorsuk.Hurwitz.Lattice.Frame

/-- Bessel's inequality for two orthogonal quaternionic lines. -/
lemma bessel_pair (e x y : S) (hxy : H x.val y.val = 0) :
    ‖H e.val x.val‖^2 + ‖H e.val y.val‖^2 ≤ 1 := by
  let p (u : S) := turn (H u.val e.val) u.val
  have hp (u : S) : ‖p u‖^2 = ‖H e.val u.val‖^2 := by
    unfold p
    rw [turn_length,mem_sphere_zero_iff_norm.mp u.prop,
      one_pow,one_mul,← H_star e.val,norm_star]
  have hi (u : S) : ⟪e.val,p u⟫ = ‖H e.val u.val‖^2 := by
    have he : ⟪p u,e.val⟫ = ⟪H u.val e.val,H u.val e.val⟫ := (inner_turn _ _ _).symm
    rw [real_inner_comm,he,real_inner_self_eq_norm_sq,← H_star e.val,norm_star]
  have ho : ⟪p x,p y⟫ = 0 := by
    unfold p
    rw [← hreal,turn_H,H_turn,hxy,zero_mul,mul_zero,Quaternion.re_zero]
  have h := sq_nonneg ‖e.val - (p x + p y)‖
  rw [norm_sub_sq_real,inner_add_right,norm_add_sq_real,ho,hp,hp,hi,hi,
    mem_sphere_zero_iff_norm.mp e.prop] at h
  linarith

private lemma continuous_power (e : S) :
    Continuous (fun x : S => ‖H e.val x.val‖^2) := by
  have h (i : Fin 5) : Continuous (fun x : E => block x i) :=
    Arc.e.symm.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun k => PiLp.continuous_apply 2 _ (i,k)))
  have hc : Continuous (H e.val) := by
    unfold H Chart.form
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (h i)
  exact (hc.comp continuous_subtype_val).norm.pow 2

private def ramp (s t r : ℝ) := min 1 (max 0 ((r-s)/(t-s)))

private lemma ramp_zero {s t r : ℝ} (hst : s < t) (hr : r ≤ s) : ramp s t r = 0 := by
  unfold ramp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr)
    (sub_nonneg.mpr hst.le)),min_eq_right zero_le_one]

private lemma ramp_one {s t r : ℝ} (hst : s < t) (hr : t ≤ r) : ramp s t r = 1 := by
  exact min_eq_left ((one_le_div (sub_pos.mpr hst)).mpr
    (sub_le_sub_right hr s) |>.trans (le_max_right _ _))

private lemma ramp_nonneg (s t r : ℝ) : 0 ≤ ramp s t r :=
  le_min zero_le_one (le_max_left _ _)

private lemma continuous_ramp (s t : ℝ) : Continuous (ramp s t) := by
  unfold ramp
  fun_prop

private lemma ramp_integral {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    Profile.B t ≤ (∫ r in (0:ℝ)..1, ramp s t r * Profile.f r) ∧
      (∫ r in (0:ℝ)..1, ramp s t r * Profile.f r) ≤ Profile.B s := by
  have hw (a b : ℝ) : IntervalIntegrable (fun r => ramp s t r * Profile.f r) volume a b :=
    ((continuous_ramp s t).mul Profile.continuous_f).intervalIntegrable a b
  have hf (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ Profile.f x :=
    mul_nonneg (mul_nonneg (by norm_num) hx) (pow_nonneg (sub_nonneg.mpr hx') _)
  constructor
  · have ht' : 0 ≤ t := hs.trans hst.le
    rw [← Profile.integral_f,← intervalIntegral.integral_add_adjacent_intervals
      (hw 0 t) (hw t 1)]
    refine le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg ht' ?_) ?_
    · intro r hr
      exact mul_nonneg (ramp_nonneg _ _ _) (hf r hr.1 (hr.2.trans ht))
    · apply le_of_eq
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht] at hr
      dsimp only
      rw [ramp_one hst hr.1,one_mul]
  · have hs' := hst.le.trans ht
    have hz : (∫ r in (0:ℝ)..s, ramp s t r * Profile.f r) = 0 := by
      trans ∫ _ in (0:ℝ)..s, (0:ℝ)
      · apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hs] at hr
        dsimp only
        rw [ramp_zero hst hr.2,zero_mul]
      · rw [intervalIntegral.integral_zero]
    rw [← Profile.integral_f,← intervalIntegral.integral_add_adjacent_intervals
      (hw 0 s) (hw s 1),hz,zero_add]
    apply intervalIntegral.integral_mono_on hs' (hw s 1)
      (Profile.continuous_f.intervalIntegrable _ _)
    intro r hr
    exact mul_le_of_le_one_left (hf r (hs.trans hr.1) hr.2) (min_le_left _ _)

private lemma ramp_bounds (e : S) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    Profile.B t ≤ angular.real {x : S | s < ‖H e.val x.val‖^2} ∧
      angular.real {x : S | t < ‖H e.val x.val‖^2} ≤ Profile.B s := by
  let g := fun x : S => ‖H e.val x.val‖^2
  let A (a : ℝ) := {x : S | a < g x}
  have hm (a : ℝ) : MeasurableSet (A a) :=
    measurableSet_lt measurable_const (continuous_power e).measurable
  have hi : Integrable (fun x => ramp s t (g x)) angular :=
    ((continuous_ramp s t).comp (continuous_power e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have him (a : ℝ) : Integrable ((A a).indicator (fun _ => (1:ℝ))) angular :=
    (integrable_const _).indicator (hm a)
  have he : (∫ x, ramp s t (g x) ∂angular) =
      ∫ r in (0:ℝ)..1, ramp s t r * Profile.f r :=
    beta_law e _ (continuous_ramp s t)
  obtain ⟨h₁,h₂⟩ := ramp_integral hs hst ht
  rw [← he] at h₁ h₂
  have hmass (a : ℝ) : (∫ x, (A a).indicator (fun _ => (1:ℝ)) x ∂angular) =
      angular.real (A a) := by
    rw [integral_indicator_const _ (hm a),smul_eq_mul,mul_one]
  constructor
  · apply h₁.trans
    rw [← hmass s]
    apply integral_mono hi (him s)
    intro x
    dsimp only
    by_cases hx : x ∈ A s
    · rw [indicator_of_mem hx]
      exact min_le_left _ _
    · rw [indicator_of_notMem hx,ramp_zero hst (not_lt.mp hx)]
  · apply le_trans _ h₂
    rw [← hmass t]
    apply integral_mono (him t) hi
    intro x
    dsimp only
    by_cases hx : x ∈ A t
    · rw [indicator_of_mem hx,ramp_one hst (le_of_lt hx)]
    · rw [indicator_of_notMem hx]
      exact ramp_nonneg _ _ _

/-- The measure of an open quaternionic cap, at any interior threshold. -/
theorem open_cap_mass (e : S) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    angular.real {x : S | s < ‖H e.val x.val‖^2} = Profile.B s := by
  apply le_antisymm
  · have ht : Tendsto Profile.B (𝓝[<] s) (𝓝 (Profile.B s)) :=
      Profile.continuous_B.continuousAt.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT hs.1] with t ht'
    exact (ramp_bounds e ht'.1.le ht'.2 hs.2.le).2
  · have ht : Tendsto Profile.B (𝓝[>] s) (𝓝 (Profile.B s)) :=
      Profile.continuous_B.continuousAt.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsGT hs.2] with t ht'
    exact (ramp_bounds e hs.1.le ht'.1 ht'.2.le).1

/-- The open cap of squared projection greater than one half is independent. -/
theorem open_cap (e : S) :
    ∃ A : Set S, MeasurableSet A ∧ (∀ x ∈ A, ∀ y ∈ A, H x y ≠ 0) ∧
      5 / 256 ≤ angular.real A := by
  refine ⟨{x : S | 1/2 < ‖H e.val x.val‖^2},
    measurableSet_lt measurable_const (continuous_power e).measurable,?_,?_⟩
  · intro x hx y hy hxy
    exact (bessel_pair e x y hxy).not_gt (by
      change 1/2 < ‖H e.val x.val‖^2 at hx
      change 1/2 < ‖H e.val y.val‖^2 at hy
      linarith)
  · rw [open_cap_mass e (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by norm_num),Profile.B_half]

end FiniteBorsuk.Hurwitz.Lattice.Frame
