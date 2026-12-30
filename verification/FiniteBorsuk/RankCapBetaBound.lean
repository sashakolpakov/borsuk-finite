module

public import FiniteBorsuk.RankCapBeta
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The sharp first-moment bound and rigidity of the optimizing set -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology

namespace FiniteBorsuk.RankCap

theorem Beta.gamma_integral (p : Beta) (s : ℝ) :
    p.gamma s = p.N * (∫ r in s..1, (r-s)*p.f r) + (p.N*s-p.m) * p.B s := by
  rw [← p.integral_gamma s, ← p.integral_f s,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro x _
    ring
  · exact (by unfold Beta.f; fun_prop :
      Continuous (fun r => p.N * ((r-s)*p.f r))).intervalIntegrable _ _
  · exact (continuous_const.mul p.continuous_f).intervalIntegrable _ _

variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K]
  [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n] [Fact (3 ≤ n)]

local notation "E" => V K n
local notation "S" => U K n
local notation "σ" => angular K n
local notation "β₀" => params K n
local notation "m₀" => (Module.finrank ℝ K : ℝ)
local notation "d₀" => (Module.finrank ℝ E : ℝ)

omit [InnerProductSpace ℝ K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] [NeZero n] [Fact (3 ≤ n)] in
theorem continuous_proj_sq (e : E) : Continuous (fun x : S => ‖H e x.val‖^2) :=
  ((continuous_H e).comp continuous_subtype_val).norm.pow 2

private lemma unit_moment (e : S) :
    d₀ * (∫ x : S, ‖H e.val x.val‖^2 ∂σ) = m₀ := by
  have h := (β₀).gamma_integral 0
  rw [← beta_moment e le_rfl zero_le_one,params_m,params_N] at h
  simp only [sub_zero,max_eq_left (sq_nonneg _),Beta.gamma_zero,Beta.B_zero] at h
  linarith

theorem full_moment (e : E) :
    d₀ * (∫ x : S, ‖H e x.val‖^2 ∂σ) = m₀ * ‖e‖^2 := by
  by_cases he : e = 0
  · subst e
    simp [H]
  have hn := norm_ne_zero_iff.mpr he
  let u : S := ⟨‖e‖⁻¹ • e,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn]⟩
  have hu : ‖e‖ • u.val = e := smul_inv_smul₀ hn e
  have hs (x : S) : ‖H e x.val‖^2 = ‖e‖^2 * ‖H u.val x.val‖^2 := by
    have h : H e x.val = ‖e‖ • H u.val x.val := by rw [← hs_left,hu]
    rw [h,norm_smul,norm_norm,mul_pow]
  simp_rw [hs]
  rw [integral_const_mul,mul_left_comm,unit_moment,mul_comm]

/-- A continuous triangular test collapsing to a point suffices to
exclude positive mass at the threshold. -/
theorem projection_ne (e : S) (s : ℝ) : ∀ᵐ x : S ∂σ, ‖H e.val x.val‖^2 ≠ s := by
  let F (l : ℕ) (r : ℝ) := max (1 - (l:ℝ)*|r-s|) 0
  have hc (l : ℕ) : Continuous (F l) := by unfold F; fun_prop
  let g (r : ℝ) := (β₀).f r
  have hg : Continuous g := (β₀).continuous_f
  have hlim : Tendsto (fun l => ∫ r in Ioc (0:ℝ) 1, F l r * g r) atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ:=volume.restrict (Ioc (0:ℝ) 1)) (G:=ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun r => ‖g r‖)
    · intro l
      exact ((hc l).mul hg).aestronglyMeasurable
    · exact (hg.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · intro l
      exact Eventually.of_forall fun r => by
        rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ F l r from le_max_right _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (max_le (sub_le_self _ (by positivity)) zero_le_one)
    · have hn : ∀ᵐ r : ℝ, r ≠ s := by simp [ae_iff]
      filter_upwards [ae_restrict_of_ae hn] with r hr
      have hp := abs_pos.mpr (sub_ne_zero.mpr hr)
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/|r-s|))]
        with l hl
      dsimp only [F]
      rw [max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hp).mp hl)),zero_mul]
  let A := {x : S | ‖H e.val x.val‖^2 = s}
  have hm : MeasurableSet A := (isClosed_eq (continuous_proj_sq _) continuous_const).measurableSet
  have hle : (σ).real A ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    apply Eventually.of_forall
    intro l
    dsimp only [g]
    rw [← intervalIntegral.integral_of_le zero_le_one,← beta_law e _ (hc l),
      ← integral_indicator_one hm]
    apply integral_mono ((integrable_const (1:ℝ)).indicator hm)
      (((hc l).comp (continuous_proj_sq _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    intro x
    by_cases hx : x ∈ A
    · change ‖H e.val x.val‖^2 = s at hx
      simp [F,A,hx]
    · rw [indicator_of_notMem hx]
      exact le_max_right _ _
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hle measureReal_nonneg)

/-- The upper cap is the unique optimizer up to a null set. -/
theorem upper_moment (A : Set S) (hA : MeasurableSet A) (e : S) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (he : (σ).real A = (β₀).B s) :
    let a := d₀ * (∫ x in A, ‖H e.val x.val‖^2 ∂σ) - m₀ * (σ).real A
    a ≤ (β₀).gamma s ∧
      (a = (β₀).gamma s → A =ᵐ[σ] {x : S | s < ‖H e.val x.val‖^2}) := by
  let g (x : S) := ‖H e.val x.val‖^2
  have hg : Continuous g := continuous_proj_sq _
  have hi : Integrable g σ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let D (x : S) := max (g x - s) 0 - A.indicator (fun y => g y - s) x
  have hD : 0 ≤ D := by
    intro x
    unfold D
    apply sub_nonneg.mpr
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact le_max_left _ _
    · rw [indicator_of_notMem hx]
      exact le_max_right _ _
  have hplus : Integrable (fun x => max (g x - s) 0) σ :=
    ((hg.sub continuous_const).max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hind : Integrable (A.indicator (fun y => g y - s)) σ := (hi.sub (integrable_const s)).indicator hA
  have hdiff : (β₀).gamma s - (d₀ * (∫ x in A, g x ∂σ) - m₀ * (σ).real A) =
      d₀ * (∫ x, D x ∂σ) := by
    rw [(β₀).gamma_integral,params_N,params_m,← beta_moment e hs.1 hs.2]
    unfold D
    rw [integral_sub hplus hind,integral_indicator hA,
      integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul,he]
    unfold g
    ring
  have hp : 0 < d₀ := by exact_mod_cast Module.finrank_pos (R:=ℝ) (M:=E)
  constructor
  · exact sub_nonneg.mp (hdiff.symm ▸ mul_nonneg hp.le (integral_nonneg hD))
  · intro hh
    have hz : (∫ x, D x ∂σ) = 0 := (mul_eq_zero.mp (hdiff.symm.trans (sub_eq_zero.mpr hh.symm))).resolve_left hp.ne'
    have hd := (integral_eq_zero_iff_of_nonneg hD (hplus.sub hind)).mp hz
    filter_upwards [hd,projection_ne e s] with x hx hne
    apply propext
    change max (g x-s) 0 - A.indicator (fun y => g y-s) x = 0 at hx
    change g x ≠ s at hne
    change x ∈ A ↔ s < g x
    by_cases ha : x ∈ A
    · rw [indicator_of_mem ha] at hx
      exact iff_of_true ha (lt_of_le_of_ne (by linarith [le_max_right (g x-s) 0]) hne.symm)
    · rw [indicator_of_notMem ha] at hx
      exact iff_of_false ha (not_lt.mpr (by linarith [le_max_left (g x-s) 0]))

end FiniteBorsuk.RankCap
