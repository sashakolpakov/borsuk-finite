import FiniteBorsuk.RankCapVariation
import FiniteBorsuk.RankCapAttainMax

/-!
# The compact two-family bound

Maximize over the joint orbit of a compact pair, with dual
actions on its two members. A positive logarithmic perturbation gives
a strict inequality in every Hermitian column. This includes the
case of a vanishing first moment variation.
-/

noncomputable section

open MeasureTheory Set Filter Topology ShadowVerification
open ShadowVerification.Spherical ShadowVerification.Projective
open scoped RealInnerProductSpace Quaternion

namespace FiniteBorsuk.RankCap


private theorem Beta.incompatible (p : Beta) {a ε δ g y : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (he : 0 < ε) (hd : 0 < δ) (hg : 0 ≤ g) (hbound : g ≤ p.gamma (p.invB a))
    (hy : 0 ≤ y)
    (hineq : deriv (deriv (p.H ε)) a * g^2 + 2*(p.k:ℝ) * deriv (p.H ε) a * g +
      δ * (p.m + 2*(p.k:ℝ)*y) ≤ 0) : False := by
  have hk : 0 < (p.k:ℝ) := by exact_mod_cast p.k_pos
  have hm := p.m_pos
  have hf := p.deriv_H_pos he ha
  have hγ := p.gamma_pos (p.invB_interior ha)
  have hcross := (div_lt_div_iff₀ hγ hf).mp (p.ratio_H_gt he ha)
  have hsum : 0 < deriv (deriv (p.H ε)) a * g + 2*(p.k:ℝ) * deriv (p.H ε) a := by
    rcases le_total 0 (deriv (deriv (p.H ε)) a) with h | h
    · positivity
    · linarith only [hcross,mul_le_mul_of_nonpos_left hbound h]
  have hpen : 0 < δ * (p.m + 2*(p.k:ℝ)*y) := by positivity
  nlinarith only [hineq,hpen,mul_nonneg hsum.le hg]

variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K]
  [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n]

local notation "E" => V K n
local notation "S" => U K n
local notation "Op" => (E →L[ℝ] E)
local notation "σ" => angular K n


variable [Fact (3 ≤ n)]
local notation "d₀" => (Module.finrank ℝ E : ℝ)

local notation "β₀" => params K n
local notation "onb" => stdOrthonormalBasis ℝ E
local notation "m₀" => (Module.finrank ℝ K : ℝ)

theorem perp_exists (y : S) : ∃ x : S, H x.val y.val = 0 := by
  have hn : 3 ≤ n := Fact.out
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  obtain ⟨g,hg,_⟩ := move_unit (axis K i) y
  refine ⟨act g (axis K j),?_⟩
  rw [← hg,act_H]
  exact axis_ortho (by intro he; have := congrArg Fin.val he; simp [i,j] at this)

def Critical (A D : Set S) (x y : S) (ε δ : ℝ) : Prop :=
  ∀ e v : E, IsLocalMax (fun t =>
    (β₀).H ε (areaCurve A (column e v) t) + areaCurve D (-column e v) t +
      δ * penalty x y (column e v) t) 0

theorem critical_of_violation (A₀ : Set S) (hA₀ : IsCompact A₀)
    (B₀ : Set S) (hB₀ : IsCompact B₀)
    (hi : ∀ x ∈ A₀, ∀ y ∈ B₀, H x.val y.val ≠ 0)
    {ε : ℝ} (he : 0 < ε) (hv : 1 < (β₀).H ε ((σ).real A₀) + (σ).real B₀) :
    ∃ (A D : Set S) (x y : S) (δ : ℝ), MeasurableSet A ∧ MeasurableSet D ∧
      (σ).real A ∈ Ioo (0:ℝ) 1 ∧ 0 < δ ∧ Critical A D x y ε δ := by
  let u := axis K (0:Fin n)
  have hproper : A₀ᶜ.Nonempty := by
    have hpos : 0 < (σ).real B₀ := by linarith [(β₀).H_mem he ((σ).real A₀) |>.2]
    obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero
      (show (σ) B₀ ≠ 0 from fun h => hpos.ne' (by simp [measureReal_def,h]))
    obtain ⟨x,hx⟩ := perp_exists y
    exact ⟨x,fun ha => hi x ha y hy hx⟩
  obtain ⟨p,hp,hgt,δ,hd,hm⟩ := exists_perturbed_max A₀ hA₀ B₀ hB₀ hi ((β₀).H ε)
    ((β₀).continuous_H ε) ((β₀).H_zero ε) (fun a _ => (β₀).H_mem he a) hv u
  let T := cle p hp
  let U := cle p.swap hp.swap
  let A := action T '' A₀
  let D := action U '' B₀
  refine ⟨A,D,action T u,action U u,δ,measurable_action_image T _ hA₀.measurableSet,
    measurable_action_image U _ hB₀.measurableSet,?_,hd,?_⟩
  · have ht : (σ).real A = mass A₀ p.1 := (mass_eq A₀ _ hp.bijective).symm
    rw [ht]
    refine ⟨lt_of_le_of_ne (mass_mem A₀ p.1).1 ?_, mass_lt_one A₀ hA₀ hproper _⟩
    intro h
    rw [← h,Beta.H_zero,zero_add] at hgt
    exact hgt.not_ge (mass_mem B₀ p.2).2
  · intro e v
    let L := column e v
    let F := fun z : Op × Op => (β₀).H ε (mass A₀ z.1) + mass B₀ z.2 +
      δ * (Real.log ‖z.1 u.val‖ + Real.log ‖z.2 u.val‖)
    have ht : Tendsto (moved p L) (𝓝 0) (𝓝[{z | Dual z}] p) := by
      rw [tendsto_nhdsWithin_iff]
      have hlim : Tendsto (moved p L) (𝓝 0) (𝓝 (moved p L 0)) := (moved_cont p L).continuousAt
      rw [moved_zero] at hlim
      exact ⟨hlim, Eventually.of_forall fun t => moved_dual p hp e v t⟩
    have heq (t : ℝ) : F (moved p L t) =
        (β₀).H ε (areaCurve A L t) + areaCurve D (-L) t +
        δ * penalty (action T u) (action U u) L t +
        δ * (Real.log ‖T u.val‖ + Real.log ‖U u.val‖) := by
      change (β₀).H ε (mass A₀ ((flowOp L t).comp (T : Op))) +
        mass B₀ ((flowOp (-L) t).comp (U : Op)) +
        δ * (Real.log ‖flowOp L t (T u.val)‖ +
          Real.log ‖flowOp (-L) t (U u.val)‖) = _
      rw [mass_move,mass_move,log_move,log_move,penalty,logFlow,logFlow]
      unfold A D
      ring
    have hel : ∀ᶠ z in 𝓝[{z | Dual z}] p, F z ≤ F p := hm
    filter_upwards [ht.eventually hel] with t ht'
    have ht0 : F (moved p L t) ≤ F (moved p L 0) := by
      rw [moved_zero]
      exact ht'
    rw [heq, heq] at ht0
    exact le_of_add_le_add_right ht0

theorem critical_conditions {A D : Set S} {x y : S} {ε δ : ℝ}
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (ha : (σ).real A ∈ Ioo (0:ℝ) 1) (hc : Critical A D x y ε δ) (e v : E) :
    deriv ((β₀).H ε) ((σ).real A) * slope A e v - slope D e v +
      δ * deriv (penalty x y (column e v)) 0 = 0 ∧
    deriv (deriv ((β₀).H ε)) ((σ).real A) * (slope A e v)^2 +
      deriv ((β₀).H ε) ((σ).real A) * bend A e v + bend D e v +
      δ * (logBend x e v + logBend y e v) ≤ 0 := by
  have hi : areaCurve A (column e v) 0 ∈ Ioo (0:ℝ) 1 := by rw [areaCurve_zero]; exact ha
  have hdiff : ∀ᶠ z in 𝓝 (areaCurve A (column e v) 0), DifferentiableAt ℝ ((β₀).H ε) z := by
    filter_upwards [isOpen_Ioo.mem_nhds hi] with z hz
    exact ((β₀).hasDerivAt_H ε hz).differentiableAt
  have hh := FiniteBorsuk.Hurwitz.Profile.at_max (hc e v) (area_diff _ hA) (area_diff _ hD)
    (penalty_diff x y _) hdiff
    ((β₀).hasDerivAt_deriv_H ε hi).differentiableAt.hasDerivAt
    ((β₀).hasDerivAt_H ε hi).differentiableAt.hasDerivAt
    (area_second hA e v) (neg_area_second hD e v)
    (penalty_second x y e v).differentiableAt
  rw [areaCurve_zero,area_first hA, neg_area_first hD, (penalty_second x y e v).deriv,
    ← sub_eq_add_neg] at hh
  exact hh

theorem critical_inequality {A D : Set S} {x y : S} {ε δ : ℝ}
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (ha : (σ).real A ∈ Ioo (0:ℝ) 1) (hc : Critical A D x y ε δ)
    (e : S) (hev : moment A e.val = ⟪e.val,moment A e.val⟫ • e.val) :
    let a := (σ).real A
    let g := d₀ * ⟪e.val,moment A e.val⟫ - m₀ * a
    deriv (deriv ((β₀).H ε)) a * g^2 + 2*((β₀).k:ℝ) * deriv ((β₀).H ε) a * g +
      δ * ((β₀).m + 2*((β₀).k:ℝ)*‖H e.val y.val‖^2) ≤ 0 := by
  have hi := critical_conditions hA hD ha hc e.val
  have h1 := (hi e.val).1
  rw [penalty_first] at h1
  have h2 := Finset.sum_nonpos (s := Finset.univ) (fun i _ => (hi (onb i)).2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,slope_sq A e hev,bend_sum,logBend_sum] at h2
  have hs : slope A e.val e.val = -(d₀ * ⟪e.val,moment A e.val⟫ - m₀ * (σ).real A) := by
    rw [slope,real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp e.property]; ring
  rw [hs] at h1 h2
  dsimp only
  rw [Beta.k_eq,params_N,params_m]
  linarith only [h2,congrArg (fun t : ℝ => (d₀/2-m₀)*t) h1]

theorem no_critical {A D : Set S} {x y : S} {ε δ : ℝ}
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (ha : (σ).real A ∈ Ioo (0:ℝ) 1) (he : 0 < ε) (hd : 0 < δ)
    (hc : Critical A D x y ε δ) : False := by
  obtain ⟨e,hev,hg,_⟩ := max_moment A
  have hbound := (upper_moment A hA e ((β₀).invB_mem ((σ).real A))
    ((β₀).B_invB (Set.Ioo_subset_Icc_self ha)).symm).1
  rw [← moment_self] at hbound
  exact (β₀).incompatible ha he hd hg hbound (sq_nonneg ‖H e.val y.val‖)
    (critical_inequality hA hD ha hc e hev)

/-- The compact two-family bound, with full scalar orthogonality. -/
theorem compact_cap (A D : Set S) (hA : IsCompact A) (hD : IsCompact D)
    (hi : ∀ x ∈ A, ∀ y ∈ D, H x.val y.val ≠ 0) :
    (β₀).h ((σ).real A) + (σ).real D ≤ 1 := by
  by_contra! hv
  obtain ⟨ε,he,hv⟩ := (β₀).exists_tilt_pair (b:=(σ).real D) measureReal_nonneg hv
  obtain ⟨_,_,_,_,_,ha,hd,hi',hd',hc⟩ := critical_of_violation A hA D hD hi he hv
  exact no_critical ha hd hi' he hd' hc

end FiniteBorsuk.RankCap
