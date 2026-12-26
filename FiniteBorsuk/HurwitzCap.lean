import FiniteBorsuk.HurwitzVariation
import FiniteBorsuk.HurwitzCapComparison
import FiniteBorsuk.HurwitzAttainMax

/-!
# The quaternionic independent-set bound in order five

Maximize over the projective orbit of one compact set, with dual
actions on the two copies. A positive logarithmic perturbation gives
a strict inequality in every quaternionic column. This includes the
case of a vanishing first moment variation.
-/

noncomputable section

open MeasureTheory Set Filter Topology ShadowVerification
open ShadowVerification.Spherical ShadowVerification.Projective
open scoped RealInnerProductSpace Quaternion

namespace FiniteBorsuk.Hurwitz.Lattice.Frame


def Critical (A D : Set S) (x y : S) (ε δ : ℝ) : Prop :=
  ∀ e v : E, IsLocalMax (fun t =>
    Profile.H ε (areaCurve A (column e v) t) + areaCurve D (-column e v) t +
      δ * penalty x y (column e v) t) 0

theorem critical_of_violation (K : Set S) (hK : IsCompact K)
    (hi : ∀ x ∈ K, ∀ y ∈ K, H x y ≠ 0)
    {ε : ℝ} (he : 0 < ε) (hv : 1 < Profile.H ε (angular.real K) + angular.real K) :
    ∃ (A D : Set S) (x y : S) (δ : ℝ), MeasurableSet A ∧ MeasurableSet D ∧
      angular.real A ∈ Ioo (0:ℝ) 1 ∧ 0 < δ ∧ Critical A D x y ε δ := by
  let u := axis 0
  obtain ⟨p,hp,hgt,δ,hd,hm⟩ := exists_perturbed_max K hK hi (Profile.H ε)
    (Profile.continuous_H ε) (Profile.H_zero ε) (fun a _ => Profile.H_mem he a) hv u
  let T := cle p hp
  let U := cle p.swap hp.swap
  let A := action T '' K
  let D := action U '' K
  refine ⟨A,D,action T u,action U u,δ,measurable_action_image T _ hK.measurableSet,
    measurable_action_image U _ hK.measurableSet,?_,hd,?_⟩
  · have ht : angular.real A = mass K p.1 := (mass_eq K _ hp.bijective).symm
    rw [ht]
    refine ⟨lt_of_le_of_ne (mass_mem K p.1).1 ?_, mass_lt_one K hK hi _⟩
    intro h
    rw [← h,Profile.H_zero,zero_add] at hgt
    exact hgt.not_ge (mass_mem K p.2).2
  · intro e v
    let L := column e v
    let F := fun z : Op × Op => Profile.H ε (mass K z.1) + mass K z.2 +
      δ * (Real.log ‖z.1 u.val‖ + Real.log ‖z.2 u.val‖)
    have ht : Tendsto (moved p L) (𝓝 0) (𝓝[{z | Dual z}] p) := by
      rw [tendsto_nhdsWithin_iff]
      have hlim : Tendsto (moved p L) (𝓝 0) (𝓝 (moved p L 0)) := (moved_cont p L).continuousAt
      rw [moved_zero] at hlim
      exact ⟨hlim, Eventually.of_forall fun t => moved_dual p hp e v t⟩
    have heq (t : ℝ) : F (moved p L t) =
        Profile.H ε (areaCurve A L t) + areaCurve D (-L) t +
        δ * penalty (action T u) (action U u) L t +
        δ * (Real.log ‖T u.val‖ + Real.log ‖U u.val‖) := by
      change Profile.H ε (mass K ((NormedSpace.exp (t • L)).comp (T : Op))) +
        mass K ((NormedSpace.exp (t • (-L))).comp (U : Op)) +
        δ * (Real.log ‖NormedSpace.exp (t • L) (T u.val)‖ +
          Real.log ‖NormedSpace.exp (t • (-L)) (U u.val)‖) = _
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
    (ha : angular.real A ∈ Ioo (0:ℝ) 1) (hc : Critical A D x y ε δ) (e v : E) :
    deriv (Profile.H ε) (angular.real A) * slope A e v - slope D e v +
      δ * deriv (penalty x y (column e v)) 0 = 0 ∧
    deriv (deriv (Profile.H ε)) (angular.real A) * (slope A e v)^2 +
      deriv (Profile.H ε) (angular.real A) * bend A e v + bend D e v +
      δ * (logBend x e v + logBend y e v) ≤ 0 := by
  have hi : areaCurve A (column e v) 0 ∈ Ioo (0:ℝ) 1 := by rw [areaCurve_zero]; exact ha
  have hdiff : ∀ᶠ z in 𝓝 (areaCurve A (column e v) 0), DifferentiableAt ℝ (Profile.H ε) z := by
    filter_upwards [isOpen_Ioo.mem_nhds hi] with z hz
    exact (Profile.hasDerivAt_H ε hz).differentiableAt
  have hh := Profile.at_max (hc e v) (area_diff _ hA) (area_diff _ hD)
    (penalty_diff x y _) hdiff
    (Profile.hasDerivAt_deriv_H ε hi).differentiableAt.hasDerivAt
    (Profile.hasDerivAt_H ε hi).differentiableAt.hasDerivAt
    (area_second hA e v) (neg_area_second hD e v)
    (penalty_second x y e v).differentiableAt
  rw [areaCurve_zero,area_first hA, neg_area_first hD, (penalty_second x y e v).deriv,
    ← sub_eq_add_neg] at hh
  exact hh

theorem no_critical {A D : Set S} {x y : S} {ε δ : ℝ}
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (ha : angular.real A ∈ Ioo (0:ℝ) 1) (he : 0 < ε) (hd : 0 < δ)
    (hc : Critical A D x y ε δ) : False := by
  obtain ⟨e,hev,hg⟩ := max_moment A
  have hi := critical_conditions hA hD ha hc e.val
  have h1 := (hi e.val).1
  rw [penalty_first] at h1
  have h2 := Finset.sum_nonpos (s := Finset.univ) (fun i _ => (hi (onb i)).2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,slope_sq A e hev,bend_sum,logBend_sum] at h2
  have hbound := upper_moment A hA e (Profile.invB_mem (angular.real A))
    (Profile.B_invB (Set.Ioo_subset_Icc_self ha)).symm
  rw [← moment_self] at hbound
  apply Profile.incompatible ha he hd hg hbound (sq_nonneg ‖H e.val y.val‖)
  have hs : slope A e.val e.val = -(20 * ⟪e.val,moment A e.val⟫ - 4 * angular.real A) := by
    rw [slope,real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp e.property]; ring
  rw [hs] at h1 h2
  linarith only [h2,h1]

/-- Independence of a compact set alone suffices. No invariance under
quaternionic phases is needed. -/
theorem compact_cap (K : Set S) (hK : IsCompact K)
    (hi : ∀ x ∈ K, ∀ y ∈ K, H x y ≠ 0) : angular.real K ≤ 5 / 256 := by
  by_contra! hv
  obtain ⟨ε,he,hv⟩ := Profile.exists_tilt hv (by simp)
  obtain ⟨_,_,_,_,_,hA,hD,ha,hd,hc⟩ := critical_of_violation K hK hi he hv
  exact no_critical hA hD ha he hd hc

theorem projective_cap : ProjectiveCap := fun K hK _ hi => compact_cap K hK hi

end FiniteBorsuk.Hurwitz.Lattice.Frame
