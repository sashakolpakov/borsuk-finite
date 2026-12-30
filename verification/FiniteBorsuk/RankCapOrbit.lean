import FiniteBorsuk.RankCapRankOne
import FiniteBorsuk.RankCapAttain
import LeanShadow.AreaVariations
import LeanShadow.ProjectiveComposition

/-!
# Opposite projective flows on a compact pair

We work on the orbit of a compact pair. An auxiliary
logarithm is evaluated on a fixed vector in each copy. When we move
the basepoint of the orbit this changes the logarithm by a constant.
-/

noncomputable section

open MeasureTheory Set Filter Topology ShadowVerification
open ShadowVerification.Spherical ShadowVerification.Projective
open scoped RealInnerProductSpace Quaternion

namespace FiniteBorsuk.RankCap


variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K]
  [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n]

local notation "E" => V K n
local notation "S" => U K n
local notation "Op" => (E →L[ℝ] E)
local notation "σ" => angular K n


omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] [NeZero n] in
private theorem flow_deriv (L : Op) (x : E) (t : ℝ) :
    HasDerivAt (flow L x) (L (flow L x t)) t := by
  unfold flow
  simpa only [mul_apply_eq_comp, map_zero, add_zero] using!
    (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t x)

omit [SMulCommClass ℝ K K] [FiniteDimensional ℝ K] [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] [NeZero n] in
private lemma inner_q (q : K) (x y : E) : ⟪turn q x,y⟫ = ⟪q,H x y⟫ :=
  (inner_turn x y q).symm

theorem column_dual (e v : E) (t : ℝ) (x y : E) :
    H (flow (column e v) x t) (flow (-column e v) y t) = H x y := by
  let L := column e v
  apply ext_inner_left ℝ
  intro q
  let f := fun s => ⟪turn q (flow L x s),flow (-L) y s⟫
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have h := ((turn q).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (flow_deriv L x s)).inner ℝ (flow_deriv (-L) y s)
    have h0 (a b : E) : ⟪turn q a, (-L) b⟫ + ⟪turn q (L a),b⟫ = 0 := by
      rw [neg_apply,inner_neg_right,inner_q,inner_q,
        column_hermitian,neg_add_cancel]
    rw [← h0 (flow L x s) (flow (-L) y s)]
    exact h
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [f,flow_zero,inner_q] using he

def flowOp {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (L : X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X := NormedSpace.exp (t • L)

private theorem flowOp_cont {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (L : X →L[ℝ] X) : Continuous (flowOp L) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_exp_smul_const L t).continuousAt)

def moved (p : Op × Op) (L : Op) (t : ℝ) : Op × Op :=
  ((flowOp L t).comp p.1,(flowOp (-L) t).comp p.2)

theorem moved_cont (p : Op × Op) (L : Op) : Continuous (moved p L) := by
  have hc (M : Op) := flowOp_cont M
  exact ((hc L).clm_comp continuous_const).prodMk ((hc (-L)).clm_comp continuous_const)

theorem moved_zero (p : Op × Op) (L : Op) : moved p L 0 = p := by
  exact Prod.ext (ContinuousLinearMap.ext (fun x => flow_zero L (p.1 x)))
    (ContinuousLinearMap.ext (fun x => flow_zero (-L) (p.2 x)))

theorem moved_dual (p : Op × Op) (hp : Dual p) (e v : E) (t : ℝ) :
    Dual (moved p (column e v) t) :=
  fun x y => (column_dual e v t (p.1 x) (p.2 y)).trans (hp x y)

def areaCurve (A : Set S) (L : Op) (t : ℝ) :=
  transformedArea volume A (flowEquiv L t)

omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] [NeZero n] in
theorem areaCurve_zero (A : Set S) (L : Op) : areaCurve A L 0 = (σ).real A := by
  have he : action (flowEquiv L 0) = id := by
    funext x
    apply Subtype.ext
    rw [action_coe, flowEquiv_apply, flow_zero, mem_sphere_zero_iff_norm.mp x.property,
      inv_one,one_smul]
    rfl
  unfold areaCurve transformedArea
  rw [he,Set.image_id]
  rfl

theorem mass_move (A₀ : Set S) (T : E ≃L[ℝ] E) (L : Op) (t : ℝ) :
    mass A₀ ((flowOp L t).comp (T : Op)) =
      areaCurve (action T '' A₀) L t := by
  let U := T.trans (flowEquiv L t)
  have he : (flowOp L t).comp (T : Op) = (U : Op) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (flowEquiv_apply L t (T x)).symm
  rw [he,mass_eq A₀ _ U.bijective]
  exact Composition.transformedArea_trans volume T (flowEquiv L t) A₀

theorem log_move (T : E ≃L[ℝ] E) (u : S) (L : Op) (t : ℝ) :
    Real.log ‖flowOp L t (T u.val)‖ =
      Real.log ‖flowEquiv L t (action T u).val‖ + Real.log ‖T u.val‖ := by
  have h : T u.val ≠ 0 := (map_ne_zero_iff T T.injective).mpr (unit_ne_zero u)
  have hz : flowEquiv L t (T u.val) ≠ 0 :=
    (map_ne_zero_iff _ (flowEquiv L t).injective).mpr h
  rw [action_coe,map_smul,norm_smul,norm_inv,norm_norm,
    Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr h)) (norm_ne_zero_iff.mpr hz),
    Real.log_inv,flowEquiv_apply]
  unfold flow flowOp
  ring

end FiniteBorsuk.RankCap
