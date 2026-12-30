module

public import FiniteBorsuk.RankCapScalars

/-!
# Hermitian column variations

For a fixed e we vary in the Hermitian directions
Lᵥ = (ev* + ve*)/2, indexed by an orthonormal real basis v.
This reduces the Hessian test to two sums of scalar functions.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Quaternion
namespace FiniteBorsuk.RankCap


variable {K : Type} [NormedDivisionRing K] [StarRing K]
  [InnerProductSpace ℝ K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K]
  [Scalars K] [FiniteDimensional ℝ K] [NormedStarGroup K] {n : ℕ}

local notation "E" => V K n
local notation "S" => U K n
local notation "m₀" => (Module.finrank ℝ K : ℝ)
local notation "d₀" => (Module.finrank ℝ E : ℝ)
local notation "onb" => stdOrthonormalBasis ℝ E
local notation "onK" => stdOrthonormalBasis ℝ K
local notation "Axis" => Fin (Module.finrank ℝ E)
local notation "AxK" => Fin (Module.finrank ℝ K)

def arm (u v : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => turn (H v z) u
    map_add' := by
      intro x y
      ext i; simp [turn_apply,H_add,mul_add]
    map_smul' := by
      intro a x
      ext i; simp [turn_apply,hs_right,mul_smul_comm] }

omit [Scalars K] [NormedStarGroup K] in
lemma arm_apply (u v x : E) : arm u v x = turn (H v x) u := rfl

def column (e v : E) : E →L[ℝ] E := (2:ℝ)⁻¹ • (arm e v + arm v e)

omit [Scalars K] [NormedStarGroup K] in
theorem column_apply (e v x : E) :
    column e v x = (2:ℝ)⁻¹ • (turn (H v x) e + turn (H e x) v) := rfl

omit [NormedStarGroup K] in
theorem column_hermitian (e v x y : E) : H (column e v x) y = H x (column e v y) := by
  rw [column_apply, column_apply, hs_left, hs_right, hplus, H_add, turn_H, turn_H,
    H_turn, H_turn, H_star, H_star, add_comm]

omit [NormedStarGroup K] in
theorem column_star (e v : E) : star (column e v) = column e v := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ← hreal, ← hreal, column_hermitian]

omit [NormedStarGroup K] in
theorem column_eval (e v x : E) :
    ⟪x,column e v x⟫ = ⟪v,arm x x e⟫ := by
  have he : ⟪x,turn (H v x) e⟫ = ⟪v,arm x x e⟫ := by
    rw [← hreal, H_turn, arm_apply, ← hreal, H_turn]
    exact Scalars.cyclic _ _
  have hv : ⟪x,turn (H e x) v⟫ = ⟪v,arm x x e⟫ := by
    rw [real_inner_comm, ← hreal, turn_H, H_star, arm_apply, ← hreal, H_turn]
    exact Scalars.cyclic _ _
  rw [column_apply,real_inner_smul_right,inner_add_right,he,hv]
  ring

omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] in
lemma onb_sq (x : E) : ∑ i, ⟪onb i,x⟫^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← (onb).sum_inner_mul_inner x x]
  exact Finset.sum_congr rfl fun i _ => by rw [sq,real_inner_comm x]

theorem eval_sq_sum (e : E) (x : S) :
    ∑ i, ⟪x.val,column e (onb i) x.val⟫^2 = ‖H e x.val‖^2 := by
  simp only [column_eval]
  rw [onb_sq, arm_apply,turn_length,mem_sphere_zero_iff_norm.mp x.property,
    ← H_star e, norm_star,one_pow,one_mul]

omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] in
private lemma onK_sq (q : K) : ∑ j, ⟪onK j,q⟫^2 = ‖q‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← (onK).sum_inner_mul_inner q q]
  exact Finset.sum_congr rfl fun i _ => by rw [sq,real_inner_comm q]

omit [SMulCommClass ℝ K K] [FiniteDimensional ℝ K] [NormedStarGroup K] in
private lemma coord (v x : E) (a : K) :
    ⟪a,H v x⟫ = ⟪v,turn (star a) x⟫ := by
  rw [inner_turn,← hreal,turn_H,Scalars.cyclic,← H_turn,hreal]

omit [SMulCommClass ℝ K K] in
theorem hnorm_sum (x : E) :
    ∑ i, ‖H (onb i) x‖^2 = m₀ * ‖x‖^2 := by
  simp_rw [← onK_sq,coord]
  rw [Finset.sum_comm]
  simp only [onb_sq,turn_length,norm_star,(onK).orthonormal.1,one_pow,mul_one]
  simp

omit [StarRing K] [Scalars K] [NormedStarGroup K] in
private lemma expand_turn (e : E) (q : K) :
    turn q e = ∑ j, ⟪onK j,q⟫ • turn (onK j) e := by
  let L : K →ₗ[ℝ] E := {
    toFun t := turn t e
    map_add' := by intro a b; ext i; simp [turn_apply,mul_add]
    map_smul' := by intro a b; ext i; simp [turn_apply,mul_smul_comm] }
  have h := (congrArg L ((onK).sum_repr' q)).symm
  simp only [map_sum,map_smul] at h
  exact h

omit [StarRing K] [SMulCommClass ℝ K K] [Scalars K] [NormedStarGroup K] in
private lemma parseval_turn (z w : E) (q : K) :
    ∑ i, ⟪onb i,z⟫ * ⟪w,turn q (onb i)⟫ = ⟪w,turn q z⟫ := by
  have he := congrArg (fun u : E => ⟪w,turn q u⟫) ((onb).sum_repr' z)
  simpa only [map_sum, map_smul, inner_sum, real_inner_smul_right] using he

omit [NormedStarGroup K] in
private lemma scalar_cross (q : K) :
    ∑ j, ⟪onK j, q * star (onK j) * q⟫ = (2-m₀)*‖q‖^2 := by
  have hp (j : AxK) : ⟪onK j, q * star (onK j) * q⟫ =
      2 * ⟪onK j,q⟫^2 - ‖q‖^2 := by
    rw [sandwich,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,(onK).orthonormal.1,real_inner_comm q]
    ring
  simp only [hp,Finset.sum_sub_distrib,← Finset.mul_sum,onK_sq,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem cross_sum (e x : E) :
    ∑ i, ⟪turn (H (onb i) x) e, turn (H e x) (onb i)⟫ = (2-m₀) * ‖H e x‖^2 := by
  simp only [expand_turn e (H _ x),sum_inner,real_inner_smul_left,coord]
  rw [Finset.sum_comm]
  simp only [parseval_turn]
  simp only [← inner_turn,H_turn]
  exact scalar_cross (H e x)

theorem column_sq_sum (e x : S) :
    ∑ i, ‖column e.val (onb i) x.val‖^2 = (m₀ + (d₀+4-2*m₀) * ‖H e.val x.val‖^2)/4 := by
  have hb : ∀ i, ‖onb i‖ = 1 := (onb).orthonormal.1
  simp only [column_apply, norm_smul, mul_pow, norm_add_sq_real, turn_length,
    mem_sphere_zero_iff_norm.mp e.property, hb, one_pow, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hnorm_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cross_sum, mem_sphere_zero_iff_norm.mp x.property]
  norm_num
  ring

end FiniteBorsuk.RankCap
