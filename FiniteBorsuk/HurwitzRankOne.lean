module

public import FiniteBorsuk.HurwitzFrame

/-!
# Quaternionic column variations

For a fixed e we vary in the Hermitian directions
Lᵥ = (ev* + ve*)/2, indexed by an orthonormal real basis v.
This reduces the Hessian test to two sums of scalar functions.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Quaternion
namespace FiniteBorsuk.Hurwitz.Lattice.Frame

lemma hreal (x y : E) : (H x y).re = ⟪x,y⟫ := by
  have ht : turn 1 x = x := by
    apply block_inj
    funext i
    rw [block_turn, mul_one]
  have h : ⟪(1 : ℍ), H x y⟫ = ⟪turn 1 x,y⟫ := inner_turn _ _ _
  simpa [ht, Quaternion.inner_def] using h

lemma hs_left (a : ℝ) (x y : E) : H (a • x) y = a • H x y := by
  rw [H,H,← form_smul_left]
  exact congrArg (fun f => Chart.form f (block y)) (funext (block_smul a x))

lemma hs_right (a : ℝ) (x y : E) : H x (a • y) = a • H x y := by
  rw [H,H,← form_smul_right]
  exact congrArg _ (funext (block_smul a y))

lemma hplus (x y z : E) : H (x+y) z = H x z + H y z := by
  rw [← H_star,H_add,star_add,H_star,H_star]

lemma turn_length (q : ℍ) (x : E) : ‖turn q x‖^2 = ‖x‖^2 * ‖q‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq x,
    block_inner, block_inner x, Finset.sum_mul]
  simp only [block_turn, real_inner_self_eq_norm_sq, norm_mul, mul_pow]

def arm (u v : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => turn (H v z) u
    map_add' := by
      intro x y
      apply block_inj
      funext i
      rw [block_turn,H_add,mul_add,block_add,block_turn,block_turn]
    map_smul' := by
      intro a x
      apply block_inj
      funext i
      rw [block_turn,hs_right,mul_smul_comm, RingHom.id_apply,block_smul,block_turn] }

lemma arm_apply (u v x : E) : arm u v x = turn (H v x) u := rfl

def column (e v : E) : E →L[ℝ] E := (2:ℝ)⁻¹ • (arm e v + arm v e)

theorem column_apply (e v x : E) :
    column e v x = (2:ℝ)⁻¹ • (turn (H v x) e + turn (H e x) v) := rfl

theorem column_hermitian (e v x y : E) : H (column e v x) y = H x (column e v y) := by
  rw [column_apply, column_apply, hs_left, hs_right, hplus, H_add, turn_H, turn_H,
    H_turn, H_turn, H_star, H_star, add_comm]

theorem column_star (e v : E) : star (column e v) = column e v := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ← hreal, ← hreal, column_hermitian]

theorem column_eval (e v x : E) :
    ⟪x,column e v x⟫ = ⟪v,arm x x e⟫ := by
  have he : ⟪x,turn (H v x) e⟫ = ⟪v,arm x x e⟫ := by
    rw [← hreal, H_turn, arm_apply, ← hreal, H_turn]
    simp only [Quaternion.re_mul]; ring
  have hv : ⟪x,turn (H e x) v⟫ = ⟪v,arm x x e⟫ := by
    rw [real_inner_comm, ← hreal, turn_H, H_star, arm_apply, ← hreal, H_turn]
    simp only [Quaternion.re_mul]; ring
  rw [column_apply,real_inner_smul_right,inner_add_right,he,hv]
  ring

abbrev onb : OrthonormalBasis Axis ℝ E := EuclideanSpace.basisFun Axis ℝ

lemma onb_sq (x : E) : ∑ i, ⟪onb i,x⟫^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← onb.sum_inner_mul_inner x x]
  exact Finset.sum_congr rfl fun i _ => by rw [sq,real_inner_comm x]

theorem eval_sq_sum (e : E) (x : S) :
    ∑ i, ⟪x.val,column e (onb i) x.val⟫^2 = ‖H e x.val‖^2 := by
  simp only [column_eval]
  rw [onb_sq, arm_apply,turn_length,mem_sphere_zero_iff_norm.mp x.property,
    ← H_star e, norm_star,one_pow,one_mul]

private def qi : ℍ := ⟨0,1,0,0⟩
private def qj : ℍ := ⟨0,0,1,0⟩
private def qk : ℍ := ⟨0,0,0,1⟩

private lemma qsq (q : ℍ) : ‖q‖^2 = q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2 := by
  rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']

private lemma coord0 (v x : E) : (H v x).re = ⟪v,turn (1 : ℍ) x⟫ := by
  rw [← hreal,H_turn]
  simp

private lemma coord1 (v x : E) : (H v x).imI = ⟪v,turn (-qi) x⟫ := by
  rw [← hreal,H_turn]
  simp [qi]

private lemma coord2 (v x : E) : (H v x).imJ = ⟪v,turn (-qj) x⟫ := by
  rw [← hreal,H_turn]
  simp [qj]

private lemma coord3 (v x : E) : (H v x).imK = ⟪v,turn (-qk) x⟫ := by
  rw [← hreal,H_turn]
  simp [qk]

theorem hnorm_sum (x : E) :
    ∑ i, ‖H (onb i) x‖^2 = 4 * ‖x‖^2 := by
  simp only [qsq,coord0,coord1,coord2,coord3,Finset.sum_add_distrib,onb_sq,turn_length]
  norm_num [qsq,qi,qj,qk]
  ring

private lemma expand_turn (e : E) (q : ℍ) : turn q e =
    q.re • turn (1 : ℍ) e +
    q.imI • turn qi e +
    q.imJ • turn qj e +
    q.imK • turn qk e := by
  apply block_inj
  funext i
  simp only [block_add,block_smul,block_turn]
  ext <;> simp [qi,qj,qk] <;> ring

private lemma parseval_turn (z w : E) (q : ℍ) :
    ∑ i, ⟪onb i,z⟫ * ⟪w,turn q (onb i)⟫ = ⟪w,turn q z⟫ := by
  have he := congrArg (fun u : E => ⟪w,turn q u⟫) (onb.sum_repr' z)
  simpa only [map_sum, map_smul, inner_sum, real_inner_smul_right] using he

private lemma four_cross (q : ℍ) :
    (star (1 : ℍ) * (q * (1 : ℍ) * q)).re +
    (star qi * (q * (-qi) * q)).re +
    (star qj * (q * (-qj) * q)).re +
    (star qk * (q * (-qk) * q)).re =
    -2 * ‖q‖^2 := by
  simp [qi,qj,qk,qsq]
  ring

theorem cross_sum (e x : E) :
    ∑ i, ⟪turn (H (onb i) x) e, turn (H e x) (onb i)⟫ = -2 * ‖H e x‖^2 := by
  simp only [expand_turn e (H _ x), inner_add_left, real_inner_smul_left,
    coord0,coord1,coord2,coord3,Finset.sum_add_distrib,parseval_turn]
  simp only [← hreal,turn_H,H_turn]
  simpa only [mul_assoc] using four_cross (H e x)

theorem column_sq_sum (e x : S) :
    ∑ i, ‖column e.val (onb i) x.val‖^2 = 1 + 4 * ‖H e.val x.val‖^2 := by
  have hb : ∀ i, ‖onb i‖ = 1 := onb.orthonormal.1
  have hn : Fintype.card Axis = 20 := by simp [Axis]
  simp only [column_apply, norm_smul, mul_pow, norm_add_sq_real, turn_length,
    mem_sphere_zero_iff_norm.mp e.property, hb, one_pow, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hnorm_sum, Finset.sum_const,
    Finset.card_univ, hn, nsmul_eq_mul, cross_sum, mem_sphere_zero_iff_norm.mp x.property]
  norm_num
  ring

end FiniteBorsuk.Hurwitz.Lattice.Frame
