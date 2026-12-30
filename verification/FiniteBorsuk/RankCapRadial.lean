import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import FiniteBorsuk.RankCapPair
import FiniteBorsuk.RankCapSeries
import FiniteBorsuk.RankCapOdd

/-!
# Dual axial maps and the first nonzero radial coefficients

The maps scale an entire scalar line by √(1-t), and its complement by
√(1+t). Replacing t by -t gives the dual projective action. Their
normalized densities have an elementary finite expansion for both
complex and quaternionic scalars.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric ShadowVerification
open ShadowVerification.Spherical ShadowVerification.Projective
open scoped RealInnerProductSpace
namespace FiniteBorsuk.RankCap
open Series

variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K]
  [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n] [Fact (3 ≤ n)]

local notation "E" => V K n
local notation "S" => U K n
local notation "σ" => angular K n
local notation "β₀" => params K n

def axial (e : S) (a b : ℝ) : E →L[ℝ] E :=
  a • ContinuousLinearMap.id ℝ E + (b-a) • arm e.val e.val

omit [Scalars K] [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] [NeZero n] [Fact (3 ≤ n)] in
theorem axial_apply (e : S) (a b : ℝ) (x : E) :
    axial e a b x = a • x + (b-a) • turn (H e.val x) e.val := rfl

theorem axial_dual (e : S) (a b : ℝ) (x y : E) :
    H (axial e a b x) (axial e b a y) = (a*b) • H x y := by
  rw [axial_apply,axial_apply,hplus,H_add,H_add]
  have hp : H (turn (H e.val x) e.val) (turn (H e.val y) e.val) =
      H x e.val * H e.val y := by
    rw [turn_H,H_star,H_turn,H_self,mem_sphere_zero_iff_norm.mp e.property,
      one_pow,one_smul,one_mul]
  simp only [hs_left,hs_right]
  rw [hp,H_turn,turn_H,H_star]
  module

theorem axial_bij (e : S) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Function.Bijective (axial e a b) := by
  have hi : Function.Injective (axial e a b) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    apply norm_eq_zero.mp
    have h := axial_dual e a b x x
    rw [hx,show H 0 (axial e b a x) = 0 by simp [H],H_self] at h
    exact sq_eq_zero_iff.mp ((smul_eq_zero.mp
      ((smul_eq_zero.mp h.symm).resolve_left (mul_pos ha hb).ne')).resolve_right one_ne_zero)
  exact ⟨hi,LinearMap.surjective_of_injective (f:=(axial e a b).toLinearMap) hi⟩

def axialEquiv (e : S) (t : ℝ) (ht : |t| < 1/2) : E ≃L[ℝ] E :=
  asCLE (axial e (Real.sqrt (1+t)) (Real.sqrt (1-t)))
    (axial_bij e (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp ht).1]))
      (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp ht).2])))

def zed (e : E) (x : S) := 2 * ‖H e x.val‖^2 - ‖e‖^2

omit [InnerProductSpace ℝ K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] [NeZero n] [Fact (3 ≤ n)] in
@[fun_prop] theorem zed_cont (e : E) : Continuous (zed e) :=
  (continuous_const.mul (continuous_proj_sq _)).sub continuous_const

omit [SMulCommClass ℝ K K] [FiniteDimensional ℝ K] [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] [NeZero n] [Fact (3 ≤ n)] in
theorem zed_le (e x : S) : |zed e.val x| ≤ 1 := by
  have hp := pairing_le e.val x.val
  rw [mem_sphere_zero_iff_norm.mp e.property,mem_sphere_zero_iff_norm.mp x.property,one_mul] at hp
  rw [zed,mem_sphere_zero_iff_norm.mp e.property]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖H e.val x.val‖],
    by nlinarith [norm_nonneg (H e.val x.val)]⟩

theorem axial_norm (e x : S) (t : ℝ) (ht : |t| < 1/2) :
    ‖axialEquiv e t ht x.val‖^2 = 1-t*zed e.val x := by
  let a := Real.sqrt (1+t)
  let b := Real.sqrt (1-t)
  have ha : a^2 = 1+t := Real.sq_sqrt (by linarith [(abs_lt.mp ht).1])
  have hb : b^2 = 1-t := Real.sq_sqrt (by linarith [(abs_lt.mp ht).2])
  change ‖axial e a b x.val‖^2 = _
  rw [axial_apply,norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,turn_length,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm _ x.val,
    ← inner_turn,real_inner_self_eq_norm_sq,zed,mem_sphere_zero_iff_norm.mp e.property,
    mem_sphere_zero_iff_norm.mp x.property]
  linear_combination (1 - ‖H e.val x.val‖^2) * ha + ‖H e.val x.val‖^2 * hb

def Beta.order (p : Beta) : ℕ := p.u+p.v+1

theorem Beta.order_eq (p : Beta) : (p.order:ℝ) + 1 = p.N/2 := by
  unfold order N; push_cast; ring

local notation "q₀" => Beta.order β₀

theorem axial_area (A : Set S) (hA : MeasurableSet A) (e : S) (t : ℝ) (ht : |t| < 1/2) :
    transformedArea volume A (axialEquiv e t ht) =
      tail ((σ).restrict A) (zed e.val) q₀ 0 t / tail σ (zed e.val) q₀ 0 t := by
  let T := axialEquiv e t ht
  have hd : Module.finrank ℝ E = 2*(q₀+1) := by
    have ho := (β₀).order_eq
    rw [params_N] at ho
    exact_mod_cast (show (Module.finrank ℝ E:ℝ) = 2*((q₀:ℝ)+1) by linarith)
  have hj (x : S) : ‖T x.val‖⁻¹ ^ Module.finrank ℝ E =
      zed e.val x^0 * Series.rem q₀ 0 (t*zed e.val x) := by
    have hle : t*zed e.val x ≤ 1/2 := calc
      _ ≤ |t*zed e.val x| := le_abs_self _
      _ ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (zed_le _ _)
      _ ≤ _ := ht.le
    rw [hd,inv_pow,pow_mul,axial_norm,Series.jac _ hle,pow_zero,one_mul,one_div]
  have ha := Radial.transformedArea_integral volume T A hA
  have hu := Radial.transformedArea_integral volume T univ MeasurableSet.univ
  rw [transformedArea_univ, setIntegral_univ] at hu
  simp_rw [hj] at ha hu
  change 1 = _ * tail σ (zed e.val) q₀ 0 t at hu
  rw [ha]
  refine (eq_div_iff (right_ne_zero_of_mul_eq_one hu.symm)).mpr ?_
  change _ * tail ((σ).restrict A) (zed e.val) q₀ 0 t * tail σ (zed e.val) q₀ 0 t = _
  rw [mul_right_comm,← hu,one_mul]

theorem axial_bound {A : Set S} (hA : MeasurableSet A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, H x.val y.val ≠ 0) (e : S)
    {t : ℝ} (ht : |t| < 1/2) :
    (β₀).h (tail ((σ).restrict A) (zed e.val) q₀ 0 t / tail σ (zed e.val) q₀ 0 t) +
      (tail ((σ).restrict A) (zed e.val) q₀ 0 (-t) / tail σ (zed e.val) q₀ 0 (-t)) ≤ 1 := by
  have hn : |-t| < 1/2 := by rwa [abs_neg]
  rw [← axial_area _ hA e t ht,← axial_area _ hA e (-t) hn]
  refine images_bound hA hA hi _ _ (Real.sqrt (1+t)*Real.sqrt (1-t))
    (mul_pos (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp ht).1]))
      (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp ht).2]))).ne' ?_
  intro x y
  change H (axial e _ _ x) (axial e (Real.sqrt (1 + -t)) (Real.sqrt (1 - -t)) y) = _
  rw [← sub_eq_add_neg,sub_neg_eq_add,axial_dual]

end FiniteBorsuk.RankCap
