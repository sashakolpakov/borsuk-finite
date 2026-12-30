import FiniteBorsuk.RankCapMoments
import FiniteBorsuk.RankCapJet

/-!
# A trace calculation for the radial identities

For an axis e and a unit x the quadratic polynomial zed e x is induced
by the real reflection Sₓ that fixes the scalar line of x. Its gradient
has squared norm 4‖e‖² and its Laplacian is -4k. We sum coefficients
of degree two along a real orthonormal basis to compute half-Laplacians.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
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
local notation "q₀" => Beta.order β₀
local notation "onb" => stdOrthonormalBasis ℝ E
local notation "d₀" => (Module.finrank ℝ E : ℝ)
local notation "k₀" => (Beta.k β₀:ℝ)

def refl (e : E) (x : S) : E := (2:ℝ) • arm x.val x.val e - e
def dz (e v : E) (x : S) : ℝ := 2 * ⟪v,refl e x⟫

theorem refl_eval (e : E) (x : S) : ⟪e,refl e x⟫ = zed e x := by
  rw [refl,inner_sub_right,real_inner_smul_right,← column_eval,diagonal_eval,
    real_inner_self_eq_norm_sq,zed]

theorem refl_norm (e : E) (x : S) : ‖refl e x‖^2 = ‖e‖^2 := by
  rw [refl,norm_sub_sq_real,norm_smul,mul_pow,real_inner_smul_left,
    real_inner_comm e,← column_eval,diagonal_eval,arm_apply,turn_length,
    mem_sphere_zero_iff_norm.mp x.property,← H_star e,norm_star]
  norm_num
  ring

theorem dz_formula (e v : E) (x : S) :
    dz e v x = 2*(2*⟪H e x.val,H v x.val⟫ - ⟪e,v⟫) := by
  rw [dz,refl,inner_sub_right,real_inner_smul_right,real_inner_comm e v]
  have h : ⟪v,arm x.val x.val e⟫ = ⟪H e x.val,H v x.val⟫ := by
    rw [real_inner_comm,arm_apply,← inner_turn]
    rw [← Scalars.re,H_star,Scalars.cyclic,← H_star v x.val,Scalars.re,real_inner_comm]
  rw [h]

@[fun_prop] theorem continuous_dz (e v : E) : Continuous (dz e v) := by
  rw [show dz e v = fun x => 2*(2*⟪H e x.val,H v x.val⟫ - ⟪e,v⟫) from funext (dz_formula e v)]
  exact continuous_const.mul ((continuous_const.mul
    (((continuous_H _).comp continuous_subtype_val).inner
      ((continuous_H _).comp continuous_subtype_val))).sub continuous_const)

theorem zed_jet (e v : E) :
    Jet (fun t => zed (e+t • v)) (zed e) (dz e v) (zed v) := by
  apply Jet.pure (zed_cont _) (continuous_dz _ _) (zed_cont _)
  intro t x
  rw [zed,hplus,hs_left,zed,zed,dz_formula,norm_add_sq_real,norm_add_sq_real,
    real_inner_smul_right,real_inner_smul_right,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,sq_abs]
  ring

theorem nrm_jet (e v : E) :
    Jet (fun t (_ : S) => ‖e+t • v‖^2) (fun _ => ‖e‖^2)
      (fun _ => 2*⟪v,e⟫) (fun _ => ‖v‖^2) := by
  apply Jet.pure continuous_const continuous_const continuous_const
  intro t x
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm v e,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem sum_zed (x : S) : ∑ i, zed (onb i) x = -2*k₀ := by
  simp only [zed, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm_sum,
    mem_sphere_zero_iff_norm.mp x.property,(onb).orthonormal.1,one_pow,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Beta.k_eq,params_m,params_N]
  ring

theorem sum_dz (e : E) (x : S) : ∑ i, dz e (onb i) x ^ 2 = 4 * ‖e‖^2 := by
  simp only [dz,mul_pow,← Finset.mul_sum,onb_sq,refl_norm]; norm_num

theorem sum_dz_inner (e : E) (x : S) :
    ∑ i, 2 * ⟪onb i,e⟫ * dz e (onb i) x = 4 * zed e x := by
  have h (i) : 2 * ⟪onb i,e⟫ * dz e (onb i) x =
      4 * (⟪e,onb i⟫ * ⟪onb i,refl e x⟫) := by
    rw [dz,real_inner_comm e]; ring
  simp only [h,← Finset.mul_sum,(onb).sum_inner_mul_inner,refl_eval]

def cZ (j : ℕ) (e v : E) (x : S) : ℝ :=
  (j+2:ℝ)*zed e x^(j+1)*zed v x + ((j+2:ℝ)*(j+1:ℝ)/2)*zed e x^j*dz e v x^2

def cN (j : ℕ) (e v : E) (x : S) : ℝ :=
  ‖e‖^2 * cZ j e v x + (2 * ⟪v,e⟫)*((j+2:ℝ)*zed e x^(j+1)*dz e v x) +
    ‖v‖^2*zed e x^(j+2)

theorem sum_cZ (j : ℕ) (e : E) (x : S) :
    ∑ i, cZ j e (onb i) x = (-2*k₀*(j+2:ℝ))*zed e x^(j+1) +
      (2*(j+2:ℝ)*(j+1:ℝ)*‖e‖^2)*zed e x^j := by
  simp only [cZ, Finset.sum_add_distrib,← Finset.mul_sum,sum_zed,sum_dz]
  ring

theorem sum_cN (j : ℕ) (e : E) (x : S) :
    ∑ i, cN j e (onb i) x = ‖e‖^2 * (∑ i, cZ j e (onb i) x) +
      (d₀ + 4*(j+2:ℝ))*zed e x^(j+2) := by
  have h (i) : (2 * ⟪onb i,e⟫)*((j+2:ℝ)*zed e x^(j+1)*dz e (onb i) x) =
      ((j+2:ℝ)*zed e x^(j+1))*(2 * ⟪onb i,e⟫ * dz e (onb i) x) := by ring
  simp only [cN,h,Finset.sum_add_distrib,← Finset.mul_sum,sum_dz_inner,
    (onb).orthonormal.1,one_pow,one_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

end FiniteBorsuk.RankCap
