module

public import FiniteBorsuk.RankCapRayleigh
public import FiniteBorsuk.RankCapBetaBound

/-!
# Summing the second variations in one Hermitian column

The sum for image area is minus (mn/2 − m) times the first variation in the
diagonal direction. For the logarithm of the norm of a fixed vector,
the same sum is strictly positive.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Quaternion
namespace FiniteBorsuk.RankCap

variable {K : Type} [NormedDivisionRing K] [StarRing K]
  [InnerProductSpace ℝ K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K]
  [Scalars K] [FiniteDimensional ℝ K] [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n]

local notation "E" => V K n
local notation "S" => U K n
local notation "m₀" => (Module.finrank ℝ K : ℝ)
local notation "d₀" => (Module.finrank ℝ E : ℝ)
local notation "onb" => stdOrthonormalBasis ℝ E
local notation "Axis" => Fin (Module.finrank ℝ E)
local notation "σ" => angular K n


variable [Fact (3 ≤ n)]

local notation "k₀" => (d₀ / 2 - m₀)

def slope (A : Set S) (e v : E) : ℝ :=
  m₀ * (σ).real A * ⟪v,e⟫ - d₀ * ⟪v,moment A e⟫

def unscaled (A : Set S) (e v : E) : ℝ :=
  ∫ x in A, (d₀ * (d₀+2) * ⟪x.val,column e v x.val⟫^2 - 2 * d₀ * ‖column e v x.val‖^2) ∂σ

def bend (A : Set S) (e v : E) : ℝ :=
  unscaled A e v - (σ).real A * unscaled univ e v + (2*m₀) * ⟪v,e⟫ * slope A e v

def logBend (x : S) (e v : E) : ℝ :=
  2 * (‖column e v x.val‖^2 - ⟪x.val,column e v x.val⟫^2)

theorem mean_coeff (e v : E) : d₀ * ⟪v,moment univ e⟫ = m₀ * ⟪v,e⟫ := by
  have hf (x : E) : d₀ * ⟪x,moment univ x⟫ = m₀ * ⟪x,x⟫ := by
    rw [moment_self,setIntegral_univ,full_moment,real_inner_self_eq_norm_sq]
  have h := hf (e+v)
  have hs : ⟪e,moment univ v⟫ = ⟪v,moment univ e⟫ := by
    rw [moment_coeff,moment_coeff,show column e v = column v e by unfold column; rw [add_comm]]
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,inner_add_left,
    inner_add_right,inner_add_right,hs,real_inner_comm v e] at h
  linarith only [h,hf e,hf v]

theorem unscaled_sum (A : Set S) (e : S) :
    ∑ i, unscaled A e.val (onb i) =
      (d₀ / 2 + m₀) * (d₀ * ⟪e.val,moment A e.val⟫) - (m₀*d₀ / 2) * (σ).real A := by
  have hpt (x : S) :
      ∑ i, (d₀ * (d₀+2) * ⟪x.val,column e.val (onb i) x.val⟫^2 -
          2 * d₀ * ‖column e.val (onb i) x.val‖^2) = ((d₀ / 2 + m₀) * d₀) * ‖H e.val x.val‖^2 - (m₀*d₀/2) := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum, ← Finset.mul_sum,
      eval_sq_sum,column_sq_sum]
    ring
  have hc : Continuous (fun x : S => ‖H e.val x.val‖^2) := by
    simp_rw [← diagonal_eval]
    fun_prop
  unfold unscaled
  rw [← integral_finsetSum]
  · simp_rw [hpt]
    rw [integral_sub,integral_const_mul, setIntegral_const,smul_eq_mul,moment_self]
    · ring
    · exact (continuous_const.mul hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact integrable_const _
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

theorem slope_trace (A : Set S) (e : E) :
    ∑ i, ⟪onb i,e⟫ * slope A e (onb i) = slope A e e := by
  have h (i : Axis) (v : E) : ⟪onb i,e⟫ * ⟪onb i,v⟫ = ⟪e,onb i⟫ * ⟪onb i,v⟫ := by
    rw [real_inner_comm e]
  unfold slope
  simp_rw [mul_sub, mul_left_comm ⟪onb _,e⟫ (m₀ * _) _,mul_left_comm ⟪onb _,e⟫ d₀ _,h]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    (onb).sum_inner_mul_inner,(onb).sum_inner_mul_inner]

theorem bend_sum (A : Set S) (e : S) :
    ∑ i, bend A e.val (onb i) = -k₀ * slope A e.val e.val := by
  unfold bend
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc (2*m₀),← Finset.mul_sum,
    unscaled_sum,slope_trace,mean_coeff,probReal_univ]
  rw [slope,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp e.property]
  ring

theorem logBend_sum (x e : S) :
    ∑ i, logBend x e.val (onb i) = m₀ / 2 + k₀ * ‖H e.val x.val‖^2 := by
  unfold logBend
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, column_sq_sum,eval_sq_sum]
  ring

theorem slope_sq (A : Set S) (e : S) (he : moment A e.val = ⟪e.val,moment A e.val⟫ • e.val) :
    ∑ i, (slope A e.val (onb i))^2 = (slope A e.val e.val)^2 := by
  have hp (v : E) : slope A e.val v = slope A e.val e.val * ⟪v,e.val⟫ := by
    unfold slope
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp e.property,
      show ⟪v,moment A e.val⟫ = _ from congrArg (fun w : E => ⟪v,w⟫) he,real_inner_smul_right]
    ring
  simp only [hp (onb _),mul_pow,← Finset.mul_sum,onb_sq,mem_sphere_zero_iff_norm.mp e.property,
    one_pow,mul_one]

end FiniteBorsuk.RankCap
