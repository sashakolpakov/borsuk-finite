module

public import FiniteBorsuk.HurwitzRayleigh
public import FiniteBorsuk.HurwitzBetaBound

/-!
# Summing the second variations in a quaternionic column

The sum for image area is -6 times the first variation in the
diagonal direction. For the logarithm of the norm of a fixed vector,
the same sum is strictly positive.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Quaternion
namespace FiniteBorsuk.Hurwitz.Lattice.Frame

def slope (A : Set S) (e v : E) : ℝ :=
  4 * angular.real A * ⟪v,e⟫ - 20 * ⟪v,moment A e⟫

def unscaled (A : Set S) (e v : E) : ℝ :=
  ∫ x in A, (440 * ⟪x.val,column e v x.val⟫^2 - 40 * ‖column e v x.val‖^2) ∂angular

def bend (A : Set S) (e v : E) : ℝ :=
  unscaled A e v - angular.real A * unscaled univ e v + 8 * ⟪v,e⟫ * slope A e v

def logBend (x : S) (e v : E) : ℝ :=
  2 * (‖column e v x.val‖^2 - ⟪x.val,column e v x.val⟫^2)

theorem mean_coeff (e v : E) : ⟪v,moment univ e⟫ = ⟪v,e⟫ / 5 := by
  have hf (x : E) : ⟪x,moment univ x⟫ = ⟪x,x⟫ / 5 := by
    rw [moment_self,setIntegral_univ,full_moment,real_inner_self_eq_norm_sq]
  have h := hf (e+v)
  have hs : ⟪e,moment univ v⟫ = ⟪v,moment univ e⟫ := by
    rw [moment_coeff,moment_coeff,show column e v = column v e by unfold column; rw [add_comm]]
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,inner_add_left,
    inner_add_right,inner_add_right,hf,hf,hs,real_inner_comm v e] at h
  linarith

theorem unscaled_sum (A : Set S) (e : S) :
    ∑ i, unscaled A e.val (onb i) =
      280 * ⟪e.val,moment A e.val⟫ - 40 * angular.real A := by
  have hpt (x : S) :
      ∑ i, (440 * ⟪x.val,column e.val (onb i) x.val⟫^2 -
          40 * ‖column e.val (onb i) x.val‖^2) = 280 * ‖H e.val x.val‖^2 - 40 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum, ← Finset.mul_sum,
      eval_sq_sum,column_sq_sum]
    ring
  have hc : Continuous (fun x : S => ‖H e.val x.val‖^2) := by
    simp_rw [← diagonal_eval]
    fun_prop
  unfold unscaled
  rw [← integral_finsetSum]
  · simp_rw [hpt]
    rw [integral_sub,integral_const_mul, setIntegral_const,smul_eq_mul,moment_self,mul_comm _ (40:ℝ)]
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
  simp_rw [mul_sub, mul_left_comm ⟪onb _,e⟫ (4 * _) _,mul_left_comm ⟪onb _,e⟫ 20 _,h]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    onb.sum_inner_mul_inner,onb.sum_inner_mul_inner]

theorem bend_sum (A : Set S) (e : S) :
    ∑ i, bend A e.val (onb i) = -6 * slope A e.val e.val := by
  unfold bend
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc (8:ℝ),← Finset.mul_sum,
    unscaled_sum,slope_trace,mean_coeff,probReal_univ]
  rw [slope,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp e.property]
  ring

theorem logBend_sum (x e : S) :
    ∑ i, logBend x e.val (onb i) = 2 + 6 * ‖H e.val x.val‖^2 := by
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

end FiniteBorsuk.Hurwitz.Lattice.Frame
