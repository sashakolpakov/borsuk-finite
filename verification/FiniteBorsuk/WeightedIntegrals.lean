module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Section 10. Elementary intervals for the volume of a cone cut by
the unit ball. The last two estimates use slightly larger rational
coefficients than the spherical-density proof. -/

@[expose] public noncomputable section

open MeasureTheory Real Set

namespace PointCount.Weighted.Slice

def threshold : ℝ := 3999/8000
def c : ℝ := 4001/3999
def k : ℝ := 223635/10000000
def b : ℝ := 1000251/1000000
def l : ℝ := 707107/1000000
def cap : ℝ := 22228083/10^9
def joint : ℝ := 4374/10^21
def reject : ℝ := 7352/10^10
def V₇ : ℝ := π^3 * 16 / 105
def V₈ : ℝ := π^4 / 24
def V₉ : ℝ := π^4 * 32 / 945

theorem k_pos : 0 < k := by norm_num [k]
theorem b_pos : 0 < b := by norm_num [b]
theorem l_pos : 0 < l := by norm_num [l]
theorem threshold_pos : 0 < threshold := by norm_num [threshold]
theorem c_pos : 0 < c := by norm_num [c]
theorem V₇_pos : 0 < V₇ := by unfold V₇; positivity
theorem V₉_pos : 0 < V₉ := by unfold V₉; positivity

theorem score_integral :
    2 * (∫ x in (0:ℝ)..√threshold, V₈ * ((1-x^2)^4 - (c*x^2)^4)) ≤
      V₉ * (1 - cap) := by
  let s := √threshold
  have eq : s ^ 2 = threshold := sq_sqrt threshold_pos.le
  have h : s ≤ 7070183874/10^10 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [eq]
    norm_num [threshold]
  have poly (x : ℝ) :
      (1-x^2)^4 - (c*x^2)^4 = 1 + (-4)*x^2 + 6*x^4 + (-4)*x^6 + (1-c^4)*x^8 := by ring
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [poly, intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
     intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  change 2 * (V₈ * _) ≤ _
  have hp : 0 < π^4 := by positivity
  unfold V₈ V₉
  rw [show √threshold = s from rfl,
      show s^3 = s * threshold from by rw [← eq]; ring,
      show s^5 = s * threshold^2 from by rw [← eq]; ring,
      show s^7 = s * threshold^3 from by rw [← eq]; ring,
      show s^9 = s * threshold^4 from by rw [← eq]; ring]
  norm_num [threshold,c,cap]
  linarith only [hp, mul_le_mul_of_nonneg_left h hp.le]

/-- For the two-cap comparison integrate the seventh power of a
square root on an interval ending at the zero of its radicand. -/
theorem root_integral {x : ℝ} (hx : 0 ≤ x) :
    2 * (∫ y in x..x+k^2*x/2, V₇ * (√((k*x)^2-2*x*(y-x)))^7) =
      (2*V₇*k^9/9)*x^8 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  let r := fun y : ℝ => (k*x)^2-2*x*(y-x)
  have hu : x ≤ x + k^2*x/2 := le_add_of_nonneg_right (by positivity)
  have der : ∀ y ∈ Ioo x (x+k^2*x/2), HasDerivAt
      (fun z => -(√(r z))^9/(9*x)) ((√(r y))^7) y := by
    intro y hy
    have hr : 0 < r y := by
      dsimp [r]
      nlinarith only [mul_lt_mul_of_pos_left hy.2 h]
    have hd : HasDerivAt r (-(2*x)) y := by
      simpa [r] using (((hasDerivAt_id' y).sub_const x).const_mul (2*x)).const_sub ((k*x)^2)
    have hp : 0 < √(r y) := sqrt_pos.mpr hr
    convert (((hd.sqrt hr.ne').pow 9).neg.div_const (9*x)) using 1
    field_simp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    (by unfold r; fun_prop) der (Continuous.intervalIntegrable (by unfold r; fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul, hi, show r (x+k^2*x/2) = 0 by unfold r; ring,
    show r x = (k*x)^2 by unfold r; ring, sqrt_zero, sqrt_sq (mul_nonneg k_pos.le hx)]
  field_simp
  ring

theorem deletion_integral (x : ℝ) :
    2 * (∫ y in (0:ℝ)..k*x, V₇*(7/2)*(b*x)^5*((k*x)^2-y^2)) =
      (14*V₇*b^5*k^3/3)*x^8 := by
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
     intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  norm_num
  ring

theorem joint_integral :
    2 * (∫ x in (0:ℝ)..l, (2*V₇*k^9/9)*x^8) ≤ V₉ * joint := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num [V₇,V₉,k,l,joint]
  linarith only [mul_le_mul_of_nonneg_right pi_gt_d4.le
    (show 0 ≤ π^3 by positivity), show 0 < π^3 by positivity]

theorem reject_integral :
    2 * (∫ x in (0:ℝ)..l, (14*V₇*b^5*k^3/3)*x^8) ≤ V₉ * reject := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num [V₇,V₉,k,l,b,reject]
  linarith only [mul_le_mul_of_nonneg_right pi_gt_d4.le
    (show 0 ≤ π^3 by positivity), show 0 < π^3 by positivity]

end PointCount.Weighted.Slice
