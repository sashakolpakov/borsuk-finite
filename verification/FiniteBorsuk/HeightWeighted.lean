import FiniteBorsuk.HeightQuadratic
import FiniteBorsuk.HeightBlocks

/-! Weighted Cauchy–Schwarz for complex signals on the digit pairs. -/
noncomputable section
namespace FiniteBorsuk.Height.Coupling
variable {ι : Type} [Fintype ι] [Nonempty ι] (law : Coupling ι)

def complexTotal (F : ι → ι → ℂ) :=
  (∑ u, ∑ v, (law.K u v:ℂ) * F u v) / (Fintype.card ι:ℂ)^2

theorem norm_total (F : ι → ι → ℂ) :
    ‖law.complexTotal F‖ ≤ law.total (fun u v => ‖F u v‖) := by
  rw [complexTotal,norm_div,norm_pow,Complex.norm_natCast,total_sum]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum fun u _ => (norm_sum_le _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun v _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (law.nn u v)]

theorem cauchy (F : ι → ι → ℂ) :
    ‖law.complexTotal F‖^2 ≤ law.lam * law.total (fun u v => ‖F u v‖^2) := by
  refine sq_from_linear ((by norm_num : (0:ℝ) < 1/2).trans_le law.mass)
    (norm_nonneg _) fun t ht => ?_
  have h := law.mono (f := fun u v => 2*t*‖F u v‖ - t^2)
    (g := fun u v => ‖F u v‖^2) (fun u v => by nlinarith only [sq_nonneg (t-‖F u v‖)])
  rw [law.total_const_sub,law.total_mul] at h
  exact (mul_le_mul_of_nonneg_left (law.norm_total F) (by positivity : 0 ≤ 2*t)).trans
    (by linarith only [h])

theorem complex_scale (F : ι → ι → ℂ) (c : ℂ) :
    (∑ u, ∑ v, c * (law.K u v:ℂ) * F u v) / (Fintype.card ι:ℂ)^2 =
      c * law.complexTotal F := by
  simp only [complexTotal,← mul_div_assoc,Finset.mul_sum,mul_assoc]

theorem complex_sq (F : ι → ι → ℂ) (g : ι → ι → ℝ) {d b : ℝ}
    (hd : 0 ≤ d) (h : ∀ u v, d * ‖F u v‖^2 ≤ b * g u v) :
    d * ‖law.complexTotal F‖^2 ≤ law.lam * (b * law.total g) := by
  have e := law.mono h
  rw [law.total_mul,law.total_mul] at e
  refine (mul_le_mul_of_nonneg_left (law.cauchy F) hd).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left e ((by norm_num : (0:ℝ) ≤ 1/2).trans law.mass)

end FiniteBorsuk.Height.Coupling
