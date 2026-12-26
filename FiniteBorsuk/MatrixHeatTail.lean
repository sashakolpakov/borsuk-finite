module

public import FiniteBorsuk.MatrixHeatNormal
public import FiniteBorsuk.MatrixHeatPositive
public import FiniteBorsuk.MatrixHeat
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two tails for a projected Gaussian row

For a fixed unit direction, the vector of projections against all
columns has the standard Gaussian transform. The positive real
exponential and the imaginary exponential control opposite tails.
-/

@[expose] public noncomputable section

open MeasureTheory Real Matrix Filter

namespace FiniteBorsuk.MatrixModel.Gauss

variable {k ℓ : ℕ}

def rowVec (u : Space k) (x : Mat k ℓ) (a : Fin ℓ) : ℝ :=
  ∑ i, u i * x i a

theorem measurable_rowVec (u : Space k) :
    Measurable (rowVec (ℓ := ℓ) u) :=
  Measurable.of_eval fun a => Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (Matrix.measurable_apply (i := i) (j := a))

def energy (u : Space k) (x : Mat k ℓ) : ℝ := ∑ a, rowVec u x a ^ 2

theorem measurable_energy (u : Space k) :
    Measurable (energy (ℓ := ℓ) u) :=
  Finset.measurable_sum _ fun a _ => ((measurable_pi_apply a).comp (measurable_rowVec u)).pow_const _

private def coeff (u : Space k) (v : Fin ℓ → ℝ) : Mat k ℓ :=
  Matrix.of fun i a => u i * v a

private lemma coeff_dot (u : Space k) (v : Fin ℓ → ℝ) (x : Mat k ℓ) :
    (∑ a, v a * rowVec u x a) = ∑ i, ∑ a, coeff u v i a * x i a := by
  simp only [rowVec,Finset.mul_sum,coeff,Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

private lemma coeff_sq (u : Space k) (hu : ‖u‖ = 1) (v : Fin ℓ → ℝ) :
    (∑ i, ∑ a, coeff u v i a ^ 2) = ∑ a, v a ^ 2 := by
  simp only [coeff,Matrix.of_apply,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [← EuclideanSpace.real_norm_sq_eq,hu,one_pow,one_mul]

private lemma upper_moment (u : Space k) (hu : ‖u‖ = 1) :
    Integrable (fun x => exp (energy u x / 4)) (standard k ℓ) ∧
    (∫ x, exp (energy u x / 4) ∂standard k ℓ) ≤ (√2)^ℓ := by
  unfold energy
  rw [show (4:ℝ) = 8 * (1/2) by norm_num]
  apply positive_moment_sharp _ _ (measurable_rowVec u) (by norm_num)
  intro v
  simp_rw [coeff_dot]
  obtain ⟨hi,he⟩ := standard_mgf (coeff u v)
  rw [he,coeff_sq u hu]
  exact ⟨hi,le_of_eq (by rw [one_div,mul_comm,div_eq_mul_inv])⟩

private lemma lower_moment (u : Space k) (hu : ‖u‖ = 1) :
    (∫ x, exp (-(energy u x)/2) ∂standard k ℓ) = ((√2)^ℓ)⁻¹ := by
  have hc (v : Fin ℓ → ℝ) :
      phase (standard k ℓ) (rowVec u) v = (exp (-(∑ a, v a ^ 2)/2) : ℂ) := by
    unfold phase
    simp_rw [coeff_dot]
    rw [standard_char,coeff_sq u hu]
  have ht := heat_identity (standard k ℓ) (rowVec u) (measurable_rowVec u)
    (show (0:ℝ) < 1/2 by norm_num)
  have hg : (∫ v : Fin ℓ → ℝ, exp (-(∑ a, v a ^ 2))) = (√π)^ℓ := by
    simp_rw [← Finset.sum_neg_distrib,Real.exp_sum]
    rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin ℓ) (t : ℝ) => exp (-(t^2)))]
    have he : (∫ t : ℝ, exp (-(t^2))) = √π := by simpa using integral_gaussian 1
    simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp_rw [hc,← Complex.ofReal_mul,← Real.exp_add,
    show ∀ t : ℝ, -t/2 + -(1/2)*t = -t by intro t; ring] at ht
  rw [integral_complex_ofReal,hg,show (4:ℝ)*(1/2) = 2 by norm_num,
    show π / (1/2) = π * 2 by ring,Real.sqrt_mul pi_pos.le,mul_pow] at ht
  have he := Complex.ofReal_injective ht
  rw [mul_assoc] at he
  have h1 := mul_left_cancel₀ (by positivity : (√π)^ℓ ≠ 0)
    ((mul_one ((√π)^ℓ)).trans he)
  have hn : (√2)^ℓ ≠ 0 := by positivity
  exact mul_left_cancel₀ hn (h1.symm.trans (mul_inv_cancel₀ hn).symm)

private theorem sqrt_two_pow (ℓ : ℕ) :
    (√2)^ℓ = exp (ℓ * (log 2 / 2)) := by
  rw [← Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.exp_nat_mul,exp_log (by positivity)]

theorem energy_upper_tail (u : Space k) (hu : ‖u‖ = 1) :
    (standard k ℓ).real {x | 3 * (ℓ:ℝ) / 2 < energy u x} ≤ exp (-(ℓ:ℝ)/40) := by
  obtain ⟨hi,hb⟩ := upper_moment (ℓ := ℓ) u hu
  let t := 3 * (ℓ:ℝ)/8
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le) hi (exp t)
  rw [← mul_le_mul_iff_right₀ (exp_pos t)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos t).le).trans
    (ht.trans (hb.trans ?_))
  · intro x hx
    change 3 * (ℓ:ℝ) / 2 < energy u x at hx
    exact exp_le_exp.mpr (by unfold t; linarith)
  rw [sqrt_two_pow,← Real.exp_add,Real.exp_le_exp]
  unfold t
  linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) ℓ)]

theorem energy_lower_tail (u : Space k) (hu : ‖u‖ = 1) :
    (standard k ℓ).real {x | energy u x < (ℓ:ℝ) / 2} ≤ exp (-(ℓ:ℝ)/40) := by
  have hi : Integrable (fun x => exp (-(energy u x)/2)) (standard k ℓ) := by
    refine (integrable_const (1:ℝ)).mono'
      (((measurable_energy u).neg.div_const 2).exp.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)
  let t := -(ℓ:ℝ)/4
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le) hi (exp t)
  rw [← mul_le_mul_iff_right₀ (exp_pos t)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos t).le).trans
    (ht.trans ?_)
  · intro x hx
    change energy u x < (ℓ:ℝ) / 2 at hx
    exact exp_le_exp.mpr (by unfold t; linarith)
  rw [lower_moment u hu,sqrt_two_pow,← Real.exp_neg,← Real.exp_add,Real.exp_le_exp]
  unfold t
  linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) ℓ)]

end FiniteBorsuk.MatrixModel.Gauss
