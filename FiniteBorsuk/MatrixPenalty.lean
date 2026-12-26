module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From damped pair mass to an exponential bound

We set z = J/32. The factorial estimate follows from just one
summand in exp(16z). A split at J/2 then combines the negative
and positive exponential moments, without an asymptotic constant.
-/

@[expose] public noncomputable section

open MeasureTheory Real Filter Topology

namespace FiniteBorsuk.MatrixModel.Gauss


theorem factorial_decay (J : ℕ) :
    ((J : ℝ) / 32) ^ J / (J.factorial : ℝ) ≤ exp (-(3 * J / 2)) := by
  have hm : exp 2 ≤ 16 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_lt_three, exp_pos 1]
  have hh : exp (2 * J) * (((J : ℝ) / 32) ^ J / (J.factorial : ℝ)) ≤ exp (J / 2) := by
    rw [mul_comm (2:ℝ), exp_nat_mul, ← mul_div_assoc, ← mul_pow]
    refine le_trans ?_ (pow_div_factorial_le_exp _ (show (0:ℝ) ≤ J / 2 by positivity) J)
    gcongr
    nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) J)]
  rw [← mul_le_mul_iff_right₀ (exp_pos (2 * J)), ← exp_add,
    show 2 * (J:ℝ) + -(3 * J / 2) = J/2 by ring]
  exact hh

theorem heat_cost {h J : ℕ} (hj : 0 < J)
    (hc : h * log (π * ((J:ℝ) / 32)) ≤ J) :
    π ^ h ≤ exp (J/2) * (√(π / ((J:ℝ)/32)))^h := by
  let z : ℝ := J / 32
  have hz : 0 < z := by unfold z; positivity
  have hl : (π*z)^h ≤ exp J := by
    rw [← exp_log (show 0 < π*z by positivity), ← exp_nat_mul]
    exact exp_le_exp.mpr hc
  change _ ≤ exp (J/2) * (√(π / z))^h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq (exp _), ← exp_add, add_halves, ← pow_mul (√(π / z)), mul_comm h 2, pow_mul (√(π / z)),
    Real.sq_sqrt (by positivity)]
  calc
    _ = (π*z)^h * (π/z)^h := by
      rw [← mul_pow, ← pow_mul, mul_comm h 2, pow_mul]
      congr 1
      field_simp
    _ ≤ _ := by gcongr

theorem damped_decay {h J : ℕ} (hj : 0 < J)
    (hc : h * log (π * ((J:ℝ) / 32)) ≤ J) {M : ℝ}
    (hb : (√(π / ((J:ℝ)/32)))^h * M ≤ π^h * (J / 32 : ℝ)^J / (J.factorial : ℝ)) :
    M ≤ exp (- (J : ℝ)) := by
  apply (mul_le_mul_iff_right₀ (show 0 < (√(π / ((J:ℝ)/32)))^h by positivity)).mp
  refine hb.trans ?_
  rw [mul_div_assoc]
  calc
    _ ≤ (exp (J/2) * (√(π / ((J:ℝ)/32)))^h) * exp (-(3 * J / 2)) := by
      exact mul_le_mul (heat_cost hj hc) (factorial_decay J) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_comm (exp _), mul_assoc, ← exp_add,
        show (J:ℝ) / 2 + -(3 * J / 2) = -J by ring]


/-- Split according to whether the squared projection is small or large. -/
theorem split_exp {w N J : ℝ} (hN : 0 < N) (hj : 0 < J) (hn : N ≤ 32 * J) :
    1 ≤ exp (J / 2) * exp (-w / (4 * (J / 32))) +
        exp (-(J / 4096)) * exp (w / (8 * N)) := by
  rw [← exp_add, ← exp_add]
  by_cases h : w ≤ J ^ 2 / 16
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    apply Real.one_le_exp_iff.mpr
    field_simp
    nlinarith
  · apply le_add_of_nonneg_of_le (exp_pos _).le
    apply Real.one_le_exp_iff.mpr
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hn hj.le]

theorem split_cost {h J : ℕ} (hj : 16384 ≤ J) (hh : 8192 * h ≤ J) :
    exp (J/2) * exp (-(J:ℝ)) + exp (-(J/4096)) * (2:ℝ)^h ≤ exp (-(J/16384)) := by
  have hJ : (16384:ℝ) ≤ J := by exact_mod_cast hj
  have hH : 8192 * (h:ℝ) ≤ J := by exact_mod_cast hh
  have htwo : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h1 : exp (J/2) * exp (-(J:ℝ)) ≤ exp (-(J/8192)) := by
    rw [← exp_add, exp_le_exp]; linarith
  have h2 : exp (-(J/4096)) * (2:ℝ)^h ≤ exp (-(J/8192)) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) htwo h)
      (exp_pos _).le).trans ?_
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    linarith
  refine (add_le_add h1 h2).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right htwo (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith

variable {X : Type*} [MeasurableSpace X]

theorem two_moments (μ : Measure X) [IsFiniteMeasure μ] {w : X → ℝ}
    (hw : Measurable w) (hw₀ : ∀ p, 0 ≤ w p)
    {h J : ℕ} (hj : 16384 ≤ J) (hh : 8192 * h ≤ J)
    {N : ℝ} (hN : 0 < N) (hn : N ≤ 32 * J)
    (hneg : (∫ p, exp (-(w p) / (4 * (J / 32 : ℝ))) ∂μ) ≤ exp (-(J:ℝ)))
    (hpos : Integrable (fun p => exp (w p / (8*N))) μ ∧
      (∫ p, exp (w p / (8*N)) ∂μ) ≤ (2:ℝ)^h) :
    μ.real Set.univ ≤ exp (-(J/16384)) := by
  have hj' : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hi : Integrable (fun p => exp (-(w p) / (4 * (J / 32 : ℝ)))) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (by fun_prop)
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hw₀ p)) (by positivity)
  have hi' := integral_mono (integrable_const (μ := μ) (1:ℝ))
    ((hi.const_mul (exp (J/2))).add (hpos.1.const_mul (exp (-(J/4096)))))
    (fun p => split_exp (w := w p) hN hj' hn)
  simp only [Pi.add_apply, integral_const, smul_eq_mul, mul_one,
    integral_add (hi.const_mul _) (hpos.1.const_mul _), integral_const_mul] at hi'
  exact hi'.trans ((add_le_add (mul_le_mul_of_nonneg_left hneg (exp_pos _).le)
    (mul_le_mul_of_nonneg_left hpos.2 (exp_pos _).le)).trans (split_cost hj hh))

end FiniteBorsuk.MatrixModel.Gauss
