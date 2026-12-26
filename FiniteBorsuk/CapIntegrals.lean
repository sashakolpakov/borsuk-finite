module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! The two cap constants, with their actual real definite integrals. -/

@[expose] public section
noncomputable section
open Real

namespace FiniteBorsuk

private theorem sineSeven (b : ℝ) :
    (∫ x in 0..b, sin x ^ 7) =
    -(sin b ^ 6 * cos b) / 7 + 6 / 7 *
      (-(sin b ^ 4 * cos b) / 5 + 4 / 5 *
        (-(sin b ^ 2 * cos b) / 3 + 2 / 3 * (1 - cos b))) := by
  rw [integral_sin_pow 5, integral_sin_pow 3, integral_sin_pow 1]
  simp only [pow_one, integral_sin, sin_zero, cos_zero]
  norm_num

/-- This is the angular normalization used by LeanShadow in real order nine. -/
theorem realCap :
    (∫ x in 0..(π/2), sin x ^ 7)⁻¹ * (∫ x in 0..(π/4), sin x ^ 7) =
      1 - 177 / (128 * Real.sqrt 2) := by
  have hs : sin (π / 4) ^ 2 = 1 / 2 := by
    rw [sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [sineSeven, sineSeven, cos_pi_div_two, sin_pi_div_two, cos_pi_div_four,
    show sin (π/4) ^ 6 = (sin (π/4) ^ 2) ^ 3 by ring,
    show sin (π/4) ^ 4 = (sin (π/4) ^ 2) ^ 2 by ring, hs]
  have h : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

/-- After the substitution s = 1-r, the HP⁴ tail is a polynomial integral. -/
theorem quaternionicCap :
    (∫ s in (0 : ℝ)..(1/2), 72 * (1-s) * s ^ 7) = 5 / 256 := by
  have h : (fun s : ℝ => 72 * (1-s) * s ^ 7) = fun s => 72 * (s^7 - s^8) := by
    funext s
    ring
  rw [h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_pow, integral_pow]
  norm_num

end FiniteBorsuk
