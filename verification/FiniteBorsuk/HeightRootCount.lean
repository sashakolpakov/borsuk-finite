import PointCount.Tails
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the m-th root of an ordered count to the size of its
alphabet. The exponent m is kept symbolic throughout. -/
open PointCount
namespace FiniteBorsuk.Height

private theorem root_lower {n D C F : ℝ} {m : ℕ} (hm : 0 < m)
    (hd : 10^50 ≤ D) (hn : D*m ≤ n) (hc : 0 ≤ C)
    (hf : (n-m)^m ≤ F) (h : (D-1)*F < D*C) :
    (1-1/10^40)*n < C ^ ((m:ℝ)⁻¹) := by
  have hd' : 0 < D := lt_of_lt_of_le (by norm_num) hd
  have h0 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) m)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h1 : 0 ≤ n-m := by linarith only [h0,hn,hm']
  let q : ℝ := 1-1/10^50
  have hq : 0 ≤ q := by unfold q; norm_num
  have uq : q ≤ 1 := by unfold q; norm_num
  have dq : D*q ≤ D-1 := by unfold q; linarith only [hd]
  have aux : (1-1/10^40)*n ≤ q*(n-m) := by
    unfold q
    linarith only [hn,hm',h0]
  refine lt_of_le_of_lt aux (lt_of_pow_lt_pow_left₀ m (Real.rpow_nonneg hc _) ?_)
  rw [Real.rpow_inv_natCast_pow hc hm.ne',mul_pow]
  apply lt_of_mul_lt_mul_left _ hd'.le
  rw [← mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul
    ((mul_le_mul_of_nonneg_left (pow_le_of_le_one hq uq hm.ne') hd'.le).trans dq)
    hf (pow_nonneg h1 _) (by linarith only [hd])) h

theorem root_comparison {n D C m : ℕ} (hm : 0 < m)
    (hd : 10^50 ≤ D) (hn : D*m ≤ n)
    (h : (D-1)*falling n m < D*C ∧ C ≤ falling n m) :
    (1-1/10^40)*(n:ℝ) < (C:ℝ) ^ ((m:ℝ)⁻¹) ∧
    (C:ℝ) ^ ((m:ℝ)⁻¹) ≤ n := by
  have hD : 1 ≤ D := le_trans (by decide) hd
  have hmn := (Nat.le_mul_of_pos_left m hD).trans hn
  constructor
  · refine root_lower (F := (falling n m:ℝ)) (D := (D:ℝ)) hm (by exact_mod_cast hd)
      (by exact_mod_cast hn) (Nat.cast_nonneg _) ?_ ?_
    · rw [← Nat.cast_sub hmn, ← Nat.cast_pow]
      exact Nat.cast_le.mpr (pow_le_falling le_rfl hmn)
    · rw [← Nat.cast_one, ← Nat.cast_sub hD, ← Nat.cast_mul, ← Nat.cast_mul]
      exact Nat.cast_lt.mpr h.1
  · apply le_of_pow_le_pow_left₀ hm.ne' (Nat.cast_nonneg _)
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hm.ne',← Nat.cast_pow]
    exact Nat.cast_le.mpr (h.2.trans (falling_le_pow _ _))

end FiniteBorsuk.Height
