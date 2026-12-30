module
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.GCongr
public import FiniteBorsuk.RealMinor
public import FiniteBorsuk.RealDissection
public import FiniteBorsuk.RealRoots

/-! The squared sampling constant used on a centered interval. -/
@[expose] public section
namespace FiniteBorsuk.HeightArc

theorem sampleConstant : Sampling.sampleConstant 1 ≤ 900 := by
  unfold Sampling.sampleConstant
  have a : ⌊2 * (1:ℝ) + 1⌋₊ = 3 := by norm_num
  rw [a]
  have e := mul_self_le_mul_self Real.pi_pos.le Real.pi_lt_d2.le
  norm_num
  nlinarith only [e]

end FiniteBorsuk.HeightArc
