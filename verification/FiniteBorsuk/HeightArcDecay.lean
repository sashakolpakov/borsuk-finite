module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.Linarith

/-!
Half-integral powers in the comparisons for discarded denominators.
-/
@[expose] public noncomputable section
open MeasureTheory Set
namespace FiniteBorsuk.HeightArc

theorem negative_half {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x ^ (-(n:ℝ)/2) = 1 / Real.sqrt (x^n) := by
  rw [neg_div,Real.rpow_neg hx.le,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hx.le]
  rw [div_eq_mul_inv,one_div,one_div]

end FiniteBorsuk.HeightArc
