module

public import FiniteBorsuk.HurwitzProfile

/-!
# The second variation contradicts the cap bound

For negative second derivative the expression H″ g + 12 H′ takes
its smallest value at the largest admissible gradient. The profile
inequality makes even this value positive. The positive penalty
also rules out a vanishing gradient.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Profile

theorem incompatible {a ε δ g y : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (he : 0 < ε) (hd : 0 < δ) (hg : 0 ≤ g) (hbound : g ≤ gamma (invB a))
    (hy : 0 ≤ y)
    (hineq : deriv (deriv (H ε)) a * g^2 + 12 * deriv (H ε) a * g +
      δ * (4 + 12*y) ≤ 0) : False := by
  have hf := deriv_H_pos he ha
  have hγ := gamma_pos (invB_interior ha)
  have hcross := (div_lt_div_iff₀ hγ hf).mp (ratio_H_gt he ha)
  have hsum : 0 < deriv (deriv (H ε)) a * g + 12 * deriv (H ε) a := by
    rcases le_total 0 (deriv (deriv (H ε)) a) with h | h
    · positivity
    · linarith only [hcross,mul_le_mul_of_nonpos_left hbound h]
  have hpen : 0 < δ * (4 + 12*y) := by positivity
  nlinarith only [hineq,hpen,mul_nonneg hsum.le hg]

end FiniteBorsuk.Hurwitz.Profile
