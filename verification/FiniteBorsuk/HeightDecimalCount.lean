import FiniteBorsuk.HeightDecimalScale
import FiniteBorsuk.HeightRootCount
import FiniteBorsuk.HeightConclusions

/-! Section 9. The numerical interval for the actual integer n and
the normalized number C of projector tuples, with the published m. -/
noncomputable section
open PointCount Selection
namespace FiniteBorsuk.Height

private theorem positive (k : ℕ) : 0 < pow10 k := Nat.pow_pos (by decide)
private theorem slack : 10^50 ≤ pow10 1000 :=
  Nat.pow_le_pow_right (by decide) (by decide : 50 ≤ 1000)

private theorem decimal_mul {a b c : ℕ} (h : a+b ≤ c) :
    pow10 a * pow10 b ≤ pow10 c := by
  unfold pow10
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h

private theorem sparse : pow10 1000 * pow10 16000000 ≤ Paper.n :=
  (decimal_mul (by decide : 1000+16000000 ≤ 35500000)).trans Paper.size.1.le

theorem root_size :
    (1-1/10^40)*(Paper.n:ℝ) <
      (Paper.points.length:ℝ) ^ ((pow10 16000000:ℝ)⁻¹) ∧
    (Paper.points.length:ℝ) ^ ((pow10 16000000:ℝ)⁻¹) ≤ Paper.n :=
  root_comparison (positive _) slack sparse point_count

theorem decimal_count :
    let D := (pow10 35732398 : ℝ)
    let c := (Paper.points.length:ℝ) ^ ((pow10 16000000:ℝ)⁻¹)
    7.27494685888868408272862 < c / D ∧
      c / D ≤ (Paper.n:ℝ)/D ∧
      (Paper.n:ℝ)/D < 7.27494685888868408272863 := by
  have ht : 0 < (pow10 35732398 : ℝ) := Nat.cast_pos.mpr (positive _)
  exact ⟨normalized_size.1.trans (div_lt_div_of_pos_right root_size.1 ht),
    div_le_div_of_nonneg_right root_size.2 ht.le,normalized_size.2⟩

end FiniteBorsuk.Height
