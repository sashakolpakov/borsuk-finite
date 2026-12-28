import PointCount.Selection

/-! The numerical biclique loss in the sampling argument, conditional on
the occurrence count. All arithmetic on the large powers stays symbolic. -/

namespace BicliqueLoss

open Selection

private theorem compareExponents (a b c d e : Nat)
    (h : a + (b + c * 90) + d * 20 ≤ e * 20) :
    pow10 a * (pow10 b * (pow10 c) ^ 90) * (pow10 d) ^ 20 ≤ (pow10 e) ^ 20 := by
  simp only [pow10, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h

theorem estimate {n m copies : Nat} (nlow : pow10 35500000 ≤ n)
    (mhigh : m ≤ pow10 16000000)
    (upper : copies ≤ pow10 400 * (pow10 4000000) ^ 90) :
    pow10 2000 * copies * m ^ 20 ≤ n ^ 20 :=
  Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left (pow10 2000) upper)
    (Nat.pow_le_pow_left mhigh 20))
    (Nat.le_trans (compareExponents 2000 400 4000000 16000000 35500000 (by decide))
      (Nat.pow_le_pow_left nlow 20))

private theorem tenPos (k : Nat) : 0 < pow10 k := Nat.pow_pos (by decide)

theorem loss {n m copies samples hits : Nat} (nlow : pow10 35500000 ≤ n)
    (mhigh : m ≤ pow10 16000000)
    (upper : copies ≤ pow10 400 * (pow10 4000000) ^ 90)
    (occurrences : hits * n ^ 20 ≤ copies * m ^ 20 * samples) :
    pow10 2000 * hits ≤ samples := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (tenPos 35500000) nlow
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hn : 0 < n ^ 20)
  calc
    pow10 2000 * hits * n ^ 20 = pow10 2000 * (hits * n ^ 20) := Nat.mul_assoc _ _ _
    _ ≤ pow10 2000 * (copies * m ^ 20 * samples) := Nat.mul_le_mul_left _ occurrences
    _ = pow10 2000 * copies * m ^ 20 * samples := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    _ ≤ n ^ 20 * samples := Nat.mul_le_mul_right _ (estimate nlow mhigh upper)
    _ = samples * n ^ 20 := Nat.mul_comm _ _

end BicliqueLoss
