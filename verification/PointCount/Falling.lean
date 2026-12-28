import PointCount.BooleanCount

/-! The relation between the size of the Boolean layer and the count of
ordered samples without replacement. -/

namespace PointCount

open BooleanCount

/-- The falling factorial (n)ₘ. It is zero when more than n points are requested. -/
def falling : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, m + 1 => (n + 1) * falling n m

theorem choose_pos {n m : Nat} (hm : m ≤ n) : 0 < choose n m := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [this, choose]
  | succ n ih =>
    cases m with
    | zero => simp [choose]
    | succ m =>
      rw [choose]
      exact Nat.lt_of_lt_of_le (ih (Nat.le_of_succ_le_succ hm)) (Nat.le_add_left _ _)

/-- Pascal's recurrence gives the adjacent-layer ratio without any division. -/
theorem pascal_ratio (n m : Nat) :
    choose (n+1) (m+1) * (m+1) = choose n m * (n+1) := by
  induction n generalizing m with
  | zero => cases m <;> simp [choose]
  | succ n ih =>
    cases m with
    | zero =>
      have h := ih 0
      simp only [choose, Nat.one_mul] at h ⊢
      omega
    | succ m =>
      calc
        choose (n+2) (m+2) * (m+2) =
            choose (n+1) (m+2) * (m+2) +
            (choose (n+1) (m+1) * (m+1) + choose (n+1) (m+1)) := by
              rw [choose, Nat.add_mul, Nat.mul_succ (choose (n+1) (m+1))]
        _ = (choose n (m+1) + choose n m) * (n+1) + choose (n+1) (m+1) := by
              rw [ih (m+1), ih m, Nat.add_mul, Nat.add_assoc]
        _ = choose (n+1) (m+1) * (n+2) := by
              rw [Nat.mul_succ (choose (n+1) (m+1)) (n+1), choose]

theorem factorial_choose (n m : Nat) : fact m * choose n m = falling n m := by
  induction n generalizing m with
  | zero => cases m <;> simp [choose, fact, falling]
  | succ n ih =>
    cases m with
    | zero => simp [choose, fact, falling]
    | succ m =>
      rw [fact, falling, Nat.mul_comm (m+1), Nat.mul_assoc,
        Nat.mul_comm (m+1), pascal_ratio, ← Nat.mul_assoc, ih, Nat.mul_comm]

end PointCount
