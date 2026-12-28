import PointCount.Selection

/-!
Integer bounds for the record argument. The record budget obtained from
the paper's edge lower bound is much smaller than 10⁻⁴⁰ m. At that
precision one can sum over all records without conditioning on their
inclusion, using a factorial moment of order 10⁻⁸ m.
-/

namespace PointCount.Amplification
open Selection

/-- The least natural number at least (1/45 - 10⁻⁷)n. -/
def cutoff (n : Nat) := (9999955 * n + 449999999) / 450000000

theorem cutoff_pos {n : Nat} (hn : 0 < n) : 0 < cutoff n := by
  unfold cutoff
  omega

theorem cutoff_iff (n j : Nat) : cutoff n ≤ j ↔ 9999955 * n ≤ 450000000 * j := by
  unfold cutoff
  omega

/-- A denominator-free Bernoulli inequality. -/
private theorem grow (a b : Nat) (gap : 1000001 * a ≤ 1000000 * b) (j : Nat) :
    (1000000 + j) * a^j ≤ 1000000 * b^j := by
  have ab : a ≤ b := by omega
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.add_assoc, Nat.succ_mul,
      ← Nat.mul_assoc, ← Nat.mul_assoc]
    have one := Nat.mul_le_mul_right a ih
    rw [Nat.mul_assoc 1000000] at one
    have two := Nat.mul_le_mul_right a (Nat.pow_le_pow_left ab j)
    have three := Nat.mul_le_mul_right (b^j) gap
    rw [Nat.mul_assoc, Nat.mul_comm a, Nat.mul_assoc, Nat.mul_comm b (b^j)] at three
    rw [Nat.mul_assoc 1000000 (b^j) b]
    omega

/-- Every block of 9,000,000 moment factors saves one decimal digit. -/
theorem power_gap {a b : Nat} (gap : 1000001 * a ≤ 1000000 * b)
    {digits l : Nat} (budget : 9000000 * digits ≤ l) :
    pow10 digits * a^l ≤ b^l := by
  have ten : 10 * a^9000000 ≤ b^9000000 := by
    have h := grow a b gap 9000000
    omega
  have full : pow10 digits * a^(9000000 * digits) ≤ b^(9000000 * digits) := by
    rw [Nat.pow_mul, Nat.pow_mul, pow10, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left ten digits
  have rem := Nat.pow_le_pow_left (show a ≤ b by omega) (l - 9000000 * digits)
  have h := Nat.mul_le_mul full rem
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le budget] at h
  exact h

def digits (r : Nat) := 2000 + 36000000 * (r+1)

/-- r is the maximum record size and l is the factorial moment order. -/
theorem budget {r l : Nat} (hr : 0 < r) (hl : l = 10^32 * r) :
    9000000 * digits r ≤ l := by
  unfold digits
  omega

theorem record_factor {n : Nat} (hn : n < pow10 36000000) (r : Nat) :
    pow10 2000 * (n+1)^(r+1) ≤ pow10 (digits r) := by
  have aux (a b k : Nat) : pow10 (a + b*k) = pow10 a * (pow10 b)^k := by
    rw [pow10, Nat.pow_add, Nat.pow_mul]
    rfl
  rw [digits, aux]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)

/-- At the stated thinning rate there is a fixed multiplicative gap between
the threshold falling factorial and its expectation. -/
theorem sample_gap {m n r l c : Nat} (hm : m = 10^40 * r) (hl : l = 10^32 * r)
    (small : c < cutoff n) :
    1000001 * (m * c) ≤ 1000000 * ((((m+44)/45 - r) - l) * n) := by
  have size : 450000000 * c < 9999955 * n :=
    Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt small ((cutoff_iff n c).mpr h))
  have one := Nat.mul_le_mul_left r (Nat.le_of_lt size)
  have two := Nat.mul_le_mul_right n (show 222222 * r * 10^33 ≤ (m+44)/45 - r - l by omega)
  rw [Nat.mul_left_comm, Nat.mul_left_comm r 9999955] at one
  rw [Nat.mul_comm (222222 * r), Nat.mul_assoc, Nat.mul_assoc] at two
  rw [show m * c = 10^40 * (r*c) by rw [hm, Nat.mul_assoc]]
  omega

theorem threshold_pos {m r l : Nat} (hr : 0 < r) (hm : m = 10^40 * r)
    (hl : l = 10^32 * r) : l < (m+44)/45 - r := by
  omega

end PointCount.Amplification
