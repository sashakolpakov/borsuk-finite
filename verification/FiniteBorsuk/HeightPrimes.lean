import PointCount.SieveData

/-! Kernel check of the small divisors of the published J. We only
need divisibility in this direction for the primitivity estimate.
The binary tree keeps the depth independent of the size of the list. -/
namespace FiniteBorsuk.Height
open PointCount.SieveData

private def block (a : Nat) : Nat → Nat → Bool
  | 0, k => decide (k > 3000 ∨ a % k = 0)
  | d+1, k => block a d k && block a d (k+2^d)

private theorem block_dvd {a k n d : Nat} (h : block a d k = true)
    (lo : k ≤ n) (hi : n < k + 2^d) (lim : n ≤ 3000) : n ∣ a := by
  induction d generalizing k with
  | zero =>
    have e : k = n := by rw [Nat.pow_zero] at hi; omega
    subst k
    rw [block,decide_eq_true_eq] at h
    exact Nat.dvd_of_mod_eq_zero (h.resolve_left (Nat.not_lt_of_ge lim))
  | succ d ih =>
    rw [block,Bool.and_eq_true] at h
    by_cases hn : n < k + 2^d
    · exact ih h.1 lo hn
    · rw [Nat.pow_succ] at hi
      exact ih h.2 (Nat.le_of_not_lt hn) (by omega)

private theorem check : block J 12 1 = true := by decide +kernel

theorem small_dvd {n : Nat} (lo : 0 < n) (hi : n ≤ 3000) : n ∣ J :=
  block_dvd check lo (by change n < 4097; omega) hi

end FiniteBorsuk.Height
