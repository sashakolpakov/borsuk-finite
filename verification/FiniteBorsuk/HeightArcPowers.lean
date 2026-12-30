import FiniteBorsuk.HeightArcPrimeTools
import FiniteBorsuk.HeightPrimes
import PointCount.PrefixTotals

/-!
A kernel-checked product decomposition of the **literal** J in the
sieve, and the lower bound for each next prime power in §7.3.
-/

namespace FiniteBorsuk.HeightArc
open PointCount SieveData

set_option maxHeartbeats 4000000 in
theorem powers_checked : powersTree 12 1 = J := by decide +kernel

theorem prime_dvd_J {p : ℕ} (hp : p.Prime) : p ∣ J ↔ p ≤ 3000 := by
  refine ⟨fun h => tree_divisor hp 12 1 (powers_checked.symm ▸ h),Height.small_dvd hp.pos⟩

def jumpPower (p : ℕ) := p ^ (J.factorization p + 1)

theorem jumpPower_large (p : ℕ) (hp : p ∈ smallPrimes) : 10^11 < jumpPower p := by
  have pr := ((mem_smallPrimes p).mp hp).1
  have h := log_power_dvd hp
  rw [powers_checked] at h
  have he := (pr.pow_dvd_iff_le_factorization Paper.J_pos.ne').mp h
  exact (Nat.lt_pow_succ_log_self pr.one_lt (10^11)).trans_le
    (Nat.pow_le_pow_right pr.pos (Nat.succ_le_succ he))

end FiniteBorsuk.HeightArc
