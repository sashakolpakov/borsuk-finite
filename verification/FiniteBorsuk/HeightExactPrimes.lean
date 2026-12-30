import FiniteBorsuk.HeightArcPowers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Verify the exact prime count and the prime product specifying J. -/
open PointCount.SieveData
namespace FiniteBorsuk.HeightArc

theorem candidate_iff (p : ℕ) : sieveCandidate p = true ↔ p ∈ smallPrimes := by
  rw [sieveCandidate,decide_eq_true_eq,mem_smallPrimes]
  constructor
  · rintro ⟨l,u,g⟩
    refine ⟨?_,u⟩
    by_contra bad
    have pr := Nat.minFac_prime (show p ≠ 1 by omega)
    have sq := Nat.minFac_sq_le_self (show 0 < p by omega) bad
    have sm : p.minFac ≤ 53 := by
      have h : p.minFac < 55 := by
        by_contra h
        have le := (Nat.pow_le_pow_left (Nat.le_of_not_lt h) 2).trans (sq.trans u)
        exact (by decide : ¬55^2 ≤ (3000:ℕ)) le
      have h' : p.minFac ≠ 54 := fun e => (by decide : ¬Nat.Prime 54) (e ▸ pr)
      omega
    have lt : p.minFac < p := by
      have q := pr.two_le
      have d : p.minFac*2 ≤ p.minFac^2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul_left _ q
      omega
    have div := Nat.dvd_factorial pr.pos (le_min (by omega : p.minFac ≤ p-1) sm)
    have d := Nat.dvd_gcd (Nat.minFac_dvd p) div
    rw [g] at d
    exact pr.ne_one (Nat.eq_one_of_dvd_one d)
  · rintro ⟨hp,hu⟩
    have hl := hp.two_le
    exact ⟨hl,hu,hp.coprime_factorial_of_lt (lt_of_le_of_lt (min_le_left _ _) (by omega))⟩

private def tallyExact : ℕ → ℕ → ℕ
  | 0, a => if sieveCandidate a then 1 else 0
  | d+1, a => tallyExact d a + tallyExact d (a + 2^d)

private theorem tree_exact (d a : ℕ) (E : Finset ℕ)
    (h : ∀ p, p ∈ E ↔ p ∈ smallPrimes ∧ a ≤ p ∧ p < a + 2^d) :
    E.card = tallyExact d a ∧ (∏ p ∈ E, p^(Nat.log p (10^11))) = powersTree d a := by
  induction d generalizing a E with
  | zero =>
    have test (p) : p ∈ E ↔ p = a ∧ a ∈ smallPrimes := by
      rw [h, Nat.pow_zero]
      constructor
      · rintro ⟨h,l,u⟩
        have e : p = a := by omega
        exact ⟨e,e ▸ h⟩
      · rintro ⟨rfl,ha⟩
        exact ⟨ha,le_rfl,Nat.lt_succ_self _⟩
    simp only [tallyExact,powersTree,candidate_iff]
    by_cases ha : a ∈ smallPrimes
    · have e : E = {a} := by ext p; simp [test,ha]
      simp [e,ha]
    · have e : E = ∅ := by ext p; simp [test,ha]
      simp [e,ha]
  | succ d ih =>
    have left := ih a (E.filter (· < a+2^d)) (fun p => by
      rw [Finset.mem_filter,h,Nat.pow_succ]
      constructor
      · rintro ⟨⟨t,l,_⟩,u⟩; exact ⟨t,l,u⟩
      · rintro ⟨t,l,u⟩; exact ⟨⟨t,l,by omega⟩,u⟩)
    have right := ih (a+2^d) (E.filter (fun p => ¬p < a+2^d)) (fun p => by
      rw [Finset.mem_filter,h,Nat.pow_succ]
      constructor
      · rintro ⟨⟨t,_,u⟩,l⟩; exact ⟨t,by omega,by omega⟩
      · rintro ⟨t,l,u⟩; exact ⟨⟨t,by omega,by omega⟩,by omega⟩)
    rw [tallyExact,powersTree,← left.1,← right.1,← left.2,← right.2,
      Finset.card_filter_add_card_filter_not,Finset.prod_filter_mul_prod_filter_not]
    exact ⟨rfl,rfl⟩

set_option maxHeartbeats 2400000 in
private theorem checked : tallyExact 12 1 = 430 := by decide +kernel

theorem prime_product :
    smallPrimes.card = 430 ∧ J = ∏ p ∈ smallPrimes, p^(Nat.log p (10^11)) := by
  have h := tree_exact 12 1 smallPrimes (fun p => by
    refine ⟨fun hp => ?_,fun hp => hp.1⟩
    obtain ⟨pr,u⟩ := (mem_smallPrimes p).mp hp
    exact ⟨hp,pr.pos,lt_of_le_of_lt u (by decide)⟩)
  exact ⟨h.1.trans checked,powers_checked.symm.trans h.2.symm⟩

theorem modulus_bits : 2^444473 ≤ M ∧ M < 2^444474 := by decide +kernel

end FiniteBorsuk.HeightArc
