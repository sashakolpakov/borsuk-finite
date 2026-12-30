module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

/-!
The old-prime part of the sieve, checked with a binary product tree.
The screening rule only needs to accept all primes in range. Even
if it admitted composites, the count would still be an upper bound
and all prime factors of the product would still be in range.
-/

@[expose] public section
namespace FiniteBorsuk.HeightArc

def smallPrimes : Finset ℕ := (Finset.range 3001).filter Nat.Prime

theorem mem_smallPrimes (p : ℕ) : p ∈ smallPrimes ↔ p.Prime ∧ p ≤ 3000 := by
  rw [smallPrimes, Finset.mem_filter, Finset.mem_range, and_comm]
  exact and_congr Iff.rfl (by omega)

def sieveCandidate (a : ℕ) : Bool :=
  decide (2 ≤ a ∧ a ≤ 3000 ∧ a.gcd ((min (a-1) 53).factorial) = 1)

private theorem pass_prime {p : ℕ} (h : p ∈ smallPrimes) : sieveCandidate p = true := by
  obtain ⟨hp,hu⟩ := (mem_smallPrimes p).mp h
  have hl := hp.two_le
  rw [sieveCandidate,decide_eq_true_eq]
  exact ⟨hl,hu,hp.coprime_factorial_of_lt (lt_of_le_of_lt (min_le_left _ _) (by omega))⟩

private def tally : ℕ → ℕ → ℕ
  | 0, a => if sieveCandidate a then 1 else 0
  | d+1, a => tally d a + tally d (a + 2^d)

private theorem tally_bound (d a : ℕ) (E : Finset ℕ)
    (h : ∀ p ∈ E, p ∈ smallPrimes ∧ a ≤ p ∧ p < a + 2^d) : E.card ≤ tally d a := by
  induction d generalizing a E with
  | zero =>
    by_cases he : E.Nonempty
    · obtain ⟨p,hp⟩ := he
      have eq (n) (hn : n ∈ E) : n = a := by
        obtain ⟨_,l,u⟩ := h n hn
        rw [Nat.pow_zero] at u
        omega
      have ht := pass_prime (h p hp).1
      rw [eq p hp] at ht
      rw [tally,ite_eq_left ht]
      exact Finset.card_le_one.mpr fun _ hb _ hc => (eq _ hb).trans (eq _ hc).symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
      exact Nat.zero_le _
  | succ d ih =>
    rw [tally,← Finset.card_filter_add_card_filter_not (s:=E) (fun p => p < a+2^d)]
    apply Nat.add_le_add
    · apply ih
      intro p hp
      obtain ⟨hp,hu⟩ := Finset.mem_filter.mp hp
      exact ⟨(h p hp).1,(h p hp).2.1,hu⟩
    · apply ih
      intro p hp
      obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hp
      obtain ⟨t,_,hu⟩ := h p hp
      rw [Nat.pow_succ] at hu
      exact ⟨t,Nat.le_of_not_lt hl,by omega⟩

set_option maxHeartbeats 2400000 in
private theorem tally_checked : tally 12 1 = 430 := by decide +kernel

theorem smallPrimes_card : smallPrimes.card ≤ 430 := by
  rw [← tally_checked]
  apply tally_bound
  intro p hp
  have h := (mem_smallPrimes p).mp hp
  exact ⟨hp,h.1.pos,lt_of_le_of_lt h.2 (by decide)⟩

def powersTree : ℕ → ℕ → ℕ
  | 0, a => if sieveCandidate a then a^(Nat.log a (10^11)) else 1
  | d+1, a => powersTree d a * powersTree d (a + 2^d)

private theorem power_dvd {p : ℕ} (hp : p ∈ smallPrimes) (d a : ℕ)
    (hl : a ≤ p) (hu : p < a+2^d) : p^(Nat.log p (10^11)) ∣ powersTree d a := by
  induction d generalizing a with
  | zero =>
    rw [Nat.pow_zero] at hu
    have e : p = a := by omega
    subst a
    rw [powersTree,ite_eq_left (pass_prime hp)]
  | succ d ih =>
    rw [powersTree]
    rw [Nat.pow_succ] at hu
    by_cases h : p < a+2^d
    · exact dvd_mul_of_dvd_left (ih _ hl h) _
    · exact dvd_mul_of_dvd_right (ih _ (Nat.le_of_not_lt h) (by omega)) _

theorem log_power_dvd {p : ℕ} (hp : p ∈ smallPrimes) :
    p^(Nat.log p (10^11)) ∣ powersTree 12 1 := by
  have h := (mem_smallPrimes p).mp hp
  exact power_dvd hp _ _ h.1.pos (lt_of_le_of_lt h.2 (by decide))

theorem tree_divisor {p : ℕ} (hp : p.Prime) (d a : ℕ) (h : p ∣ powersTree d a) :
    p ≤ 3000 := by
  induction d generalizing a with
  | zero =>
    rw [powersTree] at h
    split at h
    · rename_i he
      rw [sieveCandidate,decide_eq_true_eq] at he
      exact (Nat.le_of_dvd (by have := he.1; omega) (hp.dvd_of_dvd_pow h)).trans he.2.1
    · exact False.elim (hp.not_dvd_one h)
  | succ d ih =>
    rw [powersTree,hp.dvd_mul] at h
    exact h.elim (ih _) (ih _)

end FiniteBorsuk.HeightArc
