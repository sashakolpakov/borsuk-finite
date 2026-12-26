module

public import FiniteBorsuk.RealSeries
public import FiniteBorsuk.RealDissection
public import FiniteBorsuk.RealRoots
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# The two real frequency descriptions agree

The dissection is indexed by rational numbers in [0,1). The congruence
calculation uses characters of the profinite integers. The equivalence
below preserves both the phase on integer arguments and the denominator.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Polynomial Topology
open scoped Classical
namespace FiniteBorsuk.RealTransfer.System

attribute [local instance] primeFact

def modulus (j : ℕ) := ∏ p : primesThrough j, p.val.val ^ j

theorem modulus_pos (j : ℕ) : 0 < modulus j :=
  Finset.prod_pos (fun p _ => pow_pos p.val.prop.pos _)

theorem dvd_modulus {q : ℕ} (hq : 0 < q) : q ∣ modulus q := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hk : k = 0
  · simp [hk]
  have hle := Nat.le_of_dvd hq hpk
  have hsmall : p ≤ q := (Nat.le_self_pow hk p).trans hle
  let p' : Nat.Primes := ⟨p, hp⟩
  have hm : p' ∈ primesThrough q := by
    rw [primesThrough, Set.Finite.mem_toFinset]
    exact hsmall
  have hkq : k ≤ q :=
    (Nat.lt_two_pow_self (n := k)).le.trans ((Nat.pow_le_pow_left hp.two_le k).trans hle)
  exact (pow_dvd_pow p hkq).trans
    (Finset.dvd_prod_of_mem (fun r : primesThrough q => r.val.val ^ q)
      (Finset.mem_univ (⟨p', hm⟩ : primesThrough q)))

theorem eval_power (j : ℕ) (a : Frequency j) :
    evaluateFrequency a 1 ^ modulus j = 1 := by
  rw [phase_pow]
  refine Finset.prod_eq_one fun p _ => ?_
  have hq : p.val.val ^ j ∣ modulus j := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hq, mul_zero, AddChar.map_zero_eq_one]

theorem roots_exhaust (z : ℂ) (hz : 0 < orderOf z) :
    ∃ χ : GlobalFrequency, χ.val 1 = z := by
  let j := orderOf z
  let S := nthRootsFinset (modulus j) (1 : ℂ)
  have hc : Fintype.card (Frequency j) = modulus j := by
    unfold Frequency
    rw [Fintype.card_pi]
    simp [ZMod.card, modulus]
  let f : Frequency j → S := fun a => ⟨evaluateFrequency a 1,
    (mem_nthRootsFinset (modulus_pos j) _).mpr (eval_power j a)⟩
  have hi : Function.Injective f := fun a b h =>
    (embedFrequency j).injective (frequency_ext (congrArg Subtype.val h))
  have hs : Fintype.card S ≤ Fintype.card (Frequency j) := by
    unfold S
    rw [hc, Fintype.card_coe, nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, le_antisymm (Fintype.card_le_of_injective f hi) hs⟩).2
  have hm : z ∈ S :=
    (mem_nthRootsFinset (modulus_pos j) _).mpr (orderOf_dvd_iff_pow_eq_one.mp (dvd_modulus hz))
  obtain ⟨u, hu⟩ := hsur ⟨z, hm⟩
  exact ⟨embedFrequency j u, congrArg Subtype.val hu⟩

def centerEquiv : GlobalFrequency ≃ Arc.Center :=
  Equiv.ofBijective (fun χ => (Arc.exists_angle (χ.val 1) (denominator_pos χ)).choose) (by
    have hs (χ : GlobalFrequency) :=
      (Arc.exists_angle (χ.val 1) (denominator_pos χ)).choose_spec
    constructor
    · intro χ ψ h
      exact frequency_ext ((hs χ).symm.trans ((congrArg Arc.angle h).trans (hs ψ)))
    · intro r
      obtain ⟨χ, hχ⟩ := roots_exhaust (Arc.angle r) ((Arc.angle_order r).symm ▸ r.val.den_pos)
      exact ⟨χ, Arc.angle_injective ((hs χ).trans hχ)⟩)

theorem center_angle (χ : GlobalFrequency) : Arc.angle (centerEquiv χ) = χ.val 1 :=
  (Arc.exists_angle (χ.val 1) (denominator_pos χ)).choose_spec

theorem center_den (χ : GlobalFrequency) : (centerEquiv χ).val.den = denominator χ := by
  rw [← Arc.angle_order, center_angle, denominator]

theorem integral_argument (χ : GlobalFrequency) (n : ℤ) :
    χ.val (n : ScalarRing) =
      Complex.exp (2 * Real.pi * Complex.I * ((centerEquiv χ).val : ℂ) * n) := by
  rw [← Arc.angle_pow, center_angle]
  obtain ⟨j, a, ha⟩ := χ.prop
  rw [← ha]
  unfold evaluateFrequency phase
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [Pi.one_apply, Pi.intCast_apply, map_one, mul_one, map_intCast,
    ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_comm]

theorem arcMask_measurable_helper (N : ℕ) :
    Measurable (fun z : GlobalFrequency × ℝ => Arc.mask N (centerEquiv z.1).val z.2) := by
  apply measurable_from_prod_countable_right
  intro a
  exact Arc.mask_measurable N (centerEquiv a).val

def arcMask (N : ℕ) (z : GlobalFrequency × ℝ) := Arc.mask N (centerEquiv z.1).val z.2

theorem arcMask_tendsto (z : GlobalFrequency × ℝ) :
    Tendsto (fun N => arcMask N z) atTop (𝓝 1) :=
  Arc.mask_tendsto _ _

end FiniteBorsuk.RealTransfer.System
