module

public import FiniteBorsuk.RealCharacters
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Counting rational frequencies in the real transfer

A character of the profinite integers is determined by its value at
one. Counting roots of unity then bounds the number of characters of
order q by q. In order nine we can weaken either Fourier bound to
inverse cubes in the denominator and in the real frequency.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Polynomial
open scoped Classical
namespace FiniteBorsuk.RealTransfer.System

attribute [local instance] primeFact

theorem phase_pow {j : ℕ} (a : Frequency j) (n : ℕ) :
    evaluateFrequency a 1 ^ n =
      ∏ p, ZMod.stdAddChar (a p * (n : ZMod (p.val.val ^ j))) := by
  unfold evaluateFrequency phase
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [Pi.one_apply, map_one, mul_one, ← AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul, mul_comm]

theorem frequency_ext {χ ψ : GlobalFrequency} (h : χ.val 1 = ψ.val 1) : χ = ψ := by
  obtain ⟨j, hχ, hψ⟩ := ((eventually_cutoff χ).and (eventually_cutoff ψ)).exists
  obtain ⟨a, rfl⟩ := hχ
  obtain ⟨b, rfl⟩ := hψ
  change evaluateFrequency a 1 = evaluateFrequency b 1 at h
  apply Subtype.ext
  change evaluateFrequency a = evaluateFrequency b
  funext x
  let s (p : Nat.Primes) := p.val ^ j
  let r (p : Nat.Primes) := (PadicInt.toZModPow j (x p)).val
  have hp : Set.Pairwise (primesThrough j : Set Nat.Primes) (fun p q => (s p).Coprime (s q)) := by
    intro p _ q _ hne
    have hne' : p.val ≠ q.val := fun e => hne (Subtype.ext e)
    exact ((Nat.coprime_primes p.prop q.prop).mpr hne').pow _ _
  obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset r s (primesThrough j)
    (fun p _ => pow_ne_zero j p.prop.ne_zero) hp
  have e (u : Frequency j) : evaluateFrequency u 1 ^ n = evaluateFrequency u x := by
    rw [phase_pow]
    unfold evaluateFrequency phase
    refine Finset.prod_congr rfl fun p _ => ?_
    have he : (n : ZMod (p.val.val ^ j)) = PadicInt.toZModPow j (x p.val) :=
      (ZMod.natCast_eq_natCast_iff _ _ _ |>.mpr (hn p.val p.prop)).trans
        (ZMod.natCast_zmod_val _)
    rw [he]
  rw [← e, ← e, h]

def denominator (χ : GlobalFrequency) := orderOf (χ.val 1)

theorem denominator_pos (χ : GlobalFrequency) : 0 < denominator χ := by
  obtain ⟨j, a, ha⟩ := χ.prop
  unfold denominator
  rw [← ha, orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  let q := ∏ p : primesThrough j, p.val.val ^ j
  refine ⟨q, Finset.prod_pos (fun p _ => pow_pos p.val.prop.pos _), ?_⟩
  rw [phase_pow]
  refine Finset.prod_eq_one fun p _ => ?_
  have hq : p.val.val ^ j ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hq, mul_zero, AddChar.map_zero_eq_one]

private abbrev Roots (q : ℕ) := ↥(nthRootsFinset q (1 : ℂ))

private def code (χ : GlobalFrequency) : Σ q : ℕ, Roots q :=
  ⟨denominator χ, χ.val 1, (mem_nthRootsFinset (denominator_pos χ) _).mpr (pow_orderOf_eq_one _)⟩

private theorem cube_sum (β : ℕ → Type) [∀ q, Fintype (β q)]
    (hβ : ∀ q, Fintype.card (β q) ≤ q) :
    Summable (fun z : Σ q : ℕ, β q => ((z.1 : ℝ)^3)⁻¹) := by
  refine (summable_sigma_of_nonneg (fun z => by positivity)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  have h2 : Summable (fun q : ℕ => ((q : ℝ)^2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  apply Summable.of_nonneg_of_le (fun q => tsum_nonneg fun _ => by positivity) _ h2
  intro q
  have hq := hβ q
  rw [tsum_fintype]
  change (∑ _b : β q, ((q : ℝ)^3)⁻¹) ≤ _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ ≤ (q : ℝ) * ((q : ℝ)^3)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
    _ = _ := by
      by_cases hz : q = 0
      · simp [hz]
      have : (q : ℝ) ≠ 0 := by exact_mod_cast hz
      field_simp

theorem summable_denominator :
    Summable (fun χ : GlobalFrequency => ((denominator χ : ℝ)^3)⁻¹) := by
  have hc : Function.Injective code := by
    intro χ ψ h
    exact frequency_ext (congrArg (fun z : Σ q : ℕ, Roots q => z.2.val) h)
  have hr (q : ℕ) : Fintype.card (Roots q) ≤ q := by
    rw [Fintype.card_coe, nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots q 1)
  have hs := (cube_sum Roots hr).comp_injective hc
  exact hs

def arcBound (C : ℝ) (z : GlobalFrequency × ℝ) : ℝ :=
  C * (((denominator z.1 : ℝ)^3)⁻¹ * ((1 + ‖z.2‖)^3)⁻¹)

theorem arcBound_integrable (C : ℝ) :
    Integrable (arcBound C) (Measure.count.prod volume) := by
  have h : Integrable (fun χ : GlobalFrequency => ((denominator χ : ℝ)^3)⁻¹) Measure.count := by
    apply integrable_count_iff.mpr
    exact summable_denominator.congr fun i => (Real.norm_of_nonneg (by positivity)).symm
  have ht : Integrable (fun t : ℝ => ((1 + ‖t‖)^3)⁻¹) volume := by
    have hg := integrable_one_add_norm (μ := (volume : Measure ℝ))
      (show (Module.finrank ℝ ℝ : ℝ) < (↑(3 : ℕ) : ℝ) by norm_num)
    apply hg.congr
    filter_upwards with x
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  exact (h.mul_prod ht).const_mul C

end FiniteBorsuk.RealTransfer.System
