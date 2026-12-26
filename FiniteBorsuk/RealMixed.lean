module

public import FiniteBorsuk.RealSeries

/-!
# An integrable bound from two separate cancellations

The real variable gives decay of order 9/2. The character gives
decay of order 7/2. A geometric mean with weights 1/3 and 2/3
is integrable on the product of the two frequency spaces.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Polynomial
open scoped Classical
namespace FiniteBorsuk.RealTransfer.System

private abbrev Torsion (q : ℕ) := ↥(nthRootsFinset q (1 : ℂ))

private theorem mixed_sum (β : ℕ → Type) [∀ q, Fintype (β q)]
    (hβ : ∀ q, Fintype.card (β q) ≤ q) :
    Summable (fun z : Σ q : ℕ, β q => (z.1 : ℝ)^(-(7:ℝ)/3)) := by
  refine (summable_sigma_of_nonneg (fun z => by positivity)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  have ht : Summable (fun q : ℕ => (q : ℝ)^(-(4:ℝ)/3)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_nonneg_of_le (fun q => tsum_nonneg fun _ => by positivity) _ ht
  intro q
  have hq := hβ q
  rw [tsum_fintype]
  change (∑ _ : β q, (q : ℝ)^(-(7:ℝ)/3)) ≤ _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ ≤ (q : ℝ) * (q : ℝ)^(-(7:ℝ)/3) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
    _ = _ := by
      by_cases hz : q = 0
      · simp [hz, Real.zero_rpow (show -(4:ℝ)/3 ≠ 0 by norm_num)]
      conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add (by positivity)]
      norm_num

private theorem roots_bound (f : ℕ → ℝ)
    (hf : Summable (fun z : Σ q : ℕ, Torsion q => f z.1)) :
    Summable (fun χ : GlobalFrequency => f (denominator χ)) := by
  let e : GlobalFrequency → Σ q : ℕ, Torsion q := fun χ =>
    ⟨denominator χ, χ.val 1, (mem_nthRootsFinset (denominator_pos χ) _).mpr
      (pow_orderOf_eq_one _)⟩
  have hi : Function.Injective e := fun _ _ he =>
    frequency_ext (congrArg (fun z : Σ q : ℕ, Torsion q => z.2.val) he)
  have h := hf.comp_injective hi
  exact h

theorem mixed_series :
    Summable (fun χ : GlobalFrequency => (denominator χ : ℝ)^(-(7:ℝ)/3)) := by
  have hr (q : ℕ) : Fintype.card (Torsion q) ≤ q := by
    rw [Fintype.card_coe, nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots q 1)
  exact roots_bound (fun q => (q : ℝ)^(-(7:ℝ)/3)) (mixed_sum Torsion hr)

def mixedBound (C : ℝ) (z : GlobalFrequency × ℝ) : ℝ :=
  C * ((denominator z.1 : ℝ)^(-(7:ℝ)/3) * (1 + ‖z.2‖)^(-(3:ℝ)/2))

theorem mixedBound_integrable (C : ℝ) :
    Integrable (mixedBound C) (Measure.count.prod volume) := by
  have h : Integrable (fun χ : GlobalFrequency => (denominator χ : ℝ)^(-(7:ℝ)/3))
      Measure.count := by
    apply integrable_count_iff.mpr
    exact mixed_series.congr fun i => (Real.norm_of_nonneg (by positivity)).symm
  have ht : Integrable (fun t : ℝ => (1 + ‖t‖)^(-(3:ℝ)/2)) volume := by
    rw [neg_div]
    exact integrable_one_add_norm (μ := (volume : Measure ℝ))
      (show (Module.finrank ℝ ℝ : ℝ) < 3 / 2 by norm_num)
  exact (h.mul_prod ht).const_mul C

theorem mixed_estimate {C x : ℝ} (hC : 0 < C) (hx : 0 ≤ x) (z : GlobalFrequency × ℝ)
    (ha : x ≤ Real.sqrt ((4 / (denominator z.1 : ℝ)) ^ 7))
    (hr : x ≤ C * (1 + ‖z.2‖)^(-(9:ℝ)/2)) :
    x ≤ mixedBound ((4^7 * C) ^ ((1:ℝ)/3)) z := by
  have hq : 0 < (denominator z.1 : ℝ) := Nat.cast_pos.mpr (denominator_pos _)
  have h2 := pow_le_pow_left₀ hx ha 2
  rw [Real.sq_sqrt (by positivity)] at h2
  have h3 := mul_le_mul h2 hr hx (by positivity)
  rw [← pow_succ] at h3
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by unfold mixedBound; positivity)
  refine h3.trans (le_of_eq ?_)
  unfold mixedBound
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast hq.le, ← Real.rpow_mul_natCast (by positivity)]
  norm_num [show (-(7:ℝ)/3) * 3 = -7 by norm_num,
    show (-(3:ℝ)/2) * 3 = -(9:ℝ)/2 by norm_num,
    Real.rpow_neg hq.le, Real.rpow_ofNat]
  ring

end FiniteBorsuk.RealTransfer.System
