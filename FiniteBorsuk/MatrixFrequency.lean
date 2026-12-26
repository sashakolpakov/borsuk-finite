module

public import FiniteBorsuk.MatrixSlices
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Frequency bounds for the transfer with several equations

At the first limit the rational denominators can be chosen independently.
We spread the decay of the largest height over the coordinates. At the
second limit the finite Fourier estimate depends on a common denominator.
Encoding frequencies by their numerators modulo this denominator gives
the different threshold needed there.
-/

@[expose] public noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace FiniteBorsuk.MatrixModel

abbrev Coordinate := {r : ℚ // 0 ≤ r ∧ r < 1}

variable {d : ℕ}

def commonDen (θ : Frequency d) : ℕ := univ.lcm fun i => (θ i).val.den

theorem den_dvd_common (θ : Frequency d) (i : Fin d) : (θ i).val.den ∣ commonDen θ :=
  dvd_lcm (mem_univ i)

theorem commonDen_pos (θ : Frequency d) : 0 < commonDen θ :=
  Nat.pos_of_ne_zero <| lcm_ne_zero_iff.mpr fun i _ => (θ i).val.den_ne_zero

theorem mem_cutoff_iff (j : ℕ) (z : Spectrum d) :
    z ∈ cutoff d j ↔ commonDen z.1 ∣ j.factorial := by
  simp [cutoff, commonDen, Finset.lcm_dvd_iff]

/-- Recover an actual residue from an arbitrary multiple of the denominator. -/
theorem exists_digit (r : Coordinate) {q : ℕ} (hq : r.val.den ∣ q) (hp : 0 < q) :
    ∃ a : Fin q, r.val * q = (a.val : ℚ) := by
  obtain ⟨m, hm⟩ := hq
  have h : r.val * (q : ℚ) = ((r.val.num.natAbs * m : ℕ) : ℚ) := by
    rw [hm, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Nat.cast_mul,
      Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr r.prop.1)]
  have ha : r.val.num.natAbs * m < q := by
    have ht : r.val * (q : ℚ) < q := mul_lt_of_lt_one_left (by positivity) r.prop.2
    rw [h] at ht
    exact_mod_cast ht
  exact ⟨⟨_, ha⟩, h⟩

def digits (θ : Frequency d) (i : Fin d) : Fin (commonDen θ) :=
  (exists_digit (θ i) (den_dvd_common θ i) (commonDen_pos θ)).choose

theorem digits_spec (θ : Frequency d) (i : Fin d) :
    (θ i).val * (commonDen θ : ℚ) = (digits θ i).val :=
  (exists_digit (θ i) (den_dvd_common θ i) (commonDen_pos θ)).choose_spec

private def encode (θ : Frequency d) : Σ q : ℕ, Fin d → Fin q :=
  ⟨commonDen θ, digits θ⟩

private lemma encode_injective : Function.Injective (encode (d := d)) := by
  intro θ φ he
  have hq : commonDen θ = commonDen φ := congrArg Sigma.fst he
  funext i
  have ha : (digits θ i).val = (digits φ i).val :=
    congrArg (fun z : Σ q : ℕ, Fin d → Fin q => (z.2 i).val) he
  apply Subtype.ext
  have hp := commonDen_pos φ
  apply mul_right_cancel₀ (show (commonDen φ : ℚ) ≠ 0 by positivity)
  rw [digits_spec φ]
  conv_lhs => rw [← hq, digits_spec θ]
  exact congrArg Nat.cast ha

private theorem digit_series (d : ℕ) {s : ℝ} (hs : d + 1 < s) :
    Summable (fun z : Σ q : ℕ, Fin d → Fin q => (z.1 : ℝ) ^ (-s)) := by
  refine (summable_sigma_of_nonneg (fun z => by positivity)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  have h : Summable (fun q : ℕ => (q : ℝ) ^ ((d : ℝ) + -s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply h.congr
  intro q
  rw [tsum_fintype]
  change _ = ∑ _ : Fin d → Fin q, (q : ℝ) ^ (-s)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  by_cases hq : q = 0
  · have hs' : s ≠ 0 := by linarith [(Nat.cast_nonneg (α := ℝ) d)]
    have hd : (d : ℝ) + -s ≠ 0 := by linarith
    simp [hq, Real.zero_rpow hd, Real.zero_rpow (neg_ne_zero.mpr hs')]
  rw [Real.rpow_add (by positivity), Real.rpow_natCast]

theorem summable_commonDen {s : ℝ} (hs : d + 1 < s) :
    Summable (fun θ : Frequency d => (commonDen θ : ℝ) ^ (-s)) := by
  have hu := (digit_series d hs).comp_injective (encode_injective (d := d))
  exact hu.congr fun _ => rfl

def secondBound (C a b : ℝ) (z : Spectrum d) : ℝ :=
  C * ((commonDen z.1 : ℝ) ^ (-b) * (1 + ‖z.2‖) ^ (-a))

theorem secondBound_integrable (C : ℝ) {a b : ℝ} (ha : d < a) (hb : d + 1 < b) :
    Integrable (secondBound (d := d) C a b) (spectral d) := by
  have hf : Integrable (fun θ : Frequency d => (commonDen θ : ℝ) ^ (-b)) Measure.count :=
    integrable_count_iff.mpr <| (summable_commonDen hb).congr fun θ =>
      (Real.norm_of_nonneg (by positivity)).symm
  have hr : (Module.finrank ℝ (Fin d → ℝ) : ℝ) < a := by simpa
  exact (hf.mul_prod (integrable_one_add_norm (μ := volume) hr)).const_mul C


theorem summable_coordinate {s : ℝ} (hs : 2 < s) :
    Summable (fun θ : Coordinate => (θ.val.den : ℝ) ^ (-s)) := by
  let f : Coordinate → Frequency 1 := fun θ _ => θ
  have hf : Function.Injective f := fun θ φ h => congrFun h 0
  have h : ((1 : ℕ) : ℝ) + 1 < s := by norm_num; linarith
  have hu := (summable_commonDen h).comp_injective hf
  refine hu.congr fun θ => ?_
  simp [f, commonDen]

/-- The product bound is allowed to depend on the fixed congruence cylinder. -/
def firstBound (C s : ℝ) (z : Spectrum d) : ℝ :=
  C * ((∏ i, ((z.1 i).val.den : ℝ) ^ (-s)) * ∏ i, (1 + ‖z.2 i‖) ^ (-s))

theorem firstBound_integrable (d : ℕ) (C : ℝ) {s : ℝ} (hs : 2 < s) :
    Integrable (firstBound (d := d) C s) (spectral d) := by
  have hq : Integrable (fun r : Coordinate => (r.val.den : ℝ) ^ (-s)) Measure.count :=
    integrable_count_iff.mpr <| (summable_coordinate hs).congr fun r =>
      (Real.norm_of_nonneg (by positivity)).symm
  have hπ : (Measure.count : Measure (Frequency d)) =
      Measure.pi (fun _ : Fin d => (Measure.count : Measure Coordinate)) := by
    refine Measure.ext_of_singleton fun a => ?_
    simp [Measure.pi_singleton]
  have ht := integrable_one_add_norm (μ := (volume : Measure ℝ))
    (show (Module.finrank ℝ ℝ : ℝ) < s by norm_num; linarith)
  rw [spectral, hπ]
  have h1 := Integrable.fintype_prod_dep (fun _ : Fin d => hq)
  have h2 := Integrable.fintype_prod_dep (fun _ : Fin d => ht)
  exact (h1.mul_prod h2).const_mul C


/-- Replace the actual first-limit estimate by the product majorant.
This also handles non-even ℓ, without rounding a power down. -/
theorem le_firstBound (z : Spectrum d) {v C M s : ℝ}
    (hc : 0 ≤ C) (hs : 0 < s) (hm : 0 < M)
    (hh : ∀ i, ((z.1 i).val.den : ℝ) * (1 + ‖z.2 i‖) ≤ M)
    (hb : v ≤ C * M ^ (-(s * d))) : v ≤ firstBound C s z := by
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [← neg_mul, Real.rpow_mul_natCast hm.le, ← prod_mul_distrib]
  have he : (M ^ (-s)) ^ d = ∏ _i : Fin d, M ^ (-s) := by simp
  rw [he]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  have hp := (z.1 i).val.den_pos
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (hh i) (by linarith)

theorem firstBound_half_integrable {ℓ : ℕ} (C : ℝ) (hℓ : 4 * d < ℓ) (hd : 0 < d) :
    Integrable (firstBound (d := d) C ((ℓ : ℝ) / 2 / d)) (spectral d) := by
  refine firstBound_integrable d C ((lt_div_iff₀ (by positivity)).mpr ?_)
  have h : 4 * (d : ℝ) < ℓ := by exact_mod_cast hℓ
  linarith


/-- The squared height bound from the matrix pivot estimate supplies exactly
the majorant needed for the first dominated convergence argument. -/
theorem firstBound_of_sq {ℓ : ℕ} (hd : 0 < d) (hℓ : 4 * d < ℓ) (z : Spectrum d)
    {v C M : ℝ} (hm : 0 < M)
    (hh : ∀ i, ((z.1 i).val.den : ℝ) * (1 + ‖z.2 i‖) ≤ M)
    (hb : M ^ ℓ * v ^ 2 ≤ C) :
    v ≤ firstBound (Real.sqrt C) ((ℓ : ℝ) / 2 / d) z := by
  have hl : 0 < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  apply le_firstBound z (Real.sqrt_nonneg C) (by positivity) hm hh
  rw [div_mul_cancel₀ _ (by positivity), Real.rpow_neg hm.le, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hm.le, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
    Real.rpow_natCast, mul_comm]
  exact hb

end FiniteBorsuk.MatrixModel
