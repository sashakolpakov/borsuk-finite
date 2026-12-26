module

public import FiniteBorsuk.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Growth of the conditional finite matrix lower bound

The input at stage t consists of a matrix family and the finite Gaussian
sample with its independence estimate. No asymptotic conclusion about
Borsuk numbers or inequalities between growth rates is assumed.
-/

@[expose] public section
noncomputable section

namespace FiniteBorsuk.MatrixModel

open Filter Real

def rows (q t : ℕ) := (q * (q + 1)) ^ t
def cols (q t : ℕ) := 8 * (q + 1) ^ (2 * t)
def rankBase (q : ℕ) := 4 * q ^ 2 - 2 * q
def dimBase (q : ℕ) := rankBase q * (q + 1) ^ 4
def svBase (q : ℕ) : ℝ := 2 * q * exp (-(1 / (8 * q)))
def svCount (q t : ℕ) := ⌊svBase q ^ t⌋₊
def growthBase (q : ℕ) : ℝ := svBase q * ((q : ℝ) + 1) ^ 2

theorem svCount_eq (q t : ℕ) : svCount q t =
    ⌊(2 * (q : ℝ)) ^ t * exp (-(t : ℝ) / (8 * q))⌋₊ := by
  rw [svCount, svBase, mul_pow, ← exp_nat_mul]
  congr 2
  ring_nf

theorem dim_eq (q t : ℕ) :
    rankBase q ^ t * cols q t ^ 2 = dimBase q ^ t * 64 := by
  rw [cols, dimBase, mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 2 * t * 2 = 4 * t by ring]
  ring

theorem rankBase_gt {q : ℕ} (hq : 1 ≤ q) : 1 < rankBase q := by
  unfold rankBase
  have h : q ≤ q ^ 2 := by nlinarith
  omega

theorem dimBase_gt {q : ℕ} (hq : 1 ≤ q) : 1 < dimBase q := by
  exact (rankBase_gt hq).trans_le (Nat.le_mul_of_pos_right _ (by positivity))

/-- The determinant bound uses r singular values. Its exponential base
exceeds the square root of the rank base before multiplying by ℓ. -/
theorem svBase_sq_gt {q : ℕ} (hq : 1 ≤ q) : (rankBase q : ℝ) < svBase q ^ 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsub : 2 * q ≤ 4 * q ^ 2 := by nlinarith
  rw [rankBase, Nat.cast_sub hsub, svBase, mul_pow, sq (exp _), ← exp_add]
  push_cast
  let x := -(1 / (8 * (q : ℝ)))
  calc
    _ < (2 * (q : ℝ)) ^ 2 * (x + x + 1) := by
      have : (2 * (q : ℝ)) ^ 2 * (x + x + 1) = 4 * (q : ℝ) ^ 2 - q := by
        dsimp [x]
        field_simp
        ring
      rw [this]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (sq_nonneg _)

theorem svBase_gt {q : ℕ} (hq : 1 ≤ q) : 1 < svBase q := by
  have hp : 0 < svBase q := by unfold svBase; positivity
  have hd : (1 : ℝ) < rankBase q := by exact_mod_cast rankBase_gt hq
  nlinarith [svBase_sq_gt hq]

theorem growth_gap {q : ℕ} (hq : 1 ≤ q) : √(dimBase q : ℝ) < growthBase q := by
  have hv := svBase_gt hq
  have hp : 0 < growthBase q := by unfold growthBase; positivity
  rw [Real.sqrt_lt' hp, growthBase, mul_pow, ← pow_mul, dimBase]
  push_cast
  exact mul_lt_mul_of_pos_right (svBase_sq_gt hq) (by positivity)

theorem floor_loss {q t : ℕ} (hq : 1 ≤ q) :
    4 * growthBase q ^ t ≤ (svCount q t : ℝ) * cols q t := by
  have h := Nat.lt_floor_add_one (svBase q ^ t)
  have hpos : 1 ≤ (⌊svBase q ^ t⌋₊ : ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff _).mpr (one_le_pow₀ (svBase_gt hq).le)
  have hb : 4 * svBase q ^ t ≤ (⌊svBase q ^ t⌋₊ : ℝ) * 8 := by linarith
  rw [growthBase, mul_pow, svCount, cols, pow_mul]
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

private theorem eventual_comparison {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (C : ℝ) : ∀ᶠ t : ℕ in atTop, C * a ^ t < c * b ^ t := by
  have h := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha).mpr hab)
  filter_upwards [h.eventually (eventually_gt_atTop (C / c))] with t ht
  change C / c < (b / a) ^ t at ht
  rw [div_pow, div_lt_div_iff₀ hc (pow_pos ha _), mul_comm _ c] at ht
  exact ht

/-- The margin in the bases absorbs both rounding and the gap to the next dimension. -/
theorem exponent {q : ℕ} (hq : 1 ≤ q) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
      ((dimBase q : ℝ) ^ (t + 1) * 64) ^ (1 / 2 + δ) <
        c * ((svCount q t : ℝ) * cols q t) := by
  let H := (dimBase q : ℝ)
  have hH : 1 < H := by unfold H; exact_mod_cast dimBase_gt hq
  have hHp : 0 < H := zero_lt_one.trans hH
  have h := growth_gap hq
  have hG := (Real.sqrt_nonneg _).trans_lt h
  rw [Real.sqrt_eq_rpow] at h
  obtain ⟨a, ha, ha'⟩ := exists_between ((Real.lt_logb_iff_rpow_lt hH hG).mpr h)
  have hbase := (Real.lt_logb_iff_rpow_lt hH hG).mp ha'
  refine ⟨a - 1 / 2, by linarith, ?_⟩
  rw [add_sub_cancel]
  filter_upwards [eventual_comparison (Real.rpow_pos_of_pos hHp a) hbase
    (show 0 < c * 4 by positivity) ((H * 64) ^ a)] with t ht
  calc
    _ = (H * 64) ^ a * (H ^ a) ^ t := by
      change (H ^ (t + 1) * 64) ^ a = _
      rw [show H ^ (t + 1) * 64 = (H * 64) * H ^ t by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hHp.le,
        mul_comm (t : ℝ), Real.rpow_mul_natCast hHp.le]
    _ < _ := ht
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (floor_loss hq) hc.le

def gaussian {k ℓ : ℕ} (X : Mat k ℓ) : ℝ := exp (-(pairing 1 X X) / 2)

/-- The inputs from the matrix construction, the Gaussian estimate and
weighted transfer at a fixed stage. The factor 2 allows K to have only
half the Gaussian mass. The final conclusion needs no rationality assumption. -/
def Stage (q t : ℕ) (c : ℝ) : Prop :=
  ∃ J : ℕ, ∃ A : Fin J → Mat (rows q t) (rows q t),
    (kernelMatrix A).PosSemidef ∧
    (1 : Mat (rows q t) (rows q t)) ∈ Submodule.span ℝ (Set.range A) ∧
    (kernelMatrix A).rank ≤ rankBase q ^ t ∧
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ X : Fin n → Mat (rows q t) (cols q t),
      (∀ i, X i ≠ 0) ∧
      ∀ s : Finset (Fin n), Independent A X s →
        ∑ i ∈ s, gaussian (X i) ≤
          (2 * exp (-(c * ((svCount q t : ℝ) * cols q t))) + ε) * ∑ i, gaussian (X i)

private theorem gap_of_exp {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y / 2) :
    ∃ ε : ℝ, 0 < ε ∧ (⌊exp x⌋₊ : ℝ) * (2 * exp (-y) + ε) < 1 := by
  have htwo : 2 ≤ exp x := by linarith [Real.add_one_le_exp x]
  let m := ⌊exp x⌋₊
  have hm : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m from Nat.floor_pos.mpr (by linarith))
  have hgap : (m : ℝ) * (2 * exp (-y)) < 1 := by
    calc
      _ ≤ exp x * (exp x * exp (-y)) :=
        mul_le_mul (Nat.floor_le (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le) (by positivity) (by positivity)
      _ < 1 := by rw [← exp_add, ← exp_add, Real.exp_lt_one_iff]; linarith
  have h' := (lt_div_iff₀' hm).mpr hgap
  obtain ⟨b, hb, hb'⟩ := exists_between h'
  refine ⟨b - 2 * exp (-y), sub_pos.mpr hb, ?_⟩
  rw [add_sub_cancel]
  exact (lt_div_iff₀' hm).mp hb'

theorem stage_lower_bound {q t d : ℕ} {c x : ℝ} (hs : Stage q t c)
    (hd : dimBase q ^ t * 64 ≤ d) (hx : 1 ≤ x)
    (hgap : x < c / 2 * ((svCount q t : ℝ) * cols q t)) :
    NeedsMore d ⌊exp x⌋₊ := by
  obtain ⟨J, A, hM, hI, hr, hf⟩ := hs
  rw [div_mul_eq_mul_div] at hgap
  obtain ⟨ε, hε, hε'⟩ := gap_of_exp hx hgap
  obtain ⟨n, hn, X, hX, hind⟩ := hf ε hε
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htotal : 0 < ∑ i, gaussian (X i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  refine reduction hM hI ?_ hX htotal hind ?_ hε'
  · exact (Nat.mul_le_mul_right _ hr).trans ((dim_eq q t).trans_le hd)
  · exact Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr (by linarith))

/-- For every sufficiently large d a finite set in real d-space needs
strictly more than floor(exp(d^(1/2+δ))) pieces of smaller diameter.
The hypothesis is the finite weighted sample estimate for the stated
Korsky parameters, at all sufficiently large stages. -/
theorem asymptotic {q : ℕ} (hq : 1 ≤ q) {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ t : ℕ in atTop, Stage q t c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℕ in atTop,
      NeedsMore d ⌊exp ((d : ℝ) ^ (1 / 2 + δ))⌋₊ := by
  obtain ⟨δ, hδ, hcomp⟩ := exponent hq (half_pos hc)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hs.and hcomp)
  have hH := dimBase_gt hq
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (dimBase q ^ T * 64)] with d hd
  have hT' : dimBase q ^ T ≤ d / 64 := (Nat.le_div_iff_mul_le (by decide)).mpr hd
  have hdiv := (one_le_pow₀ hH.le).trans hT'
  obtain ⟨t, hle, hlt⟩ := exists_nat_pow_near hdiv hH
  have ht : T ≤ t := by
    have := (pow_lt_pow_iff_right₀ hH).mp (hT'.trans_lt hlt)
    omega
  have hhigh : (d : ℝ) < (dimBase q : ℝ) ^ (t + 1) * 64 := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide)).mp hlt
  have hl : 1 ≤ d := by omega
  have ha : 0 < (1 / 2 : ℝ) + δ := by positivity
  obtain ⟨hstage, hbound⟩ := hT t ht
  apply stage_lower_bound hstage ((Nat.le_div_iff_mul_le (by decide)).mp hle)
  · exact Real.one_le_rpow (by exact_mod_cast hl) ha.le
  · exact (Real.rpow_lt_rpow (by positivity) hhigh ha).trans hbound

end FiniteBorsuk.MatrixModel
