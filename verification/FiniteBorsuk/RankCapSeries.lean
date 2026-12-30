module

public import FiniteBorsuk.RankCapProfile
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A finite expansion of the radial Jacobian

For the rigidity argument one only needs each finite initial segment
of the expansion at zero. Clipping the denominator outside a fixed
neighbourhood gives continuous remainders on the entire real line.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace FiniteBorsuk.RankCap.Series

def coeff (q j : ℕ) : ℝ := (Nat.choose (q+j) j : ℝ)

theorem coeff_pos (q j : ℕ) : 0 < coeff q j := by
  unfold coeff
  exact_mod_cast Nat.choose_pos (Nat.le_add_left j q)

theorem coeff_step (q j : ℕ) :
    ((q:ℝ) + j + 1) * coeff q j = coeff q (j+1) * (j+1:ℝ) := by
  unfold coeff
  rw [← Nat.add_assoc]
  exact_mod_cast Nat.add_one_mul_choose_eq (q+j) j

private theorem pascal (q j : ℕ) :
    coeff (q+1) (j+1) = coeff (q+1) j + coeff q (j+1) := by
  unfold coeff
  rw [← Nat.add_assoc, Nat.choose_succ_succ, show q+1+j = q+(j+1) by omega]
  push_cast
  ring

/-- Remainder after factoring out the j-th power. -/
def rem : ℕ → ℕ → ℝ → ℝ
| 0, _, t => 1 / max (1-t) (1/2)
| q+1, j, t => (coeff (q+1) j + t * rem q (j+1) t) / max (1-t) (1/2)

@[fun_prop] theorem continuous_rem (q j : ℕ) : Continuous (rem q j) := by
  have h (t : ℝ) : max (1-t) (1/2) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_right _ _)).ne'
  induction q generalizing j with
  | zero => exact continuous_const.div (by fun_prop) h
  | succ q ih =>
    change Continuous (fun t => (coeff (q+1) j + t * rem q (j+1) t) / max (1-t) (1/2))
    exact (continuous_const.add (continuous_id.mul (ih _))).div (by fun_prop) h

theorem rec_rem (q j : ℕ) {t : ℝ} (ht : t ≤ 1/2) :
    rem q j t = coeff q j + t * rem q (j+1) t := by
  have h : 1-t ≠ 0 := by linarith
  have hm : max (1-t) (1/2) = 1-t := max_eq_left (by linarith)
  induction q generalizing j with
  | zero =>
    simp only [rem, hm, coeff, zero_add, Nat.choose_self, Nat.cast_one]
    field_simp
    ring
  | succ q ih =>
    change (coeff (q+1) j + t * rem q (j+1) t) / max (1-t) (1/2) =
      coeff (q+1) j + t * ((coeff (q+1) (j+1) + t * rem q (j+1+1) t) / max (1-t) (1/2))
    rw [hm,ih (j+1),pascal]
    field_simp
    ring

@[simp] theorem rem_zero (q j : ℕ) : rem q j 0 = coeff q j := by
  simpa using rec_rem q j (show (0:ℝ) ≤ 1/2 by norm_num)

theorem jac (q : ℕ) {t : ℝ} (ht : t ≤ 1/2) : rem q 0 t = 1 / (1-t)^(q+1) := by
  have hm : max (1-t) (1/2) = 1-t := max_eq_left (by linarith)
  induction q with
  | zero => rw [rem,hm,pow_one]
  | succ q ih =>
    have h : coeff (q+1) 0 = coeff q 0 := by simp [coeff]
    rw [rem,h,hm,← rec_rem _ _ ht,ih,pow_succ _ (q+1),div_mul_eq_div_div]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {z : X → ℝ}

def tail (μ : Measure X) (z : X → ℝ) (q j : ℕ) (t : ℝ) : ℝ :=
  ∫ x, (z x)^j * rem q j (t*z x) ∂μ

variable (μ : Measure X) [IsFiniteMeasure μ] (hz : Continuous z)
    (hb : ∀ x, |z x| ≤ 1)

@[simp] theorem tail_zero (q j : ℕ) :
    tail μ z q j 0 = coeff q j * (∫ x, z x ^ j ∂μ) := by
  simp only [tail, zero_mul, rem_zero,integral_mul_const]
  rw [mul_comm]

include hz in
theorem continuous_tail (q j : ℕ) : Continuous (tail μ z q j) := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (μ:=μ) (f:=fun t x => z x^j * rem q j (t*z x))
    isCompact_univ (by unfold Function.uncurry; fun_prop) (by simp)

include hz hb in
theorem rec_tail (q j : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ),
    tail μ z q j t = coeff q j * (∫ x, z x ^ j ∂μ) + t * tail μ z q (j+1) t := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2)] with t ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
  have hs (x : X) : t*z x ≤ 1/2 := calc
    _ ≤ |t*z x| := le_abs_self _
    _ ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hb x)
    _ ≤ _ := ht.le
  unfold tail
  rw [← integral_const_mul,← integral_const_mul,← integral_add]
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [rec_rem _ _ (hs x),pow_succ]; ring
  · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

end FiniteBorsuk.RankCap.Series

namespace FiniteBorsuk.RankCap.Series

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {z : X → ℝ}
    (μ : Measure X) [IsFiniteMeasure μ] (hz : Continuous z)
    (hb : ∀ x, |z x| ≤ 1)

include hz hb in
theorem tail_deriv (q j : ℕ) :
    HasDerivAt (tail μ z q j) (coeff q (j+1) * ∫ x, z x ^ (j+1) ∂μ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht := (continuous_tail μ hz q (j+1)).continuousAt (x:=(0:ℝ))
  rw [ContinuousAt,tail_zero] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (rec_tail μ hz hb q j)] with t hn h
  have ht0 : t ≠ 0 := hn
  rw [zero_add,h,tail_zero,add_sub_cancel_left,smul_eq_mul,inv_mul_cancel_left₀ ht0]

def imbalance (A : Set X) (q j : ℕ) (z : X → ℝ) (t : ℝ) : ℝ :=
  (tail (μ.restrict A) z q j t - μ.real A * tail μ z q j t) / tail μ z q 0 t

def gap (A : Set X) (j : ℕ) (z : X → ℝ) :=
  (∫ x in A, z x ^ j ∂μ) - μ.real A * ∫ x, z x ^ j ∂μ

variable [IsProbabilityMeasure μ]

@[simp] theorem den : ∀ q : ℕ, tail μ z q 0 0 = 1 := by
  intro q
  simp [coeff]

@[simp] theorem imbalance_zero (A : Set X) (q j : ℕ) :
    imbalance μ A q j z 0 = coeff q j * gap μ A j z := by
  unfold imbalance gap
  rw [den,tail_zero,tail_zero]; ring

include hz hb in
theorem imbalance_deriv (A : Set X) (q j : ℕ) :
    HasDerivAt (imbalance μ A q j z)
      (coeff q (j+1) * gap μ A (j+1) z -
        coeff q j * gap μ A j z * (coeff q 1 * ∫ x, z x ∂μ)) 0 := by
  have h := ((tail_deriv (μ.restrict A) hz hb q j).sub
    ((tail_deriv μ hz hb q j).const_mul (μ.real A))).div
    (tail_deriv μ hz hb q 0) (by rw [den]; norm_num)
  rw [den] at h
  simp only [Pi.sub_apply,tail_zero,Nat.zero_add,pow_one] at h
  convert! h using 1
  unfold gap
  ring

include hz hb in
theorem expansion (A : Set X) (q j : ℕ) (h : ∀ i < j, gap μ A i z = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), tail (μ.restrict A) z q 0 t / tail μ z q 0 t =
      μ.real A + t^j * imbalance μ A q j z t := by
  induction j with
  | zero =>
    have hd := (continuous_tail μ hz q 0).continuousAt (x:=(0:ℝ))
    filter_upwards [hd.eventually_ne (by rw [den]; norm_num : tail μ z q 0 0 ≠ 0)] with t ht
    unfold imbalance
    rw [pow_zero]; field_simp; ring
  | succ j ih =>
    filter_upwards [ih (fun i hi => h i (by omega)),rec_tail (μ.restrict A) hz hb q j,
      rec_tail μ hz hb q j] with t ht hA ht'
    have h₀ := sub_eq_zero.mp (h j (by omega))
    rw [ht,pow_succ]
    unfold imbalance
    rw [hA,ht',h₀]; ring

end FiniteBorsuk.RankCap.Series
