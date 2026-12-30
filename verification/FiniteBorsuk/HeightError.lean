import FiniteBorsuk.HeightEligible
import PointCount.Cells

/-! The normalized error of omitting ineligible centers in Section 7.1. -/
noncomputable section
open Set MeasureTheory PointCount PointCount.Scales Truncation
namespace FiniteBorsuk.Height

theorem r_pos (i : ℕ) : (0 : ℝ) < r i := inv_pos.mpr (Nat.cast_pos.mpr (invR_pos i))
theorem s_pos (i : ℕ) : (0 : ℝ) < s i := inv_pos.mpr (Nat.cast_pos.mpr (invS_pos i))

theorem r_bound (i : ℕ) : (r i : ℝ) ≤ 1/100000 := by
  induction i with
  | zero => exact r_initial.le
  | succ i ih => linarith only [ih,ratio (R := ℝ) i]

theorem s_small (i : ℕ) : 2 * (s i : ℝ) ≤ r i := by
  have d1 : (d i : ℝ) ≤ 1 := by
    unfold d
    rw [inv_le_one₀ (by positivity)]
    exact_mod_cast Nat.one_le_pow i 3 (by decide)
  rw [s_step]
  have h := mul_le_mul_of_nonneg_right d1 (r_pos i).le
  linarith only [r_pos i,h]

def lossRegion (i : ℕ) := boundary (7 * r i) ∪ strips (invR i) (s i)

theorem region_bound (i : ℕ) :
    volume.real (lossRegion i) / V ≤
      (3500/3) * r i + (18/10000) * d i * (1+(3500/3) * r i) := by
  have hr := r_pos i
  have small : 7 * (r i : ℝ) ≤ 1/100 := by linarith only [r_bound i]
  have hs : volume.real (strips (invR i) (s i)) ≤
      (18 * s i / r i) * (V + 500*(7*r i)) :=
    strips_volume (invR_pos i) small (s_pos i) (s_small i)
  have he : 18 * (s i : ℝ) / r i = 18/10000 * d i := by
    rw [s_step,div_eq_iff hr.ne']
    ring
  rw [he] at hs
  have hb := boundary_volume (h := 7*r i) ⟨by positivity,small⟩
  have t := (measureReal_union_le (μ := (volume : Measure Space))
    (boundary (7 * r i)) (strips (invR i) (s i))).trans (add_le_add hb hs)
  have per : 500 * (7 * (r i : ℝ)) ≤ (3500/3) * r i * V := by
    linarith only [mul_le_mul_of_nonneg_left V_bounds.1 hr.le]
  have mul := mul_le_mul_of_nonneg_left (add_le_add (le_refl V) per)
    (show 0 ≤ (18/10000 : ℝ) * d i by unfold d; positivity)
  rw [div_le_iff₀ V_pos]
  exact (t.trans (add_le_add per mul)).trans_eq (by ring)

theorem omitted_volume (i : ℕ) :
    (c (i+1) : ℝ) * (volume.real (lossRegion i) / V) ≤ Cells.missed i := by
  have lo : (1:ℝ) / 1000000 ≤ c (i+1) := floor_bound _
  exact mul_le_mul_of_nonneg_left (region_bound i) ((by norm_num : (0:ℝ) ≤ 1/1000000).trans lo)

theorem initial_volume :
    (c 0 : ℝ) * (volume.real (shell ∪ boundary (7 * r 0)) / V) ≤ c 0 * (1 + 35/3000) := by
  have lo : (1:ℝ) / 1000000 ≤ c 0 := floor_bound _
  apply mul_le_mul_of_nonneg_left _ ((by norm_num : (0:ℝ) ≤ 1/1000000).trans lo)
  rw [r_initial,div_le_iff₀ V_pos]
  refine (expanded_volume (by constructor <;> norm_num)).trans ?_
  linarith only [V_bounds.1]

end FiniteBorsuk.Height
