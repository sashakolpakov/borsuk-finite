module

public import FiniteBorsuk.HeightMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Boundary losses for the annulus in Section 7.1. -/

@[expose] public noncomputable section
open MeasureTheory Set Real Metric
namespace FiniteBorsuk.Height

theorem unit_ball_bounds :
    volume.real (ball (0 : Space) 1) ∈ Icc (31/10 : ℝ) (7/2) := by
  have hd : Module.finrank ℝ Space = 9 := by simp [Space]
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 4) hd, hd,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one]
  rw [show Nat.doubleFactorial 9 = 945 by decide, ENNReal.toReal_ofReal (by positivity)]
  have lo := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 4
  have hi := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 4
  constructor <;> norm_num <;> linarith only [lo,hi]

theorem V_bounds : V ∈ Icc (3:ℝ) (7/2) := by
  rw [shell_volume]
  obtain ⟨lo,hi⟩ := unit_ball_bounds
  constructor <;> linarith

def band (t h : ℝ) : Set Space := closedBall 0 (t+h) \ ball 0 (t-h)
def boundary (h : ℝ) := band (1/2) h ∪ band 1 h

theorem band_iff {t h : ℝ} {x : Space} :
    x ∈ band t h ↔ t-h ≤ ‖x‖ ∧ ‖x‖ ≤ t+h := by
  simp [band,mem_closedBall,mem_ball,and_comm]

theorem compact_band (t h : ℝ) : IsCompact (band t h) :=
  (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl

theorem compact_boundary (h : ℝ) : IsCompact (boundary h) :=
  (compact_band _ h).union (compact_band _ h)

private theorem powers {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (h : a ≤ 101/100) (n : ℕ) :
    a^n - b^n ≤ n * (101/100)^n * (a-b) := by
  have pos : (0:ℝ) ≤ 101/100 := by norm_num
  have d := sub_nonneg.mpr ha
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := mul_le_mul_of_nonneg_left ih hb
    have ht := mul_le_mul_of_nonneg_right (ha.trans h)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg pos n)) d)
    have hk := mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (hb.trans ha) h n).trans
        (pow_le_pow_right₀ (show (1:ℝ) ≤ 101/100 by norm_num) (Nat.le_succ n))) d
    rw [Nat.cast_succ]
    simp only [pow_succ] at hk ⊢
    linarith only [hi,ht,hk]

theorem band_volume {t h : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1)
    (hh : h ∈ Icc (0:ℝ) (1/100)) : volume.real (band t h) ≤ 250*h := by
  have h1 : 0 ≤ t-h := by linarith [ht.1,hh.2]
  have h2 : t-h ≤ t+h := by linarith [hh.1]
  have h3 : t+h ≤ 101/100 := by linarith [ht.2,hh.2]
  have sub : ball (0 : Space) (t-h) ⊆ closedBall 0 (t+h) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall h2)
  rw [band,measureReal_sdiff sub isOpen_ball.measurableSet
      (isCompact_closedBall _ _).measure_ne_top,
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0 : Space) (t-h),
    ball_volume _ (h1.trans h2),ball_volume _ h1,← sub_mul]
  have hp : (t+h)^9 - (t-h)^9 ≤ 20*h := by
    have hpow := powers h1 h2 h3 9
    norm_num at hpow
    linarith [hh.1]
  refine (mul_le_mul hp unit_ball_bounds.2 measureReal_nonneg
    (mul_nonneg (by norm_num) hh.1)).trans ?_
  linarith [hh.1]

theorem boundary_volume {h : ℝ} (hh : h ∈ Icc (0:ℝ) (1/100)) :
    volume.real (boundary h) ≤ 500*h := by
  refine (measureReal_union_le _ _).trans ?_
  have a := band_volume (t := 1/2) (by constructor <;> norm_num) hh
  have b := band_volume (t := 1) (by constructor <;> norm_num) hh
  linarith

theorem expanded_volume {h : ℝ} (hh : h ∈ Icc (0:ℝ) (1/100)) :
    volume.real (shell ∪ boundary h) ≤ V + 500*h :=
  (measureReal_union_le _ _).trans (add_le_add le_rfl (boundary_volume hh))

end FiniteBorsuk.Height
