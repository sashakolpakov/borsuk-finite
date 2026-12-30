import FiniteBorsuk.HeightBalance
import FiniteBorsuk.HeightTips

/-! The part of the first marginal below the cutoff lies in the polar tips. -/

noncomputable section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
namespace FiniteBorsuk.Height

def floorDensity (s : ℝ) := 5 / 1000 * s^8

theorem floor_pos {s : ℝ} (hs : 0 < s) : 0 < floorDensity s := by
  unfold floorDensity
  positivity

variable {s : ℝ} {x y z : Space}

theorem slice_large (hs : 0 < s) (sz : z ∈ shell) (h : |offset y s z| ≤ 9/10) :
    floorDensity s ≤ slice y s z := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at ht
  have hlo : 19/100 ≤ max (1-(offset y s z)^2) 0 :=
    le_max_of_le_left (by linarith only [ht])
  have h₁ : 4*s^8 ≤ omega8*s^8/‖z‖ := by
    have hn : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) sz.1
    rw [le_div_iff₀ hn]
    exact (mul_le_of_le_one_right (by positivity) sz.2).trans
      (mul_le_mul_of_nonneg_right omega8_bounds.1 (by positivity))
  apply le_trans _ (mul_le_mul h₁ (pow_le_pow_left₀ (by norm_num) hlo 4)
    (by positivity) (by exact (show 0 ≤ 4*s^8 by positivity).trans h₁))
  rw [floorDensity,mul_right_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

def axis (y : Space) := ‖y‖⁻¹ • y

theorem unit_axis (hy : 0 < ‖y‖) : ‖axis y‖ = 1 := by
  rw [axis,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy),inv_mul_cancel₀ hy.ne']

theorem in_tips (hs : 0 < s) (tiny : s ≤ 1/10^9) (hy : 0 < ‖y‖)
    (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0) (hz : z ∈ ball x s) (sz : z ∈ shell)
    (small : slice y s z < floorDensity s) :
    z ∈ tip x (axis y) s ∪ tip x (-axis y) s := by
  have d := (abs_le.mp ((abs_norm_sub_norm_le z x).trans (mem_ball.mp hz).le)).1
  have p : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) sz.1
  have a : 9/10 < |offset y s z| := lt_of_not_ge fun h => small.not_ge (slice_large hs sz h)
  rw [offset,abs_div,abs_of_pos (mul_pos hs p),lt_div_iff₀ (mul_pos hs p)] at a
  have b : (899/1000) * ‖y‖ ≤ 9/10 * ‖z‖ := by linarith only [d,sz.1,hne,tiny]
  have c : (899/1000) * s < |⟪z-x,axis y⟫| := by
    rw [axis,real_inner_smul_right,inner_sub_left,ho,sub_zero,real_inner_comm y z,
      abs_mul,abs_of_pos (inv_pos.mpr hy),← div_eq_inv_mul,lt_div_iff₀ hy]
    linarith only [a,mul_le_mul_of_nonneg_left b hs.le]
  rcases lt_abs.mp c with l | r
  · exact Or.inl ⟨hz,l⟩
  · refine Or.inr ⟨hz,?_⟩
    change (899/1000) * s < ⟪z-x,-axis y⟫
    rw [inner_neg_right]
    linarith

theorem small_slice_volume (hs : 0 < s) (tiny : s ≤ 1/10^9) (hy : 0 < ‖y‖)
    (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0) (sub : ball x s ⊆ shell) :
    volume.real (ball x s ∩ {z | slice y s z < floorDensity s}) ≤
      7/10000 * volume.real (ball x s) := by
  have incl : ball x s ∩ {z | slice y s z < floorDensity s} ⊆
      tip x (axis y) s ∪ tip x (-axis y) s :=
    fun _ h => in_tips hs tiny hy hne ho h.1 (sub h.1) h.2
  have fin : tip x (axis y) s ∪ tip x (-axis y) s ⊆ ball x s :=
    union_subset inter_subset_left inter_subset_left
  exact (measureReal_mono incl (measure_ne_top_of_subset fin measure_ball_lt_top.ne)).trans
    (tip_volume (unit_axis hy) x hs)

end FiniteBorsuk.Height
