import FiniteBorsuk.HeightSlice
import FiniteBorsuk.HeightBoundary

/-!
The marginal densities differ by at most 1200s⁹ on incidence.
Subtracting the two centers cancels the constant and linear terms
in the sum of the numerators of the two signed offsets.
-/
noncomputable section
open Set MeasureTheory Metric Real
open scoped RealInnerProductSpace
namespace FiniteBorsuk.Height

theorem omega8_bounds : omega8 ∈ Icc (4:ℝ) 5 := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8 := by simp
  rw [omega8,measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 4) hd,hd,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  have lo := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 4
  have hi := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 4
  constructor <;> norm_num [Nat.factorial] <;> linarith only [lo,hi]

theorem slice_nonneg (y : Space) (s : ℝ) (z : Space) : 0 ≤ slice y s z := by
  have h : 0 ≤ omega8 := measureReal_nonneg
  unfold slice profile
  positivity

theorem slice_measurable (y : Space) (s : ℝ) : Measurable (slice y s) := by
  unfold slice profile offset
  fun_prop

private theorem sq_dist {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a^2-b^2| ≤ 2*|a-b| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((abs_add_le a b).trans (by linarith only [ha,hb])) (abs_nonneg _)

private theorem base_bounds {a : ℝ} (h : |a| ≤ 1) :
    0 ≤ 1-a^2 ∧ |1-a^2| ≤ 1 := by
  have t := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,one_pow] at t
  exact ⟨sub_nonneg.mpr t,by rw [abs_of_nonneg (sub_nonneg.mpr t)]; linarith [sq_nonneg a]⟩

private theorem profile_bounds {a : ℝ} (h : |a| ≤ 1) : |profile a| ≤ 1 := by
  rw [profile,max_eq_left (base_bounds h).1,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (base_bounds h).2

private theorem profile_diff {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |profile a - profile b| ≤ 8 * |a+b| := by
  obtain ⟨a₀,a₁⟩ := base_bounds ha
  obtain ⟨b₀,b₁⟩ := base_bounds hb
  have first := sq_dist ha (show |-b| ≤ 1 by rwa [abs_neg])
  rw [neg_sq,sub_neg_eq_add] at first
  have second := sq_dist a₁ b₁
  rw [show 1-a^2-(1-b^2) = -(a^2-b^2) by ring,abs_neg] at second
  have step {t : ℝ} (h : |t| ≤ 1) : |t^2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h
  have third := sq_dist (step a₁) (step b₁)
  rw [profile,profile,max_eq_left a₀,max_eq_left b₀]
  rw [← pow_mul,← pow_mul] at third
  change |(1-a^2)^4-(1-b^2)^4| ≤ _ at third
  linarith only [first,second,third]

variable {x y z w : Space} {s : ℝ}

theorem offset_le (hs : 0 < s) (hz : z ∈ shell) (hw : w ∈ ball y s)
    (orth : ⟪z,w⟫ = 0) : |offset y s z| ≤ 1 := by
  have pos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz.1
  have h : ‖y-w‖ ≤ s := by rw [← dist_eq_norm,dist_comm]; exact (mem_ball.mp hw).le
  have a := abs_real_inner_le_norm (y-w) z
  rw [inner_sub_left,real_inner_comm z w,orth,sub_zero] at a
  rw [offset,abs_div,abs_of_pos (mul_pos hs pos),div_le_iff₀ (mul_pos hs pos),one_mul]
  exact a.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private theorem scalar_offset {a b u v : ℝ} (_hs : 0 < s) (hu : 1/2 ≤ u)
    (hb : |b| ≤ 1) (hd : |u-v| ≤ 2*s) (h : |a*u+b*v| ≤ s) :
    |a+b| ≤ 6*s := by
  have d := mul_le_mul hb hd (abs_nonneg _) zero_le_one
  have c := (abs_add_le (a*u+b*v) (b*(u-v))).trans (add_le_add h (show |b*(u-v)| ≤ 1*(2*s) by rwa [abs_mul]))
  rw [show a*u+b*v+b*(u-v) = (a+b)*u by ring,abs_mul,abs_of_pos (by linarith : 0 < u)] at c
  nlinarith only [c, mul_le_mul_of_nonneg_left hu (abs_nonneg (a+b))]

theorem offsets (hs : 0 < s) (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0)
    (hz : z ∈ ball x s) (hw : w ∈ ball y s) (sz : z ∈ shell)
    (sw : w ∈ shell) (orth : ⟪z,w⟫ = 0) :
    |offset y s z + offset x s w| ≤ 6*s ∧ |‖z‖-‖w‖| ≤ 2*s := by
  have l := abs_le.mp ((abs_norm_sub_norm_le z x).trans (mem_ball.mp hz).le)
  have r := abs_le.mp ((abs_norm_sub_norm_le w y).trans (mem_ball.mp hw).le)
  have d : |‖z‖-‖w‖| ≤ 2*s := abs_le.mpr (by constructor <;> linarith)
  have h := (abs_real_inner_le_norm (z-x) (w-y)).trans
    (mul_le_mul (show ‖z-x‖ ≤ s by rw [← dist_eq_norm]; exact (mem_ball.mp hz).le)
      (show ‖w-y‖ ≤ s by rw [← dist_eq_norm]; exact (mem_ball.mp hw).le) (norm_nonneg _) hs.le)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,orth,ho,real_inner_comm y z,
    show 0-⟪y,z⟫-(⟪x,w⟫-0) = -(⟪y,z⟫+⟪x,w⟫) by ring,abs_neg] at h
  have zp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) sz.1
  have wp : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) sw.1
  refine ⟨scalar_offset hs sz.1
    (offset_le hs sw hz ((real_inner_comm _ _).trans orth)) d ?_,d⟩
  rw [offset,offset,div_mul_eq_div_div,div_mul_eq_div_div,
    div_mul_cancel₀ _ zp.ne',div_mul_cancel₀ _ wp.ne',← add_div,abs_div,abs_of_pos hs]
  exact (div_le_iff₀ hs).mpr h

private theorem scalar_slices {u v p q : ℝ} (hs : 0 < s) (hu : 1/2 ≤ u)
    (hv : 1/2 ≤ v) (hd : |u-v| ≤ 2*s) (hq : |q| ≤ 1) (hp : |p-q| ≤ 48*s) :
    |p/u-q/v| ≤ 104*s := by
  have h : 0 < u := by linarith
  have h' : 0 < v := by linarith
  rw [show p/u-q/v = (p-q)/u + q*(v-u)/(u*v) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos h,abs_div,abs_of_pos (mul_pos h h'),abs_mul,abs_sub_comm v u]
  have h₁ : |p-q|/u ≤ 96*s := by
    rw [div_le_iff₀ h]
    nlinarith only [hp,mul_le_mul_of_nonneg_left hu hs.le]
  have h₂ : |q| * |u-v|/(u*v) ≤ 8*s := by
    rw [div_le_iff₀ (mul_pos h h')]
    have huv := mul_le_mul hu hv (by norm_num) h.le
    have hq' := mul_le_mul hq hd (abs_nonneg _) zero_le_one
    nlinarith only [hq',mul_le_mul_of_nonneg_left huv hs.le]
  linarith only [h₁,h₂]

theorem slice_close (hs : 0 < s) (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0)
    (hz : z ∈ ball x s) (hw : w ∈ ball y s) (sz : z ∈ shell)
    (sw : w ∈ shell) (orth : ⟪z,w⟫ = 0) :
    |slice y s z - slice x s w| ≤ 1200*s^9 := by
  obtain ⟨sum,d⟩ := offsets hs hne ho hz hw sz sw orth
  have hp := offset_le hs sz hw orth
  have hq := offset_le hs sw hz ((real_inner_comm _ _).trans orth)
  have pr := profile_diff hp hq
  have c := scalar_slices hs sz.1 sw.1 d (profile_bounds hq)
    (p := profile (offset y s z)) (by linarith only [pr,sum])
  have pos : 0 ≤ omega8 := measureReal_nonneg
  rw [slice,slice,div_mul_eq_mul_div₀,div_mul_eq_mul_div₀,
    mul_div_assoc,mul_div_assoc (omega8 * s^8),← mul_sub,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ omega8*s^8)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right omega8_bounds.2
    (pow_nonneg hs.le 8)) c (abs_nonneg _) (by positivity))
  nlinarith only [pow_nonneg hs.le 9]

end FiniteBorsuk.Height
