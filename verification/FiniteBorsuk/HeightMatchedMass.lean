import FiniteBorsuk.HeightRescale
import FiniteBorsuk.HeightTipMass
import FiniteBorsuk.HeightMatched

/-!
Balancing the two marginals of the incidence measure. The lower
bound uses 0.99976 on the part of the first ball above the cutoff.
-/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped RealInnerProductSpace
namespace FiniteBorsuk.Height
namespace Slices
variable {x y : Space} {s : ℝ} (p : Slices x y s)

def divisor (hs : 0 < s) : Divisor p.Λ where
  value z := max (max (slice y s z.1) (slice x s z.2)) (floorDensity s)
  measurable := (((slice_measurable y s).comp measurable_fst).max
    ((slice_measurable x s).comp measurable_snd)).max measurable_const
  finite := p.finite
  cutoff := floorDensity s
  positive := floor_pos hs
  lower _ := le_max_right _ _

private def test (y : Space) (s : ℝ) (z : Space) :=
  (max (slice y s z) (floorDensity s) + 1200*s^9)⁻¹

private theorem test_meas (y : Space) (s : ℝ) : Measurable (test y s) :=
  (((slice_measurable y s).max measurable_const).add_const _).inv

private theorem test_lower {z : Space} (hs : 0 < s) :
    floorDensity s ≤ max (slice y s z) (floorDensity s) + 1200*s^9 :=
  le_add_of_le_of_nonneg (le_max_right _ _) (by positivity)

private theorem test_bound (hs : 0 < s) (z : Space) :
    |test y s z| ≤ (floorDensity s)⁻¹ := by
  have h := test_lower (z := z) (y := y) hs
  have hp := (floor_pos hs).trans_le h
  rw [test,abs_of_pos (inv_pos.mpr hp)]
  exact (inv_le_inv₀ hp (floor_pos hs)).mpr h

private theorem test_range (hs : 0 < s) (z : Space) :
    test y s z * slice y s z ∈ Icc (0:ℝ) 1 := by
  have hp := (floor_pos hs).trans_le (test_lower (z := z) (y := y) hs)
  rw [test,← div_eq_inv_mul]
  exact ⟨div_nonneg (slice_nonneg _ _ _) hp.le,(div_le_one hp).mpr
    (le_add_of_le_of_nonneg (le_max_left _ _) (by positivity))⟩

private theorem heavy (hs : 0 < s) (tiny : s ≤ 1/10^9) {a : ℝ} (ha : floorDensity s ≤ a) :
    99976/100000 ≤ (max a (floorDensity s) + 1200*s^9)⁻¹ * a := by
  have hn := (floor_pos hs).trans_le ha
  rw [max_eq_left ha,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left tiny (pow_nonneg hs.le 8)
  unfold floorDensity at ha
  linarith only [h,ha, pow_nonneg hs.le 8]

theorem lower (hs : 0 < s) (tiny : s ≤ 1/10^9) (hy : 0 < ‖y‖)
    (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0)
    (sx : ball x s ⊆ shell) (sy : ball y s ⊆ shell) :
    999/1000 * ballMass s ≤ (p.divisor hs).scaled.real univ := by
  have := p.finite
  have hi : Integrable (fun z : PairSpace => test y s z.1) p.Λ := by
    refine Integrable.of_bound ((test_meas _ _).comp measurable_fst).aestronglyMeasurable
      (floorDensity s)⁻¹ (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact test_bound hs z.1
  rw [(p.divisor hs).apply_real MeasurableSet.univ,indicator_univ]
  apply le_trans (b := ∫ z, test y s z.1 ∂p.Λ)
  · rw [p.first _ _ (test_meas y s) (test_bound hs)]
    let H := {z | slice y s z < floorDensity s}
    have m : MeasurableSet H := measurableSet_lt (slice_measurable y s) measurable_const
    have loss := small_slice_volume hs tiny hy hne ho sx
    have part := measureReal_inter_add_sdiff (s := ball x s) (μ := volume) m measure_ball_lt_top.ne
    change volume.real (ball x s ∩ H) ≤ _ at loss
    rw [ballMass_eq x hs] at loss part
    have nn : 0 ≤ ballMass s := (ballMass_pos hs).le
    have step : 999/1000 * ballMass s ≤ 99976/100000 * volume.real (ball x s \ H) := by
      linarith only [loss,part,nn]
    apply step.trans
    have : IsFiniteMeasure (volume.restrict (ball x s)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hv : IntegrableOn (fun z => test y s z * slice y s z) (ball x s) := by
      refine Integrable.of_bound ((test_meas y s).mul
        (slice_measurable _ _)).aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
      change ‖test y s z * slice y s z‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (test_range hs z).1]
      exact (test_range hs z).2
    rw [sdiff_eq,inter_comm,← measureReal_restrict_apply m.compl,
      ← integral_indicator_one m.compl,← integral_const_mul]
    apply integral_mono (((integrable_const 1).indicator m.compl).const_mul _) hv
    intro z
    change 99976/100000 * Hᶜ.indicator (1 : Space → ℝ) z ≤ test y s z * slice y s z
    by_cases hz : z ∈ Hᶜ
    · rw [indicator_of_mem hz,Pi.one_apply,mul_one]
      exact heavy hs tiny (le_of_not_gt hz)
    rw [indicator_of_notMem hz,mul_zero]
    exact (test_range hs z).1
  apply integral_mono_ae hi (p.divisor hs).integrable
  filter_upwards [p.support] with z h
  have close := slice_close hs hne ho h.1 h.2.1 (sx h.1) (sy h.2.1) h.2.2
  apply (inv_le_inv₀ ((floor_pos hs).trans_le (test_lower hs)) ((p.divisor hs).pos z)).mpr
  have nz : 0 ≤ 1200*s^9 := by positivity
  refine max_le (max_le ?_ ?_) (test_lower hs)
  · exact le_add_of_le_of_nonneg (le_max_left _ _) nz
  · have h₁ := (abs_le.mp close).1
    linarith only [h₁, le_max_left (slice y s z.1) (floorDensity s)]

def matched (hs : 0 < s) (tiny : s ≤ 1/10^9) (hy : 0 < ‖y‖)
    (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0)
    (sx : ball x s ⊆ shell) (sy : ball y s ⊆ shell) : Matched x y s where
  μ := (p.divisor hs).scaled
  finite := (p.divisor hs).finite_scaled
  lower := p.lower hs tiny hy hne ho sx sy
  fst := (p.divisor hs).marginal measurable_fst (slice_measurable y s) (slice_nonneg y s)
    (fun _ => (le_max_left _ _).trans (le_max_left _ _)) p.first
  snd := (p.divisor hs).marginal measurable_snd (slice_measurable x s) (slice_nonneg x s)
    (fun _ => (le_max_right _ _).trans (le_max_left _ _)) p.second

end Slices
end FiniteBorsuk.Height
