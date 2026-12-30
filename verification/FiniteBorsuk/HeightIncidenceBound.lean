import FiniteBorsuk.HeightIncidenceSlices
import FiniteBorsuk.HeightPrincipal

/-!
Upper bound for the incidence mass supporting the grid kernels.
Use radius 1.02s for open balls so that no argument about the
boundary of a closed ball is necessary.
-/
noncomputable section
open PointCount Scales MeasureTheory Set Metric Filter
namespace FiniteBorsuk.Height

theorem slice_upper {z : Space} (hz : z ∈ shell) (y : Space) (b : ℝ) :
    slice y b z ≤ 10*b^8 := by
  have h : profile (offset y b z) ≤ 1 := by
    unfold profile
    refine pow_le_one₀ (le_max_right _ _) (max_le ?_ zero_le_one)
    exact sub_le_self _ (sq_nonneg _)
  have v : 0 ≤ omega8 := measureReal_nonneg
  refine (mul_le_of_le_one_right (by positivity : 0 ≤ omega8*b^8/‖z‖) h).trans ?_
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hz.1)]
  calc
    omega8*b^8 ≤ 5*b^8 := mul_le_mul_of_nonneg_right omega8_bounds.2 (by positivity)
    _ = 10*b^8*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz.1 (by positivity)

variable {i : ℕ} {x y : Space}

def window (x y : Space) (i : ℕ) :=
  ball x (1.02*s i) ×ˢ ball y (1.02*s i)

theorem window_measurable (x y : Space) (i : ℕ) : MeasurableSet (window x y i) :=
  measurableSet_ball.prod measurableSet_ball

theorem window_shell (hx : x ∈ core (r i)) : ball x (1.02*s i) ⊆ shell := by
  intro z hz
  have d := abs_le.mp ((abs_norm_sub_norm_le z x).trans (mem_ball.mp hz).le)
  constructor <;> linarith only [d.1,d.2,hx.1,hx.2,s_small i,s_pos i]

theorem window_mass (hx : x ∈ core (r i)) (hy : y ∈ core (r i)) :
    incidence.real (window x y i) ≤ 80*(s i:ℝ)^17 := by
  have hs := s_pos i
  let b : ℝ := 1.02*s i
  have hb : 0 < b := by unfold b; positivity
  let p := slices x y b hb (window_shell hx) (window_shell hy)
  have h := p.first (fun _ => 1) 1 measurable_const (fun _ => by norm_num)
  simp only [integral_const,smul_eq_mul,mul_one,one_mul] at h
  have e : p.Λ.real univ = incidence.real (window x y i) := by
    change (incidence.restrict (window x y i)).real univ = _
    simp [measureReal_def]
  rw [← e,h]
  have : IsFiniteMeasure (volume.restrict (ball x b)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall (fun z => slice_nonneg y b z))
    (integrable_const (10*b^8)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact slice_upper (window_shell hx hz) y b
  rw [setIntegral_const,smul_eq_mul,← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    ball_volume _ hb.le]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left unit_ball_bounds.2 (by positivity : 0 ≤ b^9))
    (by positivity : 0 ≤ 10*b^8)) ?_
  unfold b
  convert mul_le_mul_of_nonneg_right
    (by norm_num : (1.02:ℝ)^17 * (7/2)*10 ≤ 80)
    (pow_nonneg hs.le 17) using 1
  ring

end FiniteBorsuk.Height
