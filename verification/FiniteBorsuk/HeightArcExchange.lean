module

public import FiniteBorsuk.HeightArcGrid

/-!
Exact difference identity when averaging on one axis, valid for
bounded measurable weights, at every Fourier parameter.
-/
@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.HeightArc.Smooth
open Height

variable {s h : ℝ} {x y : Space} {D : Grid x s h} {f g : Space → ℂ}

def test (f : Space → ℂ) (t : ℝ) (w : Space) :=
  ∫ z, f z * waveAt t w z

theorem BallWeight.test_integrable (hf : BallWeight x s f) (t : ℝ) (w : Space) :
    Integrable (fun z => f z * waveAt t w z) := by
  apply hf.integrable.norm.mono'
    (hf.measurable.mul (wave_measurable _ _)).aestronglyMeasurable
  exact Eventually.of_forall fun z => by simp only [Pi.mul_apply,norm_mul,wave_unit,mul_one,le_refl]

theorem OnGrid.test_split (hf : OnGrid D f) (t : ℝ) (w : Space) :
    test f t w = ∑ a ∈ D.cells, ∫ z in cube a h, f z * waveAt t w z :=
  D.integral_split (hf.ball.test_integrable t w) (fun z hz => by simp [hf.zero z hz])

theorem OnGrid.dual (hf : OnGrid D f) (i : Fin 9) {d : ℝ} {K : Kernel1} (hk : Rows h d K)
    (t : ℝ) (w : Space) {a : Corner} (ha : a ∈ D.cells) :
    IntegrableOn (fun z => f z * lineDual a h i K (waveAt t w) z) (cube a h) ∧
    (∫ z in cube a h, D.action i K f z * waveAt t w z) =
      ∫ z in cube a h, f z * lineDual a h i K (waveAt t w) z := by
  obtain ⟨_,hb⟩ := hf.bounded
  have e := line_duality a i hk hf.measurable hb (wave_measurable t w) (wave_unit t w)
  refine ⟨e.1,Eq.trans ?_ e.2⟩
  exact setIntegral_congr_fun (measurable_cube _ _) fun z hz =>
    congrArg (fun u => u * waveAt t w z) (D.action_cell _ _ _ ha hz)

theorem OnGrid.test_difference (hf : OnGrid D f) (i : Fin 9) (t : ℝ) (w : Space) :
    test f t w - test (D.average i f) t w = -freq i t w * test (D.primitive i f) t w := by
  rw [hf.test_split,(hf.average i).test_split,(hf.primitive i).test_split,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨hi,he⟩ := hf.dual i (mean_rows D.pos) t w ha
  have he' := (hf.dual i (prim_rows D.pos) t w ha).2
  rw [Grid.average,Grid.primitive,he,he',
    ← integral_sub (hf.ball.test_integrable t w).integrableOn hi,← integral_const_mul]
  refine setIntegral_congr_fun (measurable_cube _ _) fun z hz => ?_
  rw [← mul_sub,multiplier a i D.pos t w hz]
  ring

theorem unpack (hf : BallWeight x s f) (hg : BallWeight y s g) (t : ℝ) :
    Integrable (fun w => test f t w * g w) ∧
    localIntegral f g t = ∫ w, test f t w * g w := by
  let A := fun p : Space × Space => osc (t*⟪p.1,p.2⟫)*f p.1*g p.2
  have hi : Integrable A := amplitude_integrable hf hg t
  have e (w : Space) : (∫ z, A (z,w)) = test f t w * g w := by
    rw [test,← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [A,waveAt,mul_comm (f z)]
  have h := hi.integral_prod_right
  simp_rw [e] at h
  exact ⟨h,(integral_prod_symm A hi).trans (integral_congr_ae (Eventually.of_forall e))⟩

def coordinate (i : Fin 9) (g : Space → ℂ) (w : Space) := (w i : ℂ) * g w

theorem BallWeight.coord_bound (hg : BallWeight y s g) {w : Space} (h : g w ≠ 0) :
    ‖w‖ ≤ ‖y‖ + radius s := by
  have he : w ∈ closedBall y (radius s) := Classical.byContradiction fun he => h (hg.zero _ he)
  have ht := dist_triangle w y 0
  rw [dist_zero_right,dist_zero_right] at ht
  linarith only [ht,mem_closedBall.mp he]

theorem BallWeight.coord (hg : BallWeight y s g) (i : Fin 9) :
    BallWeight y s (coordinate i g) := by
  obtain ⟨b,hb⟩ := hg.bounded
  constructor
  · exact (Complex.continuous_ofReal.measurable.comp (show Measurable (fun z : Space => z i)
      by fun_prop)).mul hg.measurable
  · refine ⟨max ((‖y‖ + radius s)*b) 0,fun z => ?_⟩
    by_cases e : g z = 0
    · simp [coordinate,e]
    rw [coordinate,norm_mul,Complex.norm_real]
    have h := (PiLp.norm_apply_le z i).trans (hg.coord_bound e)
    exact (mul_le_mul h (hb z) (norm_nonneg _) ((norm_nonneg _).trans h)).trans (le_max_left _ _)
  · intro z hz
    simp [coordinate,hg.zero z hz]

theorem OnGrid.fourier_difference (hf : OnGrid D f) (hg : BallWeight y s g)
    (i : Fin 9) (t : ℝ) :
    localIntegral f g t - localIntegral (D.average i f) g t =
      -(2*Real.pi*Complex.I*t) * localIntegral (D.primitive i f) (coordinate i g) t := by
  obtain ⟨ha,e⟩ := unpack hf.ball hg t
  obtain ⟨hb,e'⟩ := unpack (hf.average i).ball hg t
  rw [e,e',(unpack (hf.primitive i).ball (hg.coord i) t).2,← integral_sub ha hb,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [← sub_mul,hf.test_difference]
  unfold freq coordinate
  ring

end FiniteBorsuk.HeightArc.Smooth
