import FiniteBorsuk.HeightArcTensor

/-! Lemma 9 for a finite matrix of operator norm at most b.
As in HeightArcTensor the square roots of the probability weights
are included in the functions and matrix. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.HeightArc.Smooth
open Height

variable {ι κ : Type} {s b : ℝ} {x y : Space}

theorem two_ball_estimates (S : Finset ι) (T : Finset κ)
    (K : ι → κ → ℂ) {f : ι → Space → ℂ} {g : κ → Space → ℂ}
    (hf : ∀ i, BallWeight x s (f i)) (hg : ∀ j, BallWeight y s (g j))
    (hb : 0 ≤ b)
    (hk : ∀ v : κ → ℂ, (∑ i ∈ S, ‖∑ j ∈ T, K i j * v j‖^2) ≤ b^2 * ∑ j ∈ T, ‖v j‖^2)
    (hs : 0 < s) (hx : 1/3 ≤ ‖x‖ - radius s) (hy : 1/3 ≤ ‖y‖ - radius s)
    (hxy : ⟪x,y⟫ = 0) {W : ℝ} (hW : 0 < W) :
    (∫ t in {t : ℝ | W < |t|}, ‖paired S T K f g t‖) ≤
      10*s*W^((-7:ℝ)/2)*b*total S f*total T g ∧
    (∫ t, |t| * ‖paired S T K f g t‖) ≤ 50*s^6*b*total S f*total T g := by
  have hf0 : 0 ≤ total S f := Real.sqrt_nonneg _
  have hg0 : 0 ≤ total T g := Real.sqrt_nonneg _
  constructor
  · let D := {t : ℝ | W < |t|}
    have hd : MeasurableSet D := measurableSet_lt measurable_const
      (show Measurable (fun t : ℝ => |t|) by fun_prop)
    have hw : Measurable (D.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hd
    have hn (t : ℝ) : 0 ≤ D.indicator (fun _ => (1:ℝ)) t :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h := (paired_weighted S T K hf hg hb hk hs hx hy hxy hw hn
      (by positivity) (tail_ok _ hW)).2
    have eq (t : ℝ) : D.indicator (fun _ => (1:ℝ)) t * ‖paired S T K f g t‖ =
        D.indicator (fun z => ‖paired S T K f g z‖) t := by
      by_cases ht : t ∈ D <;> simp [ht]
    simp only [eq] at h
    rw [integral_indicator hd] at h
    refine h.trans ?_
    have hp : 0 ≤ W^((-7:ℝ)/2) := by positivity
    unfold radius
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs.le hp) hb) hf0) hg0]
  · have h := (paired_weighted S T K hf hg hb hk hs hx hy hxy
      (show Measurable (fun t : ℝ => |t|) by fun_prop) abs_nonneg
      (by positivity) (moment_ok hs)).2
    refine h.trans ?_
    unfold radius
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs.le 6) hb) hf0) hg0]

end FiniteBorsuk.HeightArc.Smooth
