module

public import FiniteBorsuk.HeightMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Continuity of the translated ball probabilities in the good-center test. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace FiniteBorsuk.Height

private theorem open_volume (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r^9 * volume.real (ball (0 : Space) 1) := by
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball, ball_volume x hr]

theorem moved_ball (A : Set Space) {r : ℝ} (hr : 0 ≤ r) (x y : Space) :
    volume.real (A ∩ ball x r) - volume.real (A ∩ ball y r) ≤
      ((r + dist x y)^9 - r^9) * volume.real (ball (0 : Space) 1) := by
  let T := ball y (r + dist x y) \ ball y r
  have h : ball y r ⊆ ball y (r + dist x y) :=
    ball_subset_ball (le_add_of_nonneg_right dist_nonneg)
  have sub : A ∩ ball x r ⊆ (A ∩ ball y r) ∪ T := by
    intro z hz
    by_cases hy : z ∈ ball y r
    · exact Or.inl ⟨hz.1,hy⟩
    · exact Or.inr ⟨mem_ball.mpr ((dist_triangle z x y).trans_lt
        (add_lt_add_of_lt_of_le (mem_ball.mp hz.2) le_rfl)),hy⟩
  have fin : volume (ball y (r + dist x y)) ≠ ⊤ :=
    measure_ne_top_of_subset ball_subset_closedBall (isCompact_closedBall _ _).measure_ne_top
  have hs : (A ∩ ball y r) ∪ T ⊆ ball y (r + dist x y) :=
    union_subset (inter_subset_right.trans h) sdiff_subset
  have hu := (measureReal_mono sub (measure_ne_top_of_subset hs fin)).trans
    (measureReal_union_le _ _)
  dsimp only [T] at hu
  rw [measureReal_sdiff h isOpen_ball.measurableSet fin,
    open_volume y (add_nonneg hr dist_nonneg),open_volume y hr,← sub_mul] at hu
  exact sub_le_iff_le_add'.mpr hu

theorem continuous_moving_ball (A : Set Space) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun x : Space => volume.real (A ∩ ball x r)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let f := fun y : Space => volume.real (A ∩ ball y r)
  let g := fun y : Space => ((r + dist y x)^9 - r^9) * volume.real (ball (0 : Space) 1)
  have hc : Continuous g := by unfold g; fun_prop
  have conv : Tendsto g (𝓝 x) (𝓝 0) := by simpa [g] using hc.tendsto x
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds conv
    (fun _ => dist_nonneg) (fun y => ?_)
  change dist (f y) (f x) ≤ g y
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨moved_ball A hr y x, by simpa only [dist_comm x y] using moved_ball A hr x y⟩

/-- A finite mixture of spatial tests includes the uniform prefix law. -/
theorem compact_good {ι : Type} [Fintype ι] (A : ι → Set Space) (p : ι → ℝ)
    {U : Set Space} (hU : IsCompact U) {r : ℝ} (hr : 0 ≤ r) (threshold : ℝ) :
    IsCompact (U ∩ {x | threshold ≤ ∑ j, p j * volume.real (A j ∩ ball x r)}) := by
  exact hU.inter_right (isClosed_le continuous_const
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_moving_ball (A i) hr)))

end FiniteBorsuk.Height
