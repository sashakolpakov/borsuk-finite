module

public import FiniteBorsuk.MatrixTubeGap
public import FiniteBorsuk.MatrixTubePair

/-!
# Positive target density at a pair of regular density points
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal Classical

namespace FiniteBorsuk.MatrixModel.Tubes

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure E) (ν : Measure V) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

/-- Only translations of slices and the two marginal density statements are used. -/
theorem positive {S : Set E} {x y : E} {F : E → E → V}
    (hf : Continuous (Function.uncurry F))
    (ha : ∀ x y z, F x (y+z) = F x y + F x z)
    (hb : ∀ x y z, F (x+y) z = F x z + F y z)
    (hs : MeasurableSet S)
    (hx : Gauss.DensityOne μ S x) (hy : Gauss.DensityOne μ S y)
    (hsmall : ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ u ∈ closedBall x t, ∀ v ∈ closedBall y t, ‖F u v‖ + t ≤ L * t)
    (hR : ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in 𝓝 x, ∀ z : V, ∃ v, F u v = z ∧ ‖v‖ ≤ C * ‖z‖)
    (hL : ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in 𝓝 y, ∀ z : V, ∃ u, F u v = z ∧ ‖u‖ ≤ C * ‖z‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ U, MeasurableSet U ∧ U ⊆ S ×ˢ S ∧
      U ⊆ Function.uncurry F ⁻¹' closedBall 0 ε ∧
      c * ν.real (closedBall 0 ε) ≤ (μ.prod μ).real U := by
  obtain ⟨L,hLpos,hsmall⟩ := hsmall
  obtain ⟨C₁,h₁,hR⟩ := hR
  obtain ⟨C₂,h₂,hL⟩ := hL
  obtain ⟨rx,hrx,hR⟩ := Metric.mem_nhds_iff.mp hR
  obtain ⟨ry,hry,hL⟩ := Metric.mem_nhds_iff.mp hL
  let C := max C₁ C₂
  have hC : 0 < C := lt_of_lt_of_le h₁ (le_max_left _ _)
  let D := 1 + C * L
  have hD : 0 < D := by unfold D; positivity
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd := ht.const_mul D
  rw [mul_zero] at hd
  have hchoice : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 ∧ r < rx ∧ D*r < ry := by
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one),
      ht.eventually (gt_mem_nhds hrx),hd.eventually (gt_mem_nhds hry)] with r hr h1 h2 h3
    exact ⟨hr, le_of_lt h1, h2, h3⟩
  obtain ⟨r,hgap,hr,hr1,hxr,hyr⟩ := ((gap μ hs hx hy hD).and hchoice).exists
  have he : r + C*(L*r) = D*r := by unfold D; ring
  have hν : 0 < ν.real (closedBall (0:V) (L*r)) :=
    ENNReal.toReal_pos (measure_closedBall_pos ν _ (mul_pos hLpos hr)).ne'
      measure_closedBall_lt_top.ne
  refine ⟨_, div_pos hgap hν, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with ε hε
  have hh := compare μ ν (x := x) (y := y) (r := r) (d := C*(L*r)) (t := L*r)
    (ε := ε) hf ha hb hs
    (by
      intro u hu z hz
      obtain ⟨v,hv,hle⟩ := hR (mem_ball.mpr ((mem_closedBall.mp hu).trans_lt hxr)) z
      exact ⟨v,hv,hle.trans (mul_le_mul (le_max_left _ _) (mem_closedBall_zero_iff.mp hz)
        (norm_nonneg _) hC.le)⟩)
    (by
      rw [he]
      intro v hv z hz
      obtain ⟨u,hu,hle⟩ := hL (mem_ball.mpr ((mem_closedBall.mp hv).trans_lt hyr)) z
      exact ⟨u,hu,hle.trans (mul_le_mul (le_max_right _ _) (mem_closedBall_zero_iff.mp hz)
        (norm_nonneg _) hC.le)⟩)
    (fun u hu v hv => (add_le_add_right (le_of_lt hε) _).trans (hsmall r hr hr1 u hu v hv))
  rw [he] at hh
  refine ⟨hit F (S ∩ closedBall x r) (S ∩ closedBall y (D*r)) ε,
    hit_measurable hf (hs.inter measurableSet_closedBall) (hs.inter measurableSet_closedBall),
    fun _ h => ⟨h.1.1.1,h.1.2.1⟩,inter_subset_right,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hν,mul_comm _ (ν.real (closedBall 0 (L*r)))]
  exact hh

end FiniteBorsuk.MatrixModel.Tubes
