module

public import FiniteBorsuk.MatrixTubeSections

/-!
# A strict volume gap at two density points
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal Classical

namespace FiniteBorsuk.MatrixModel.Tubes

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure E) (ν : Measure V) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

open Module

theorem gap {S : Set E} (hs : MeasurableSet S) {x y : E}
    (hx : Gauss.DensityOne μ S x) (hy : Gauss.DensityOne μ S y)
    {D : ℝ} (hD : 0 < D) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 <
      μ.real (S ∩ closedBall x r) * μ.real (closedBall y r) -
      μ.real (Sᶜ ∩ closedBall y (D*r)) * μ.real (closedBall x (D*r)) := by
  let c := μ.real (closedBall (0:E) 1)
  let N := finrank ℝ E
  have hc : 0 < c := ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  have ht : Tendsto (fun r : ℝ => D*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero] using
        (tendsto_const_nhds (x := D)).mul (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hD hr
  unfold Gauss.DensityOne at hx hy
  have hh := (((tendsto_const_nhds (x := c)).sub hx).mul_const c).sub
    (((hy.comp ht).mul_const (D^N)).mul_const (D^N*c))
  have hp := hh.eventually (lt_mem_nhds
    (show 0 < (c-0)*c - 0*D^N*(D^N*c) by simpa using mul_pos hc hc))
  filter_upwards [hp,self_mem_nhdsWithin] with r hr hpos
  change 0 < r at hpos
  have he := measureReal_inter_add_sdiff (μ := μ) (s := closedBall x r)
    hs measure_closedBall_lt_top.ne
  rw [inter_comm,Set.sdiff_eq,inter_comm (closedBall x r) Sᶜ,μ.addHaar_real_closedBall' x hpos.le] at he
  rw [show μ.real (S ∩ closedBall x r) = r^N*c - μ.real (Sᶜ ∩ closedBall x r)
      from eq_sub_of_add_eq he, μ.addHaar_real_closedBall' y hpos.le,
      μ.addHaar_real_closedBall' x (mul_pos hD hpos).le]
  change 0 < (c - μ.real (Sᶜ ∩ closedBall x r) / r^N)*c -
    (μ.real (Sᶜ ∩ closedBall y (D*r)) / (D*r)^N)*D^N*(D^N*c) at hr
  have h := mul_pos hr (pow_pos (pow_pos hpos N) 2)
  refine h.trans_eq ?_
  change _ = (r^N*c - μ.real (Sᶜ ∩ closedBall x r))*(r^N*c) -
    μ.real (Sᶜ ∩ closedBall y (D*r))*((D*r)^N*c)
  simp only [mul_pow]
  field_simp

end FiniteBorsuk.MatrixModel.Tubes
