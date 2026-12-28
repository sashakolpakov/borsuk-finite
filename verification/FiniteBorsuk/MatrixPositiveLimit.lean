module

public import FiniteBorsuk.MatrixRealLimit
public import FiniteBorsuk.MatrixSubmersion
public import FiniteBorsuk.MatrixTubePositive

/-!
# A zero score excludes collisions at pairs of density points
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

variable {k ℓ h D : ℕ} (M : Equations k h) (A : Domain k ℓ) (R : ℝ)
    [IsProbabilityMeasure (Gauss.uniform (Gauss.realBox k ℓ))]
    (hh : 0 < h) (hp : Pivots (realFamily M) D) (hD : 0 < D) (hℓ : 2*h < ℓ)
    (hR : 0 < R) (he : ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox k ℓ)

local notation "σ₀" => Gauss.uniform (Gauss.realBox k ℓ)

include hh hp hD hℓ hR he

theorem score_excludes (f : Space k ℓ → ℝ) (hf : Measurable f)
    (uf : ∀ x, f x ∈ Set.Icc 0 1) (hz : Slices.scorePair σ₀ volume (cosine M R) f f = 0)
    (θ : ℝ) (hθ : 0 < θ) (x : Space k ℓ) (hx : x ∈ Gauss.realBox k ℓ)
    (y : Space k ℓ) (hy : y ∈ Gauss.realBox k ℓ)
    (hdx : Gauss.DensityOne volume {z ∈ Gauss.realBox k ℓ | θ ≤ f z} x)
    (hdy : Gauss.DensityOne volume {z ∈ Gauss.realBox k ℓ | θ ≤ f z} y) :
    incidentMap M R x y ≠ 0 := by
  intro hxy
  have hs : MeasurableSet {z ∈ Gauss.realBox k ℓ | θ ≤ f z} :=
    (Gauss.realBox_compact k ℓ).measurableSet.inter (measurableSet_le measurable_const hf)
  obtain ⟨c,hc,hu⟩ := Tubes.positive volume volume (continuous_incidentMap M R)
    (incidentMap_add_right M R) (incidentMap_add_left M R) hs hdx hdy
    (incidentMap_small M R x y hxy)
    (right_inverse M R hp hD hR x (Gauss.realBox_rank k ℓ (by omega) x hx))
    (left_inverse M R hp hD hR y (Gauss.realBox_rank k ℓ (by omega) y hy))
  obtain ⟨a,ha,hobs⟩ := observed_lower M R f hf uf hθ
  have hl := scorePair_limit M A R hh hp hD hℓ hR he f f hf hf uf uf
  rw [hz] at hl
  refine (mul_pos ha hc).not_ge (ge_of_tendsto hl ?_)
  filter_upwards [hu,self_mem_nhdsWithin] with ε hε hpos
  obtain ⟨U,hU,hS,hF,hbound⟩ := hε
  have hv : 0 < volume.real (closedBall (0 : Fin h → ℝ) ε) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ (show 0 < ε from hpos)).ne'
      measure_closedBall_lt_top.ne
  rw [le_div_iff₀ hv,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hbound ha.le).trans
    (hobs _ measurableSet_closedBall U hU hS hF)

end FiniteBorsuk.MatrixModel.Pivot.Mesh
