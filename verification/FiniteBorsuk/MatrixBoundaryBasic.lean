module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Radial criteria for null boundaries

An at-most-one-point intersection with each positive ray makes the
positive dilates of a measurable set disjoint. A second lemma detects
boundary points of an intersection of quadratic inequalities by
compactness of the unit sphere.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric Topology

namespace FiniteBorsuk.MatrixModel.Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem null_of_ray_unique [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} (hs : MeasurableSet S)
    (hr : ∀ x : E, ∀ a b : ℝ, 0 < a → a < b → a • x ∈ S → b • x ∈ S → False) :
    μ S = 0 := by
  let D (r : ℝ) := if 0 < r then (r • ·) ⁻¹' S else ∅
  have hm (r : ℝ) : MeasurableSet (D r) := by
    unfold D
    split
    · exact hs.preimage (measurable_const_smul r)
    · exact MeasurableSet.empty
  have hd : Pairwise (fun a b => Disjoint (D a) (D b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x ha hb
    unfold D at ha hb
    split at ha
    · rename_i ha'
      split at hb
      · rename_i hb'
        rcases hab.lt_or_gt with h | h
        · exact hr x a b ha' h ha hb
        · exact hr x b a hb' h hb ha
      · exact hb
    · exact ha
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hm hd
  by_contra hpos
  have hsub : Ioo (0:ℝ) 1 ⊆ {r | 0 < μ (D r)} := by
    intro r h
    change 0 < μ (D r)
    unfold D
    rw [ite_eq_left h.1,μ.addHaar_preimage_smul h.1.ne']
    have hr' := h.1
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hpos
  have hz := (hcount.mono hsub).measure_zero volume
  simp [Real.volume_Ioo] at hz

/-- Homogeneity in the test vector allows restriction to a compact
sphere. Boundary points therefore have a nonzero tight test vector. -/
theorem frontier_quadratic {X : Type*} [TopologicalSpace X] (q : X → E → ℝ)
    (hc : Continuous (Function.uncurry q))
    (hs : ∀ (x : X) (r : ℝ) (u : E), q x (r • u) = r^2 * q x u)
    {x : X} (hx : x ∈ frontier {z | ∀ u, q z u ≤ 0}) :
    (∀ u, q x u ≤ 0) ∧ ∃ u ≠ (0:E), q x u = 0 := by
  have hclosed : IsClosed {z | ∀ u, q z u ≤ 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le
      (hc.comp (continuous_id.prodMk continuous_const)) continuous_const
  have h : ∀ u, q x u ≤ 0 := by
    have h₁ := hx.1
    rw [hclosed.closure_eq] at h₁
    exact h₁
  refine ⟨h,?_⟩
  by_contra hn
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  have he : ∀ᶠ z in 𝓝 x, ∀ u ∈ sphere (0:E) 1, q z u < 0 := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
    intro u hu
    have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num)
    have hlt : q x u < 0 := lt_of_le_of_ne (h u) (fun h0 => hn ⟨u,hu',h0⟩)
    exact hc.continuousAt.eventually (gt_mem_nhds hlt)
  filter_upwards [he] with z hz
  intro u
  by_cases hu : u = 0
  · simpa [hu] using le_of_eq (hs z 0 u)
  have hpu := norm_pos_iff.mpr hu
  have hv : ‖u‖⁻¹ • u ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpu),
      inv_mul_cancel₀ hpu.ne']
  have hneg := hz _ hv
  rw [hs] at hneg
  exact (neg_of_mul_neg_right hneg (sq_nonneg _)).le

end FiniteBorsuk.MatrixModel.Gauss
