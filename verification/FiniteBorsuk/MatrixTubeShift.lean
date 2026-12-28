module

public import FiniteBorsuk.MatrixTubeSections

/-!
# Translating sections of small target balls
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal Classical

namespace FiniteBorsuk.MatrixModel.Tubes

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure E) (ν : Measure V) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

variable {L : E → V} {S : Set E} {r d t ε : ℝ}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The comparison uses one preimage for each target displacement.
It does not require the choices to be measurable. -/
theorem translate (hL : Continuous L) (ha : ∀ x y, L (x+y) = L x + L y)
    {x : E} (hs : S ⊆ closedBall x r) (a b : V)
    (h : ∃ w, L w = b-a ∧ ‖w‖ ≤ d) :
    μ.real (S ∩ L ⁻¹' closedBall a ε) ≤
      μ.real (closedBall x (r+d) ∩ L ⁻¹' closedBall b ε) := by
  obtain ⟨w,hw,hd⟩ := h
  have hm : MeasurableSet (closedBall x (r+d) ∩ L ⁻¹' closedBall b ε) :=
    measurableSet_closedBall.inter (hL.measurable measurableSet_closedBall)
  let T := closedBall x (r+d) ∩ L ⁻¹' closedBall b ε
  have hf : μ T ≠ ⊤ := (measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top |>.ne
  rw [← (measurePreserving_add_left μ w).measureReal_preimage hm.nullMeasurableSet]
  apply measureReal_mono _ (by rw [measure_preimage_add]; exact hf)
  rintro y ⟨hy,hy'⟩
  constructor
  · rw [mem_closedBall, dist_eq_norm, add_sub_assoc]
    rw [add_comm r]
    exact (norm_add_le _ _).trans (add_le_add hd (by simpa [mem_closedBall,dist_eq_norm] using hs hy))
  · change dist (L (w+y)) b ≤ ε
    rw [ha, hw, dist_eq_norm, show b-a+L y-b = L y-a by abel, ← dist_eq_norm]
    exact hy'

def slab (L : E → V) (S : Set E) (t ε : ℝ) : Set (E × V) :=
  {p | p.1 ∈ S ∧ p.2 ∈ closedBall 0 t ∧ dist (L p.1) p.2 ≤ ε}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem slab_measurable (hL : Continuous L) (hS : MeasurableSet S) :
    MeasurableSet (slab L S t ε) :=
  (measurable_fst hS).inter <| (measurable_snd measurableSet_closedBall).inter
    (measurableSet_le ((hL.comp continuous_fst).dist continuous_snd).measurable measurable_const)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem slab_finite (L : E → V) (hS : μ S ≠ ⊤) :
    μ.prod ν (slab L S t ε) ≠ ⊤ := by
  refine ((measure_mono (show slab L S t ε ⊆ S ×ˢ closedBall 0 t from
    fun _ h => ⟨h.1,h.2.1⟩)).trans_lt ?_).ne
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top hS.lt_top measure_closedBall_lt_top

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem slab_slice (L : E → V) (S : Set E) {a : V} (ha : a ∈ closedBall 0 t) :
    Prod.mk a ⁻¹' (Prod.swap ⁻¹' slab L S t ε) = S ∩ L ⁻¹' closedBall a ε := by
  ext y
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,ha,h.2⟩⟩

theorem lower (hL : Continuous L) (ha : ∀ x y, L (x+y) = L x + L y)
    (h : ∀ z ∈ closedBall (0:V) t, ∃ w, L w = z ∧ ‖w‖ ≤ d)
    (x : E) (hu : ∀ y ∈ closedBall x r, ‖L y‖ + ε ≤ t) :
    μ.real (closedBall x r) * ν.real (closedBall 0 ε) ≤
      ν.real (closedBall 0 t) * μ.real (closedBall x (r+d) ∩ L ⁻¹' closedBall 0 ε) := by
  let U := slab L (closedBall x r) t ε
  have hm : MeasurableSet U := slab_measurable hL measurableSet_closedBall
  have hf : μ.prod ν U ≠ ⊤ := slab_finite μ ν L measure_closedBall_lt_top.ne
  have hs : μ.real (closedBall x r) * ν.real (closedBall 0 ε) ≤ 1 * (μ.prod ν).real U := by
    apply sections_lower hm hf measurableSet_closedBall measure_closedBall_lt_top.ne zero_le_one
    intro y hy
    rw [one_mul, ← ν.addHaar_real_closedBall_center (L y)]
    have hh : Prod.mk y ⁻¹' U = closedBall (L y) ε := by
      ext z
      constructor
      · intro hz
        rw [mem_closedBall,dist_comm]
        exact hz.2.2
      · intro hz
        refine ⟨hy, ?_, by rwa [dist_comm, ← mem_closedBall]⟩
        rw [mem_closedBall,dist_comm]
        exact (dist_triangle 0 (L y) z).trans (by
          rw [dist_zero_left, dist_comm (L y) z]
          exact (add_le_add le_rfl (mem_closedBall.mp hz)).trans (hu y hy))
    rw [hh]
  rw [← swap_volume hm, mul_comm 1, mul_one] at hs
  refine hs.trans ?_
  rw [← one_mul ((ν.prod μ).real _)]
  refine sections_upper (measurable_swap hm) (swap_finite hm hf)
    measurableSet_closedBall measure_closedBall_lt_top.ne (fun _ h => h.2.1) ?_
  intro a ha'
  rw [one_mul, show Prod.mk a ⁻¹' (Prod.swap ⁻¹' U) = _ from slab_slice L _ ha']
  apply translate μ hL ha Subset.rfl
  apply h
  simpa [mem_closedBall] using ha'

theorem upper (hL : Continuous L) (ha : ∀ x y, L (x+y) = L x + L y)
    (h : ∀ z ∈ closedBall (0:V) t, ∃ w, L w = z ∧ ‖w‖ ≤ d)
    {x : E} (hs : S ⊆ closedBall x r) :
    ν.real (closedBall 0 t) * μ.real (S ∩ L ⁻¹' closedBall 0 ε) ≤
      μ.real (closedBall x (r+d)) * ν.real (closedBall 0 ε) := by
  let U := slab L (closedBall x (r+d)) t ε
  have hm : MeasurableSet U := slab_measurable hL measurableSet_closedBall
  have hf : μ.prod ν U ≠ ⊤ := slab_finite μ ν L measure_closedBall_lt_top.ne
  have hu : 1 * (μ.prod ν).real U ≤ μ.real (closedBall x (r+d)) * ν.real (closedBall 0 ε) := by
    apply sections_upper hm hf measurableSet_closedBall measure_closedBall_lt_top.ne (fun _ h => h.1)
    intro y hy
    rw [one_mul, ← ν.addHaar_real_closedBall_center (L y)]
    apply measureReal_mono _ measure_closedBall_lt_top.ne
    intro z hz
    rw [mem_closedBall,dist_comm]
    exact hz.2.2
  rw [← swap_volume hm] at hu
  refine le_trans ?_ hu
  apply sections_lower (measurable_swap hm) (swap_finite hm hf)
    measurableSet_closedBall measure_closedBall_lt_top.ne zero_le_one
  intro a ha'
  rw [one_mul, show Prod.mk a ⁻¹' (Prod.swap ⁻¹' U) = _ from slab_slice L _ ha']
  apply translate μ hL ha hs
  simpa only [sub_zero] using h a ha'

end FiniteBorsuk.MatrixModel.Tubes
