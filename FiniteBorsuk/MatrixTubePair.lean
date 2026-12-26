module

public import FiniteBorsuk.MatrixTubeShift

/-!
# Pairs at a small target distance
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal Classical

namespace FiniteBorsuk.MatrixModel.Tubes

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure E) (ν : Measure V) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

variable {x y : E} {F : E → E → V} {r d t ε : ℝ}
  {S T : Set E}

/-- A tube over a rectangle. -/
def hit (F : E → E → V) (S T : Set E) (ε : ℝ) :=
  (S ×ˢ T) ∩ Function.uncurry F ⁻¹' closedBall 0 ε

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem hit_measurable (hf : Continuous (Function.uncurry F))
    (hs : MeasurableSet S) (ht : MeasurableSet T) : MeasurableSet (hit F S T ε) :=
  (hs.prod ht).inter (hf.measurable measurableSet_closedBall)

omit [BorelSpace E] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem hit_finite (F : E → E → V) (hs : μ S ≠ ⊤) (ht : μ T ≠ ⊤) :
    μ.prod μ (hit F S T ε) ≠ ⊤ := by
  refine ((measure_mono (inter_subset_left (s := S ×ˢ T))).trans_lt ?_).ne
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top hs.lt_top ht.lt_top

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem slice_hit (F : E → E → V) (hx : x ∈ S) :
    Prod.mk x ⁻¹' hit F S T ε = T ∩ F x ⁻¹' closedBall 0 ε := by
  ext v
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨hx,h.1⟩,h.2⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem slice_swap (F : E → E → V) (hy : y ∈ T) :
    Prod.mk y ⁻¹' (Prod.swap ⁻¹' hit F S T ε) =
      S ∩ (fun u => F u y) ⁻¹' closedBall 0 ε := by
  ext u
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hy⟩,h.2⟩⟩

theorem pair_lower (hf : Continuous (Function.uncurry F))
    (ha : ∀ x y z, F x (y+z) = F x y + F x z)
    (hs : MeasurableSet S) (hsf : μ S ≠ ⊤)
    (hr : ∀ u ∈ S, ∀ a ∈ closedBall (0:V) t, ∃ v, F u v = a ∧ ‖v‖ ≤ d)
    (hc : ∀ u ∈ S, ∀ v ∈ closedBall y r, ‖F u v‖ + ε ≤ t) :
    μ.real S * (μ.real (closedBall y r) * ν.real (closedBall 0 ε)) ≤
      ν.real (closedBall 0 t) * (μ.prod μ).real (hit F S (closedBall y (r+d)) ε) := by
  apply sections_lower (hit_measurable hf hs measurableSet_closedBall)
    (hit_finite μ F hsf measure_closedBall_lt_top.ne) hs hsf measureReal_nonneg
  intro u hu
  rw [slice_hit F hu]
  have h : Continuous (F u) := hf.comp (continuous_const.prodMk continuous_id)
  exact lower μ ν h (ha u) (hr u hu) y (hc u hu)

theorem pair_upper (hf : Continuous (Function.uncurry F))
    (ha : ∀ x y z, F (x+y) z = F x z + F y z)
    (hs : MeasurableSet S) (hx : S ⊆ closedBall x r)
    (ht : MeasurableSet T) (htf : μ T ≠ ⊤)
    (hl : ∀ v ∈ T, ∀ a ∈ closedBall (0:V) t, ∃ u, F u v = a ∧ ‖u‖ ≤ d) :
    ν.real (closedBall 0 t) * (μ.prod μ).real (hit F S T ε) ≤
      μ.real T * (μ.real (closedBall x (r+d)) * ν.real (closedBall 0 ε)) := by
  have hU := hit_measurable (ε := ε) hf hs ht
  have hfin : μ S ≠ ⊤ := ((measure_mono hx).trans_lt measure_closedBall_lt_top).ne
  rw [← swap_volume hU]
  apply sections_upper (measurable_swap hU) (swap_finite hU (hit_finite μ F hfin htf))
    ht htf (fun _ h => h.1.2)
  intro v hv
  rw [slice_swap F hv]
  have h : Continuous (fun u => F u v) := hf.comp (continuous_id.prodMk continuous_const)
  exact upper μ ν h (fun a b => ha a b v) (hl v hv) hx

/-- Losing the exceptional y's costs a factor given by their volume.
Compare both sides at the same auxiliary target radius t. -/
theorem compare (hf : Continuous (Function.uncurry F))
    (ha : ∀ x y z, F x (y+z) = F x y + F x z)
    (hb : ∀ x y z, F (x+y) z = F x z + F y z)
    (hS : MeasurableSet S)
    (hr : ∀ u ∈ closedBall x r, ∀ a ∈ closedBall (0:V) t, ∃ v, F u v = a ∧ ‖v‖ ≤ d)
    (hl : ∀ v ∈ closedBall y (r+d), ∀ a ∈ closedBall (0:V) t, ∃ u, F u v = a ∧ ‖u‖ ≤ d)
    (hc : ∀ u ∈ closedBall x r, ∀ v ∈ closedBall y r, ‖F u v‖ + ε ≤ t) :
    (μ.real (S ∩ closedBall x r) * μ.real (closedBall y r) -
      μ.real (Sᶜ ∩ closedBall y (r+d)) * μ.real (closedBall x (r+d))) *
        ν.real (closedBall 0 ε) ≤
      ν.real (closedBall 0 t) * (μ.prod μ).real
        (hit F (S ∩ closedBall x r) (S ∩ closedBall y (r+d)) ε) := by
  let A := S ∩ closedBall x r
  let B := closedBall y (r+d)
  have hA : MeasurableSet A := hS.inter measurableSet_closedBall
  have hB : MeasurableSet B := measurableSet_closedBall
  have hfA : μ A ≠ ⊤ := (measure_mono inter_subset_right |>.trans_lt measure_closedBall_lt_top).ne
  have hfB : μ (Sᶜ ∩ B) ≠ ⊤ :=
    (measure_mono inter_subset_right |>.trans_lt measure_closedBall_lt_top).ne
  have hm := pair_lower μ ν hf ha hA hfA (fun u hu => hr u hu.2) (fun u hu => hc u hu.2)
  have hn := pair_upper μ ν (ε := ε) hf hb hA inter_subset_right (hS.compl.inter hB)
    hfB (fun v hv => hl v hv.2)
  have hs : hit F A B ε ⊆ hit F A (S ∩ B) ε ∪ hit F A (Sᶜ ∩ B) ε := by
    rintro ⟨u,v⟩ ⟨⟨hu,hv⟩,hp⟩
    by_cases h : v ∈ S
    · exact Or.inl ⟨⟨hu,h,hv⟩,hp⟩
    · exact Or.inr ⟨⟨hu,h,hv⟩,hp⟩
  have hg := hit_finite μ (ε := ε) F hfA
    (show μ (S ∩ B) ≠ ⊤ from (measure_mono inter_subset_right |>.trans_lt measure_closedBall_lt_top).ne)
  have hq := hit_finite μ (ε := ε) F hfA hfB
  have he := (measureReal_mono hs (measure_union_ne_top hg hq)).trans
    (measureReal_union_le _ _)
  have ht := hm.trans (mul_le_mul_of_nonneg_left he measureReal_nonneg)
  rw [mul_add] at ht
  rw [sub_mul, mul_assoc, mul_assoc (μ.real (Sᶜ ∩ _)), sub_le_iff_le_add]
  exact ht.trans (add_le_add le_rfl hn)

end FiniteBorsuk.MatrixModel.Tubes
