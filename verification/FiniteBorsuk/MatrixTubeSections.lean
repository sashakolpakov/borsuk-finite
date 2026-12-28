module

public import FiniteBorsuk.MatrixDensitySlice
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Comparing the volumes of a set using its two families of sections

We retain real values of finite volumes to use elementary estimates
even when the ambient spaces have infinite volume.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric
open scoped ENNReal Classical

namespace FiniteBorsuk.MatrixModel.Tubes

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {U : Set (X × Y)} {S : Set X} {a b : ℝ}

omit [SFinite μ] in
theorem sections (hU : MeasurableSet U) (hf : μ.prod ν U ≠ ⊤) :
    (μ.prod ν).real U = ∫ x, ν.real (Prod.mk x ⁻¹' U) ∂μ := by
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_left hU).aemeasurable
    (Measure.ae_measure_lt_top hU hf), Measure.prod_apply hU]

omit [SFinite μ] in
theorem sections_lower (hU : MeasurableSet U) (hf : μ.prod ν U ≠ ⊤)
    (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) (hb : 0 ≤ b)
    (h : ∀ x ∈ S, a ≤ b * ν.real (Prod.mk x ⁻¹' U)) :
    μ.real S * a ≤ b * (μ.prod ν).real U := by
  have hi := (Measure.integrable_measure_prodMk_left hU hf).const_mul b
  rw [sections hU hf, ← integral_const_mul, ← smul_eq_mul, ← setIntegral_const,
    ← integral_indicator hS]
  refine integral_mono ((integrable_indicator_iff hS).mpr (integrableOn_const (C := a) hfin)) hi ?_
  intro x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact h x hx
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg hb measureReal_nonneg

omit [SFinite μ] in
theorem sections_upper (hU : MeasurableSet U) (hf : μ.prod ν U ≠ ⊤)
    (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) (hs : ∀ p ∈ U, p.1 ∈ S)
    (h : ∀ x ∈ S, b * ν.real (Prod.mk x ⁻¹' U) ≤ a) :
    b * (μ.prod ν).real U ≤ μ.real S * a := by
  have hi := (Measure.integrable_measure_prodMk_left hU hf).const_mul b
  rw [sections hU hf, ← integral_const_mul, ← smul_eq_mul, ← setIntegral_const,
    ← integral_indicator hS]
  refine integral_mono hi ((integrable_indicator_iff hS).mpr (integrableOn_const (C := a) hfin)) ?_
  intro x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact h x hx
  · have he : Prod.mk x ⁻¹' U = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hx (hs (x,y) hy)
    simp [hx, he]

theorem swap_volume (hU : MeasurableSet U) :
    (ν.prod μ).real (Prod.swap ⁻¹' U) = (μ.prod ν).real U :=
  Measure.measurePreserving_swap.measureReal_preimage hU.nullMeasurableSet

theorem swap_finite (hU : MeasurableSet U) (hf : μ.prod ν U ≠ ⊤) :
    ν.prod μ (Prod.swap ⁻¹' U) ≠ ⊤ := by
  rw [Measure.measurePreserving_swap.measure_preimage hU.nullMeasurableSet]
  exact hf

end FiniteBorsuk.MatrixModel.Tubes
