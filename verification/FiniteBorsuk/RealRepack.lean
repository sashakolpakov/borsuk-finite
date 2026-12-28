import FiniteBorsuk.RealRiemann

/-!
# Reordering two independent samples

We may integrate first in the two copies of either component.
This will be used both to estimate oscillatory integrals and to
apply the real inversion formula before averaging the characters.
-/
noncomputable section
open MeasureTheory Filter Topology
namespace FiniteBorsuk.RealTransfer.System

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem repack :
    MeasurePreserving (fun z : (X × X) × Y × Y => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod μ).prod (ν.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  exact (measurePreserving_prodAssoc (μ.prod ν) μ ν).comp
    (((swap_last μ μ ν).prod (MeasurePreserving.id ν)).comp
      ((measurePreserving_prodAssoc (μ.prod μ) ν ν).symm MeasurableEquiv.prodAssoc))

theorem integro_swap {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {W : Type*} [MeasurableSpace W] {τ : Measure W}
    {f : W → Z} (h : MeasurePreserving f τ ρ) {g : Z → ℂ} (hg : Measurable g) :
    (∫ w, g (f w) ∂τ) = ∫ z, g z ∂ρ := by
  rw [← integral_map h.measurable.aemeasurable hg.aestronglyMeasurable, h.map_eq]

theorem integrable_unit {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
    {g : Z → ℂ} (hg : Measurable g) (hb : ∀ z, ‖g z‖ ≤ 1) : Integrable g ρ :=
  Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hb)

theorem split_pair (F : ((X × Y) × (X × Y)) → ℂ)
    (hf : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1) :
    (∫ z, F z ∂(μ.prod ν).prod (μ.prod ν)) =
      ∫ p, ∫ y, ∫ x, F ((p.1,x),(p.2,y)) ∂ν ∂ν ∂μ.prod μ := by
  have h := repack μ ν
  rw [← integro_swap h hf, integral_prod (fun w : (X × X) × Y × Y => F ((w.1.1,w.2.1),(w.1.2,w.2.2)))
    (integrable_unit (hf.comp h.measurable)
    (fun _ => hb _))]
  apply integral_congr_ae
  filter_upwards with p
  exact integral_prod_symm (fun z : Y × Y => F ((p.1,z.1),(p.2,z.2)))
    (integrable_unit (hf.comp ((measurable_const.prodMk measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))) (fun _ => hb _))

theorem split_bound (F : ((X × Y) × (X × Y)) → ℂ)
    (hf : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1) (B : ℝ)
    (h : ∀ p : X × X, ‖∫ y, ∫ x, F ((p.1,x),(p.2,y)) ∂ν ∂ν‖ ≤ B) :
    ‖∫ z, F z ∂(μ.prod ν).prod (μ.prod ν)‖ ≤ B := by
  rw [split_pair μ ν F hf hb]
  refine (norm_integral_le_of_norm_le (integrable_const B)
    (Eventually.of_forall h)).trans ?_
  simp

end FiniteBorsuk.RealTransfer.System
