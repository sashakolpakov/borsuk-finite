module

public import FiniteBorsuk.MatrixFrequencyAverage

/-!
# Continuity on the difference group

We first integrate a single real frequency against a translated pair of
marks. Continuity follows from continuity of translations in L². The
majorant then permits integration over all real frequencies.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open FiniteBorsuk.GroupSlices

namespace FiniteBorsuk.MatrixModel.Slices

variable {G X B : Type*} [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace B]
    [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G]
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]

theorem weighted_continuous (f g : Mark G X) (ν : Measure X) [IsProbabilityMeasure ν]
    (w : X → ℝ) (hw : Measurable w) (hb : ∀ x, ‖w x‖ ≤ 1) :
    Continuous (fun c => ∫ y, ∫ x, f.eval (c*y,x) * g.eval (y,x) * w x ∂ν ∂ρ) := by
  let H (c y : G) (x : X) := f.eval (c*y,x) * g.eval (y,x) * w x
  have hm (c : G) : StronglyMeasurable (Function.uncurry (H c)) :=
    (((f.measurable.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)).mul
      g.measurable).mul (hw.comp measurable_snd)).stronglyMeasurable
  have h1 (c y : G) (x : X) : ‖H c y x‖ ≤ 1 := by
    unfold H
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (f.prod_norm_le g (c*y) y x)).trans (hb x)
  have hi (c : G) : Integrable (Function.uncurry (H c)) (ρ.prod ν) :=
    Integrable.of_bound (hm c).aestronglyMeasurable 1
      (Eventually.of_forall fun z => h1 c z.1 z.2)
  have ht : Continuous (fun c => ∫ x, ∫ y, H c y x ∂ρ ∂ν) := by
    refine continuous_of_dominated
      (fun c => ((hm c).integral_prod_left (f := H c)).aestronglyMeasurable)
      ?_ (integrable_const 1) (Eventually.of_forall fun x => ?_)
    · intro c
      filter_upwards with x
      simpa using norm_integral_le_of_norm_le_const (μ := ρ)
        (Eventually.of_forall fun y => h1 c y x)
    · simp only [H,integral_mul_const]
      exact (f.continuous_at_pair g ρ x).mul continuous_const
  exact ht.congr fun c => (integral_integral_swap (hi c)).symm

variable {σ : Measure X} [IsProbabilityMeasure σ] {τ : Measure B} [SFinite τ]
    {W : B → X × X → ℝ} (F : Mark G X) (H : Control σ τ W)

def correlation (c : G) := ∫ u, total F σ τ W (c*u,u) ∂ρ

namespace Control

include H in
omit [SFinite τ] in
theorem one_frequency (β : B) :
    Continuous (fun c => ∫ u, field F σ W (c*u,u) β ∂ρ) := by
  let f : Mark G (X × X) := ⟨fun p => F.eval (p.1,p.2.1),
    F.measurable.comp (measurable_fst.prodMk measurable_snd.fst), fun _ => F.bounds _⟩
  let g : Mark G (X × X) := ⟨fun p => F.eval (p.1,p.2.2),
    F.measurable.comp (measurable_fst.prodMk measurable_snd.snd), fun _ => F.bounds _⟩
  exact weighted_continuous ρ f g (σ.prod σ) (W β)
    (H.measurable.comp (measurable_const.prodMk measurable_id)) (H.bounded β)

include H in
theorem continuous_correlation :
    Continuous (correlation (σ := σ) (τ := τ) (W := W) ρ F) := by
  let L (c u : G) (β : B) := field F σ W (c*u,u) β
  have hi (c : G) : Integrable (Function.uncurry (L c)) (ρ.prod τ) :=
    H.field_integrable F ρ (measurable_const.mul measurable_id |>.prodMk measurable_id)
  have h : Continuous (fun c => ∫ β, ∫ u, L c u β ∂ρ ∂τ) := by
    refine continuous_of_dominated (fun c => (hi c).integral_prod_right.aestronglyMeasurable)
      ?_ H.integrable (Eventually.of_forall (one_frequency ρ F H))
    intro c
    filter_upwards with β
    simpa using norm_integral_le_of_norm_le_const (μ := ρ)
      (Eventually.of_forall fun u => H.field_bound F (c*u,u) β)
  exact h.congr fun c => (integral_integral_swap (hi c)).symm

include H in
omit [ρ.IsHaarMeasure] in
theorem integral_correlation (η : Measure G) [IsFiniteMeasure η] :
    (∫ c, correlation (σ := σ) (τ := τ) (W := W) ρ F c ∂η) =
      ∫ p, total F σ τ W p ∂coupling ρ η := by
  have hm : Measurable (fun z : G × G => (z.1 * z.2, z.2)) := by fun_prop
  rw [coupling,integral_map hm.aemeasurable (H.total_measurable F).aestronglyMeasurable]
  symm
  apply integral_prod
  exact Integrable.of_bound ((H.total_measurable F).comp hm).aestronglyMeasurable _
    (Eventually.of_forall fun z => H.total_bound F _)

end Control
end FiniteBorsuk.MatrixModel.Slices
