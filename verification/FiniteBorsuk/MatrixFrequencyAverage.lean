module

public import FiniteBorsuk.MatrixRectangularInversion

/-!
# Averaging a bounded pair kernel over frequencies

All arithmetic parameters are integrated against probability or finite
measures. A uniform integrable frequency bound lets us integrate the
translated correlations, with no continuity assumption on the marks.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.GroupSlices

namespace FiniteBorsuk.MatrixModel.Slices

variable {X B G : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace G]

def form (σ : Measure X) (w : X × X → ℝ) (f g : X → ℝ) : ℝ :=
  ∫ p, f p.1 * g p.2 * w p ∂σ.prod σ

def scorePair (σ : Measure X) (τ : Measure B) (W : B → X × X → ℝ) (f g : X → ℝ) : ℝ :=
  ∫ β, form σ (W β) f g ∂τ

structure Control (σ : Measure X) (τ : Measure B) (W : B → X × X → ℝ) where
  measurable : Measurable (Function.uncurry W)
  bounded : ∀ β p, ‖W β p‖ ≤ 1
  major : B → ℝ
  integrable : Integrable major τ
  bound : ∀ f g : X → ℝ, Measurable f → Measurable g →
    (∀ x, f x ∈ Set.Icc 0 1) → (∀ x, g x ∈ Set.Icc 0 1) →
    ∀ β, ‖form σ (W β) f g‖ ≤ major β
  nonneg : ∀ f g : X → ℝ, Measurable f → Measurable g →
    (∀ x, f x ∈ Set.Icc 0 1) → (∀ x, g x ∈ Set.Icc 0 1) →
    0 ≤ scorePair σ τ W f g

def atIndex (F : Mark G X) (a : G) (x : X) : ℝ := F.eval (a,x)

theorem atIndex_measurable (F : Mark G X) (a : G) : Measurable (atIndex F a) :=
  F.measurable.comp (measurable_const.prodMk measurable_id)

theorem atIndex_bounds (F : Mark G X) (a : G) (x : X) : atIndex F a x ∈ Set.Icc 0 1 :=
  F.bounds _

variable {σ : Measure X} {τ : Measure B} {W : B → X × X → ℝ}
    (H : Control σ τ W) (F : Mark G X)

def field (F : Mark G X) (σ : Measure X) (W : B → X × X → ℝ) (a : G × G) (β : B) :=
  form σ (W β) (atIndex F a.1) (atIndex F a.2)

def total (F : Mark G X) (σ : Measure X) (τ : Measure B) (W : B → X × X → ℝ) (a : G × G) :=
  scorePair σ τ W (atIndex F a.1) (atIndex F a.2)

namespace Control

theorem field_bound (a : G × G) (β : B) : ‖field F σ W a β‖ ≤ H.major β :=
  H.bound _ _ (atIndex_measurable _ _) (atIndex_measurable _ _)
    (atIndex_bounds _ _) (atIndex_bounds _ _) _

include H in
theorem total_nonneg (a : G × G) : 0 ≤ total F σ τ W a :=
  H.nonneg _ _ (atIndex_measurable _ _) (atIndex_measurable _ _)
    (atIndex_bounds _ _) (atIndex_bounds _ _)

variable [IsProbabilityMeasure σ] [SFinite τ]

include H in
omit [SFinite τ] in
theorem field_measurable : Measurable (Function.uncurry (field F σ W)) := by
  let f (p : ((G × G) × B) × (X × X)) :=
    F.eval (p.1.1.1,p.2.1) * F.eval (p.1.1.2,p.2.2) * W p.1.2 p.2
  have h : Measurable f :=
    ((F.measurable.comp (measurable_fst.fst.fst.prodMk measurable_snd.fst)).mul
      (F.measurable.comp (measurable_fst.fst.snd.prodMk measurable_snd.snd))).mul
      (H.measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := σ.prod σ)).measurable

include H in
theorem total_measurable : Measurable (total F σ τ W) :=
  ((H.field_measurable F).stronglyMeasurable.integral_prod_right' (ν := τ)).measurable

omit [IsProbabilityMeasure σ] [SFinite τ] in
theorem total_bound (p : G × G) :
    ‖total F σ τ W p‖ ≤ ∫ β, H.major β ∂τ :=
  norm_integral_le_of_norm_le H.integrable (Eventually.of_forall (H.field_bound F p))

include H in
theorem field_integrable {D : Type*} [MeasurableSpace D] (μ : Measure D) [IsFiniteMeasure μ]
    {f : D → G × G} (hf : Measurable f) :
    Integrable (fun z : D × B => field F σ W (f z.1) z.2) (μ.prod τ) := by
  refine (H.integrable.comp_snd μ).mono'
    ((H.field_measurable F).comp ((hf.comp measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun _ => H.field_bound F _ _

include H in
theorem swap (μ : Measure (G × G)) [IsFiniteMeasure μ] :
    (∫ a, total F σ τ W a ∂μ) = ∫ β, ∫ a, field F σ W a β ∂μ ∂τ :=
  integral_integral_swap (f := field F σ W) (H.field_integrable F μ measurable_id)

end Control

end FiniteBorsuk.MatrixModel.Slices
