module

public import FiniteBorsuk.MatrixPresentation
public import FiniteBorsuk.MatrixScale

/-!
# The Gaussian sample for the signed translations

For a binary bilinear form the family, rank bound and pivot
equations are constructed here. The remaining hypotheses concern
the analytic and arithmetic laws of the grid.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

open FiniteBorsuk.MatrixModel.Signed
attribute [local instance] boolMetric stateMetric stateMeas

variable {X : Type*} [MeasurableSpace X]
    {G : Type*} [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G]

/-- Apply the grid estimate with the binary family and its derived dimension. -/
theorem stage_from_form {u q t : ℕ} (hq : 2^u = q+1)
    (B : BinaryForm u t) (T : Presentation q t (generators hq B))
    {c C R : ℝ} (hR : 0 < R)
    (A : Domain (rows q t) (cols q t)) (h₀ : 0 ∉ A.region)
    {m : ProbabilityMeasure (State (rows q t) (cols q t))} (hm : (coding A).Matches m)
    {E : Set (Row (cols q t))} {μ : ProbabilityMeasure (Row (cols q t))}
    (hE : MeasurableSet E) (he : volume E ≠ 0) (hf : volume E ≠ ⊤)
    (hμ : (μ : Measure (Row (cols q t))) = (volume E)⁻¹ • volume.restrict E)
    (hC : 0 ≤ C) (Z : Rectangles A (cols q t - 2*rows q t) E μ C)
    (η : ℕ → Measure G) [∀ j, IsFiniteMeasure (η j)]
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (σ : Measure X) [IsProbabilityMeasure σ]
    (κ : Measure (X × X)) [IsProbabilityMeasure κ]
    {π : G × X → State (rows q t) (cols q t)}
    (hπ : MeasurePreserving π (ρ.prod σ) (m : Measure (State (rows q t) (cols q t))))
    (hlocal : ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a ≤ (η j).real U)
    (hcap : ∀ᵐ a ∂ρ, ∀ F : Set X, MeasurableSet F → κ (F ×ˢ F) = 0 →
      (∫ x in F, boxWeight R _ _ (π (a,x)) ∂σ) ≤
        2 * Real.exp (-(c * ((svCount q t : ℝ) * cols q t))) *
          ∫ x, boxWeight R _ _ (π (a,x)) ∂σ)
    (hinv : ∀ P : ProbabilityMeasure (Marked (rows q t) (cols q t)),
      P.map Prod.fst = m → Integrable (pair (kernel T.M (cols q t)) P) (spectral T.h) → ∀ j,
        (∫ a, ∫ p, density P (π (a.1,p.1)) * density P (π (a.2,p.2))
          ∂κ ∂coupling ρ (η j)) =
          ∫ z, (cutoff T.h j).indicator (pair (kernel T.M (cols q t)) P) z ∂spectral T.h) :
    Stage q t c := by
  have hs : ∀ j, generators hq B j ∈ Submodule.span ℝ (Set.range (realFamily T.M)) := by
    rw [T.span_eq]
    exact fun j => Submodule.subset_span (Set.mem_range_self j)
  exact stage_from_box hR (kernel_psd hq B) (identity_span hq B)
    (kernel_rank hq B) T.positive T.bound T.pivots T.scale hs A h₀ hm hE he hf hμ hC Z
    η ρ σ κ hπ hlocal hcap hinv

end FiniteBorsuk.MatrixModel.Pivot.Mesh
