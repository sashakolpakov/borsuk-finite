module

public import FiniteBorsuk.MatrixApplication
public import FiniteBorsuk.MatrixAnalytic
public import FiniteBorsuk.MatrixEncoder

/-!
# Signed matrix stages from spectral and local geometric data

A chart describes one real domain and the arithmetic laws at its
finite levels. The Gaussian estimate is proved from the spectral
condition. The moment order and the rate are uniform over the charts.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

open FiniteBorsuk.MatrixModel.Signed
attribute [local instance] boolMetric stateMetric stateMeas

/-- Data needed to realize one grid. The incidence test is stated for
the marked laws at which Fourier inversion will be applied. -/
structure Model {u q t : ℕ} (hq : 2^u = q+1) (B : BinaryForm u t)
    (G : Type*) [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G] where
  T : Presentation q t (generators hq B)
  R : ℝ
  radius : 0 < R
  A : Domain (rows q t) (cols q t)
  region : ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox (rows q t) (cols q t)
  enc : Encoder A G
  E : Set (Row (cols q t))
  μ : ProbabilityMeasure (Row (cols q t))
  measurable : MeasurableSet E
  pos : volume E ≠ 0
  finite : volume E ≠ ⊤
  law : (μ : Measure (Row (cols q t))) = (volume E)⁻¹ • volume.restrict E
  C : ℝ
  cost : 0 ≤ C
  rect : Rectangles A (cols q t - 2*rows q t) E μ C
  η : ℕ → Measure G
  fin : ∀ j, IsFiniteMeasure (η j)
  ρ : Measure G
  prob : IsProbabilityMeasure ρ
  haar : ρ.IsHaarMeasure
  κ : Measure (Space (rows q t) (cols q t) × Space (rows q t) (cols q t))
  pairProb : IsProbabilityMeasure κ
  ambient : ∃ Γ : Measure (Space (rows q t) (cols q t) × Space (rows q t) (cols q t)),
    IsFiniteMeasure Γ ∧ Gauss.DensityBounds volume Γ (Gauss.realBox (rows q t) (cols q t))
       (Gauss.collision (generators hq B)) ∧
    Γ.restrict (Gauss.realBox (rows q t) (cols q t) ×ˢ Gauss.realBox (rows q t) (cols q t)) ≪ κ
  localMass : ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a ≤ (η j).real U
  formula : ∀ P : ProbabilityMeasure (Marked (rows q t) (cols q t)),
      (P.map Prod.fst : Measure (State (rows q t) (cols q t))) =
        (ρ.prod (Gauss.uniform (Gauss.realBox (rows q t) (cols q t)))).map (enc.point R) →
      Integrable (pair (kernel T.M (cols q t)) P) (spectral T.h) → ∀ j,
        (∫ a, ∫ p, density P (enc.point R (a.1,p.1)) * density P (enc.point R (a.2,p.2))
          ∂κ ∂coupling ρ (η j)) =
          ∫ z, (cutoff T.h j).indicator (pair (kernel T.M (cols q t)) P) z ∂spectral T.h

theorem Model.stage {u q t : ℕ} {hq : 2^u = q+1} {B : BinaryForm u t}
    {G : Type*} [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G]
    (D : Model hq B G) (hp : 1 ≤ q)
    (hsz : 256 * rows q t ≤ cols q t ∧ 0 < rows q t ∧ 0 < cols q t)
    (hs : Gauss.Spread (generators hq B) (svCount q t))
    (ho : ∀ h ≤ cols q t, Gauss.Orders h (svCount q t * cols q t)
      (svCount q t * cols q t / 16)) :
    Stage q t Gauss.rate := by
  let := D.fin
  let := D.prob
  let := D.haar
  let := D.pairProb
  let K := Gauss.realBox (rows q t) (cols q t)
  have geo : Gauss.Geometry (generators hq B) K D.κ :=
    ⟨Gauss.realBox_compact _ _, Gauss.realBox_rows _ _,
     Gauss.realBox_mass _ _ hsz.2.1 hsz.1, D.ambient⟩
  let : IsProbabilityMeasure (Gauss.uniform K) := geo.probability
  have hpoint := (D.enc.continuous_point D.R).measurable
  let m : ProbabilityMeasure (State (rows q t) (cols q t)) :=
    ⟨(D.ρ.prod (Gauss.uniform K)).map (D.enc.point D.R),
      (Measure.isProbabilityMeasure_map_iff hpoint.aemeasurable).mpr inferInstance⟩
  have hπ : MeasurePreserving (D.enc.point D.R) (D.ρ.prod (Gauss.uniform K))
      (m : Measure (State (rows q t) (cols q t))) := ⟨hpoint,rfl⟩
  have hm := D.enc.matching D.R hsz.2.1 hsz.1 D.radius D.region D.ρ hπ
  have h₀ : 0 ∉ D.A.region := by
    rw [D.region, smul_zero]
    exact Gauss.realBox_nonzero _ _ hsz.2.1 hsz.2.2
  refine stage_from_form hq B D.T D.radius D.A h₀ hm
    D.measurable D.pos D.finite D.law D.cost D.rect D.η D.ρ (Gauss.uniform K)
    D.κ hπ D.localMass ?_ (fun P he => D.formula P (congrArg (fun ν => ν.toMeasure) he))
  apply ae_of_all
  intro a F hF hz
  have he : (fun x => boxWeight D.R _ _ (D.enc.point D.R (a,x))) =ᵐ[Gauss.uniform K]
      Gauss.boxGaussian := by
    filter_upwards [D.enc.point_scale D.R D.radius D.region a] with x hx
    exact congrArg gaussian hx
  rw [integral_congr_ae he, integral_congr_ae (ae_restrict_of_ae he)]
  have hr : 0 < svCount q t := Nat.floor_pos.mpr (one_le_pow₀ (svBase_gt hp).le)
  have hm : (q+1)^(2*t) ≤ cols q t := by unfold cols; omega
  exact geo.weighted hr hs (fun h hh => ho h (hh.trans hm)) hF hz

/-- There is no Gaussian decay or growth hypothesis left in this reduction. -/
theorem asymptotic_of_models {u q : ℕ} (hq : 2^u = q+1) (hp : 1 ≤ q)
    (G : ℕ → Type*) [∀ t, MeasurableSpace (G t)] [∀ t, Group (G t)]
    [∀ t, MetricSpace (G t)] [∀ t, CompactSpace (G t)]
    [∀ t, IsTopologicalGroup (G t)] [∀ t, BorelSpace (G t)]
    (hm : ∀ᶠ t : ℕ in atTop, ∃ B : BinaryForm u t,
      Gauss.Spread (generators hq B) (svCount q t) ∧ Nonempty (Model hq B (G t))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℕ in atTop,
      NeedsMore d ⌊Real.exp ((d : ℝ) ^ (1 / 2 + δ))⌋₊ := by
  apply asymptotic hp Gauss.rate_pos
  filter_upwards [hm, Gauss.eventual_orders hp, Gauss.eventual_row_size hp] with t ht ho hsz
  obtain ⟨B, hs, ⟨D⟩⟩ := ht
  exact D.stage hp hsz hs ho

end FiniteBorsuk.MatrixModel.Pivot.Mesh
