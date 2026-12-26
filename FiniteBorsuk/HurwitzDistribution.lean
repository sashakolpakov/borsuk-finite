module

public import FiniteBorsuk.HurwitzKernel

/-!
# Product laws for arithmetic and real coordinates

A uniform digit law and the normalized shell integral determine all
observations of the product, both at finite precision and in the limit.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical

namespace FiniteBorsuk.Hurwitz.Lattice.Cylinders

attribute [local instance] primeFact boolMetric residueTopology residueDiscrete
  ambientMetric ambientMeas digitsMetric observationMeas

variable {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
  (A : Cylinders) (ρ : Measure G) [IsProbabilityMeasure ρ]
  (σ : Measure X) [IsProbabilityMeasure σ] (a : G → Arithmetic) (r : X → Axis → ℝ)
  {μ : ProbabilityMeasure Ambient}
  (hp : MeasurePreserving (fun z : G × X => (toCube (r z.2),a z.1)) (ρ.prod σ)
    (μ : Measure Ambient))
  (hσ : ∀ g : (Axis → ℝ) → ℝ, Continuous g →
    (∫ x in shell, g x) / volume.real shell = ∫ y, g (r y) ∂σ)

include hp hσ in
theorem product_average (j : ℕ) (T : Finset (Digits j))
    (hρ : ∀ f : Digits j → ℝ, (∫ z, f (digits j (a z)) ∂ρ) = (∑ t ∈ T, f t) / T.card)
    (f : BoundedContinuousFunction (Cube × Digits j) ℝ) :
    (∫ y, f y ∂(μ.map (observe j) : Measure (Cube × Digits j))) = average T f := by
  let F (z : G × X) := test f (digits j (a z.1)) (r z.2)
  have hm : Measurable F :=
    (f.continuous.measurable.comp (continuous_observe j).measurable).comp hp.measurable
  have hi : Integrable F (ρ.prod σ) := Integrable.of_bound hm.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  change (∫ y, f y ∂(μ : Measure Ambient).map (observe j)) = _
  rw [integral_map (continuous_observe j).measurable.aemeasurable
      f.continuous.aestronglyMeasurable,← hp.map_eq,
    integral_map (f := fun y : Ambient => f (observe j y))
      hp.measurable.aemeasurable (f.continuous.comp (continuous_observe j)).aestronglyMeasurable]
  change (∫ z, F z ∂ρ.prod σ) = _
  rw [integral_prod F hi,average]
  simp_rw [hσ _ (continuous_test f _)]
  exact hρ (fun t => ∫ y, test f t (r y) ∂σ)

include hp hσ in
theorem matches_of_product
    (hρ : ∀ j (f : Digits j → ℝ), (∫ z, f (digits j (a z)) ∂ρ) =
      (∑ t ∈ A.residues j, f t) / (A.residues j).card) : A.Matches μ :=
  fun j => product_average ρ σ a r hp hσ j (A.residues j) (hρ j)

include hp hσ in
theorem level_of_product (j : ℕ)
    (hρ : ∀ s, j ≤ s → ∀ f : Digits s → ℝ, (∫ z, f (digits s (a z)) ∂ρ) =
      (∑ t ∈ A.allowed j s, f t) / (A.allowed j s).card) :
    A.level j = μ := by
  refine tendsto_nhds_unique (A.grid_tendsto j) ?_
  let _ : ∀ i, BorelSpace (Cube × Digits (j+i)) := fun i => by infer_instance
  refine tendsto_of_levels (X := Ambient) (Z := fun i => Cube × Digits (j+i))
    (fun i => observe (j+i)) (fun _ => continuous_observe _)
    (fun _ _ h => observe_nested _ _ (Nat.add_le_add_left h _)) ?_ ?_
  · intro x y h
    exact observe_separate x y fun i =>
      observe_nested i (j+i) (Nat.le_add_left _ _) x y (h i)
  · intro i
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have h := Nat.le_add_right j i
    rw [product_average ρ σ a r hp hσ (j+i) (A.allowed j (j+i)) (hρ _ h)]
    exact A.mesh_average j (j+i) h f

end FiniteBorsuk.Hurwitz.Lattice.Cylinders
