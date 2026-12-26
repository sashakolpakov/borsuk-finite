module

public import FiniteBorsuk.Incidence
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Marked empirical probability measures of finite lists. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace FiniteBorsuk.Transfer

noncomputable abbrev boolMetric : MetricSpace Bool := TopologicalSpace.metrizableSpaceMetric Bool
attribute [local instance] boolMetric

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Including a mark keeps the total mass equal to one even if no point is selected. -/
def weight (Y : Type*) [MetricSpace Y] [CompactSpace Y] :
    BoundedContinuousFunction (Y × Bool) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p => if p.2 then 1 else 0,
     (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
       continuous_snd⟩

variable {n : ℕ} [NeZero n]

def mark (points : Fin n → Y) (s : Finset (Fin n)) (i : Fin n) : Y × Bool :=
  (points i, decide (i ∈ s))

def sample (points : Fin n → Y) (s : Finset (Fin n)) : ProbabilityMeasure (Y × Bool) :=
  ProbabilityMeasure.map (⟨uniformOn (univ : Set (Fin n)), inferInstance⟩ :
    ProbabilityMeasure (Fin n)) (mark points s)

omit [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] in
/-- This projection is exactly independent of the selection, already at
finite radius. No equidistribution of independent sets is required. -/
theorem projection (points : Fin n → Y) (s : Finset (Fin n)) :
    (sample points s).map Prod.fst =
      ProbabilityMeasure.map (⟨uniformOn (univ : Set (Fin n)), inferInstance⟩ :
        ProbabilityMeasure (Fin n)) points := by
  apply Subtype.ext
  change ((uniformOn (univ : Set (Fin n))).map (mark points s)).map Prod.fst =
    (uniformOn (univ : Set (Fin n))).map points
  rw [Measure.map_map measurable_fst (measurable_of_finite _)]
  rfl

omit [BorelSpace Y] in
theorem score_sample (points : Fin n → Y) (s : Finset (Fin n)) :
    score (weight Y) (sample points s) = (s.card : ℝ) / n := by
  let A := {p : Y × Bool | p.2 = true}
  have ha : MeasurableSet A := measurable_snd (measurableSet_singleton true)
  have hpre : mark points s ⁻¹' A = (s : Set (Fin n)) := by
    ext i
    simp [A, mark]
  have he : (fun p => weight Y p) = A.indicator (fun _ => (1:ℝ)) := by
    funext p
    change (if p.2 = true then (1:ℝ) else 0) = _
    by_cases hp : p.2 = true <;> simp [indicator, A, hp]
  unfold score
  trans ∫ p, A.indicator (1 : Y × Bool → ℝ) p ∂(sample points s : Measure (Y × Bool))
  · exact congrArg (fun f : Y × Bool → ℝ => ∫ p, f p ∂(sample points s : Measure (Y × Bool))) he
  rw [integral_indicator_one ha]
  change ((uniformOn (univ : Set (Fin n))).map (mark points s) A).toReal = _
  rw [Measure.map_apply (measurable_of_finite _) ha, hpre, uniformOn_univ,
    Measure.count_apply_finset, Fintype.card_fin]
  simp

/-- The index set has n+1 elements to exclude empty samples definitionally. -/
structure Lists (Y V : Type*) where
  size : ℕ → ℕ → ℕ
  point : ∀ j r, Fin (size j r + 1) → Y
  vector : ∀ j r, Fin (size j r + 1) → V

variable {V : Type*}

def selections (L : Lists Y V) (R : V → V → Prop)
    (j r : ℕ) (P : ProbabilityMeasure (Y × Bool)) : Prop :=
  ∃ s : Finset (Fin (L.size j r + 1)),
    (∀ i ∈ s, ∀ k ∈ s, i ≠ k → R (L.vector j r i) (L.vector j r k)) ∧
    P = sample (L.point j r) s

variable {B T D : Type*} [MeasurableSpace T]
    [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B] [MeasurableSpace D]

/-- Analytic requirements on a particular double sequence of finite
lists. The index j is the congruence precision and r the radius index. -/
structure Inputs (L : Lists Y V) (R : V → V → Prop) (α : ℝ)
    (T B D : Type*) [MeasurableSpace T]
    [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B] [MeasurableSpace D] where
  ν : Measure T
  K : T → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ
  μ : ProbabilityMeasure Y
  estimates : Estimates Prod.fst ν K (selections L R) μ
  η : ℕ → Measure B
  finite : ∀ n, IsFiniteMeasure (η n)
  z : B
  ρ : Measure D
  prob : IsProbabilityMeasure ρ
  local_mass : ∀ U : Set B, IsOpen U → z ∈ U →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (η n).real U
  slices : ∀ Q : ProbabilityMeasure (Y × Bool), Q.map Prod.fst = μ →
    Nonempty (Incidence ν (pair K Q) η z ρ (score (weight Y) Q) α)

/-- The analytic inputs imply an ordinary unweighted finite sublist bound. -/
theorem Inputs.proportion {L : Lists Y V} {R : V → V → Prop} {α δ : ℝ}
    (H : Inputs L R α T B D) (hδ : α < δ) :
    ∃ j r, ∀ s : Finset (Fin (L.size j r + 1)),
      (∀ i ∈ s, ∀ k ∈ s, i ≠ k → R (L.vector j r i) (L.vector j r k)) →
      (s.card : ℝ) / (L.size j r + 1 : ℕ) < δ := by
  let := H.finite
  let := H.prob
  obtain ⟨j, r, h⟩ := finite_bound H.estimates H.η H.z H.ρ (weight Y)
    H.local_mass H.slices hδ
  refine ⟨j, r, fun s hs => ?_⟩
  rw [← score_sample (L.point j r) s]
  exact h _ ⟨s, hs, rfl⟩

end FiniteBorsuk.Transfer
