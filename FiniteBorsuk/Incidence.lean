module

public import FiniteBorsuk.Transfer

/-!
# An analytic upper bound for arbitrary independent sublists

The assumptions below isolate analytic inputs instead of assuming an
independence ratio or a limiting zero-incidence statement. The cutoff
sets and local measures are independent of the choice of limiting law.
For the matrix and quaternionic models B can be the group of parameter
differences, with z the identity. F is the correlation averaged over
the first parameter, including the Archimedean incidence measure.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology

namespace FiniteBorsuk.Transfer

variable {X Y T B D : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace T]
  [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
  [MeasurableSpace D]

/-- A positive inversion formula for a fixed weak limit. The hypotheses
do not require that the integral of k vanish. -/
structure Incidence (ν : Measure T) (k : T → ℝ) (η : ℕ → Measure B) (z : B)
    (ρ : Measure D) (mass α : ℝ) where
  cutoff : ℕ → Set T
  measurable : ∀ n, MeasurableSet (cutoff n)
  exhaust : ∀ᵐ t ∂ν, ∀ᶠ n in atTop, t ∈ cutoff n
  integrable : Integrable k ν
  F : B → ℝ
  continuous : Continuous F
  nonneg : ∀ b, 0 ≤ F b
  finite : ∀ n, Integrable F (η n)
  inversion : ∀ n, ∫ x, F x ∂η n = ∫ t, (cutoff n).indicator k t ∂ν
  sliceMass : D → ℝ
  slicePairs : D → ℝ
  mass_eq : mass = ∫ b, sliceMass b ∂ρ
  diagonal_eq : F z = ∫ b, slicePairs b ∂ρ
  mass_int : Integrable sliceMass ρ
  pairs_int : Integrable slicePairs ρ
  pairs_nonneg : ∀ᵐ b ∂ρ, 0 ≤ slicePairs b
  cap : ∀ᵐ b ∂ρ, slicePairs b = 0 → sliceMass b ≤ α

theorem Incidence.bound {ν : Measure T} {k : T → ℝ} {η : ℕ → Measure B}
    [∀ n, IsFiniteMeasure (η n)] {z : B} {ρ : Measure D} [IsProbabilityMeasure ρ]
    {mass α : ℝ} (I : Incidence ν k η z ρ mass α)
    (hlocal : ∀ U : Set B, IsOpen U → z ∈ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (η n).real U)
    (hz : ∫ t, k t ∂ν = 0) : mass ≤ α := by
  have hd := cutoff_diagonal I.continuous I.nonneg I.finite hlocal
    I.measurable I.exhaust I.integrable hz I.inversion
  rw [I.diagonal_eq] at hd
  rw [I.mass_eq]
  exact slice_bound I.mass_int I.pairs_int I.pairs_nonneg hd I.cap

/-- All the marked samples have the same unmarked law at each fixed
pair (j,n). The mask at (j,n) allocates torus points to rational arcs.
The integral is the rescaled exact edge count, including its normalization. -/
structure Estimates (π : X → Y) (ν : Measure T)
    (K : T → BoundedContinuousFunction (X × X) ℝ)
    (admissible : ℕ → ℕ → ProbabilityMeasure X → Prop)
    (target : ProbabilityMeasure Y) where
  continuous : Continuous π
  full : ℕ → ℕ → ProbabilityMeasure Y
  projection : ∀ j n P, admissible j n P → P.map π = full j n
  level : ℕ → ProbabilityMeasure Y
  riemann : ∀ j, Tendsto (full j) atTop (𝓝 (level j))
  congruence : Tendsto level atTop (𝓝 target)
  mask : ℕ → ℕ → T → ℝ
  fixed : ∀ j, ∀ᵐ t ∂ν, Tendsto (fun n => mask j n t) atTop (𝓝 1)
  minor : ℕ → T → ℝ
  minor_int : ∀ j, Integrable (minor j) ν
  minor_bound : ∀ j n P, admissible j n P →
    AEStronglyMeasurable (fun t => mask j n t * pair K P t) ν ∧
      (∀ᵐ t ∂ν, ‖mask j n t * pair K P t‖ ≤ minor j t)
  count : ∀ j n P, admissible j n P →
    ∫ t, mask j n t * pair K P t ∂ν = 0
  major : T → ℝ
  major_int : Integrable major ν
  major_bound : ∀ j (Q : ProbabilityMeasure X), Q.map π = level j →
    AEStronglyMeasurable (pair K Q) ν ∧ (∀ᵐ t ∂ν, ‖pair K Q t‖ ≤ major t)

variable {π : X → Y} {ν : Measure T} {K : T → BoundedContinuousFunction (X × X) ℝ}
  {admissible : ℕ → ℕ → ProbabilityMeasure X → Prop} {target : ProbabilityMeasure Y}

/-- From the analytic estimates, positive local density and slice cap
bound, obtain a single pair of finite parameters controlling every
admissible independent selection. The quantifier order is essential. -/
theorem finite_bound (E : Estimates π ν K admissible target)
    (η : ℕ → Measure B) [∀ n, IsFiniteMeasure (η n)] (z : B)
    (ρ : Measure D) [IsProbabilityMeasure ρ]
    (w : BoundedContinuousFunction X ℝ) {α δ : ℝ}
    (hlocal : ∀ U : Set B, IsOpen U → z ∈ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (η n).real U)
    (hI : ∀ Q : ProbabilityMeasure X, Q.map π = target →
      Nonempty (Incidence ν (pair K Q) η z ρ (score w Q) α))
    (hδ : α < δ) :
    ∃ j n, ∀ P, admissible j n P → score w P < δ := by
  by_contra! h
  choose P ha hm using h
  have hp : ∀ j, Tendsto (fun n => (P j n).map π) atTop (𝓝 (E.level j)) := by
    intro j
    have he : (fun n => (P j n).map π) = E.full j :=
      funext fun n => E.projection j n _ (ha j n)
    rw [he]
    exact E.riemann j
  obtain ⟨Q, hQ, hmass, hz⟩ := two_limits E.continuous hp hm E.fixed E.minor_int
    (fun j n => (E.minor_bound j n _ (ha j n)).1)
    (fun j n => (E.minor_bound j n _ (ha j n)).2)
    (fun j n => E.count j n _ (ha j n)) E.congruence E.major_int E.major_bound
  obtain ⟨I⟩ := hI Q hQ
  exact hδ.not_ge (hmass.trans (I.bound hlocal hz))

end FiniteBorsuk.Transfer
