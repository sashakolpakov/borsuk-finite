module

public import FiniteBorsuk.Torus
public import FiniteBorsuk.Marked

/-!
# Combining a dissection of the torus with the two limiting operations

The change-of-variables formula is needed for arbitrary sublists. No
independence assumption is made in this identity or in the Fourier
bounds. We deduce exact vanishing for independent selections.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace FiniteBorsuk.Transfer

attribute [local instance] boolMetric

-- Use the normalized measure from the definition of mFourier.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {Y V T : Type*} [MetricSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace T]

def fullList (L : Lists Y V) (j r : ℕ) :=
  (sample (L.point j r) ∅).map Prod.fst

structure ArcData (d : ℕ) (L : Lists Y V) (R : V → V → Prop)
    (ν : Measure T) (μ : ProbabilityMeasure Y)
    (K : T → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ)
    (minor : ℕ → T → ℝ) (major : T → ℝ) where
  level : ℕ → ProbabilityMeasure Y
  riemann : ∀ j, Tendsto (fullList L j) atTop (𝓝 (level j))
  congruence : Tendsto level atTop (𝓝 μ)
  form : ∀ j r, Fin (L.size j r + 1) → Fin (L.size j r + 1) → Fin d → ℤ
  detects : ∀ j r i k, R (L.vector j r i) (L.vector j r k) → form j r i k ≠ 0
  factor : ℕ → ℕ → ℝ
  mask : ℕ → ℕ → T → ℝ
  fixed : ∀ j, ∀ᵐ t ∂ν, Tendsto (fun r => mask j r t) atTop (𝓝 1)
  dissection : ∀ j r s,
    (∫ t, mask j r t * pair K (sample (L.point j r) s) t ∂ν) =
      factor j r * ∫ θ : UnitAddTorus (Fin d), (Torus.exponentialSum (form j r) s θ).re
  minor_bound : ∀ j r s,
    let f := fun t => mask j r t * pair K (sample (L.point j r) s) t
    AEStronglyMeasurable f ν ∧ (∀ᵐ t ∂ν, ‖f t‖ ≤ minor j t)
  major_bound : ∀ j (Q : ProbabilityMeasure (Y × Bool)), Q.map Prod.fst = level j →
    AEStronglyMeasurable (pair K Q) ν ∧ (∀ᵐ t ∂ν, ‖pair K Q t‖ ≤ major t)

variable {d : ℕ} {L : Lists Y V} {R : V → V → Prop} {ν : Measure T}
  {μ : ProbabilityMeasure Y}
  {K : T → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
  {minor : ℕ → T → ℝ} {major : T → ℝ}

def ArcData.estimates (D : ArcData d L R ν μ K minor major)
    (hself : ∀ j r i, R (L.vector j r i) (L.vector j r i))
    (hminor : ∀ j, Integrable (minor j) ν) (hmajor : Integrable major ν) :
    Estimates Prod.fst ν K (selections L R) μ where
  continuous := continuous_fst
  full := fullList L
  projection := by
    rintro j r _ ⟨s, _, rfl⟩
    rw [fullList, projection, projection]
  level := D.level
  riemann := D.riemann
  congruence := D.congruence
  mask := D.mask
  fixed := D.fixed
  minor := minor
  minor_int := hminor
  minor_bound := by
    rintro j r _ ⟨s, _, rfl⟩
    exact D.minor_bound j r s
  count := by
    rintro j r _ ⟨s, hs, rfl⟩
    have h : ∀ i ∈ s, ∀ k ∈ s, D.form j r i k ≠ 0 := by
      intro i hi k hk
      apply D.detects j r
      by_cases h : i = k
      · subst k
        exact hself j r i
      · exact hs i hi k hk h
    rw [D.dissection, Torus.independent_re _ _ h, mul_zero]
  major := major
  major_int := hmajor
  major_bound := D.major_bound

end FiniteBorsuk.Transfer
