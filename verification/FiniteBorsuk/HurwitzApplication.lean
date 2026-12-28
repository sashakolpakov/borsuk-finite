module

public import FiniteBorsuk.ArcTransfer
public import FiniteBorsuk.AugmentApplications
public import FiniteBorsuk.HurwitzFrequency

/-!
# Order five with the concrete Hurwitz frequency bounds

The absolute convergence of both dominating functions is proved here
for the full frequency space. The remaining estimates include pointwise
bounds for the masked empirical kernels and for the first weak limits.
The local and projective incidence hypotheses remain explicit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer
open Finite44.Quaternionic

namespace FiniteBorsuk.Hurwitz

attribute [local instance] boolMetric

variable {Y B D : Type*} [MetricSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B] [MeasurableSpace D]

theorem quaternionic_from_arcs
    (L : Lists Y Vec) (hv : ∀ j r i, L.vector j r i ≠ 0)
    {K : Frequency × Arch → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    {μ : ProbabilityMeasure Y} {C : ℕ → ℝ} {M : ℝ}
    (arcs : ArcData 4 L (fun x y => form x y ≠ 0) spectral μ K
      (fun j => frequencies.minorArcBound (C j) 5) (frequencies.majorant M 5))
    (η : ℕ → Measure B) [∀ n, IsFiniteMeasure (η n)] (z : B)
    (ρ : Measure D) [IsProbabilityMeasure ρ]
    (hlocal : ∀ U : Set B, IsOpen U → z ∈ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (η n).real U)
    (hi : ∀ Q : ProbabilityMeasure (Y × Bool), Q.map Prod.fst = μ →
      Nonempty (Incidence spectral (pair K Q) η z ρ (score (weight Y) Q) (5 / 256)))
    (k : ℕ) : Augment.Obstruction (44+k) (51+k) := by
  have hs : ∀ j r i, form (L.vector j r i) (L.vector j r i) ≠ 0 := by
    intro j r i
    rw [form_self, ← Quaternion.coe_zero, Ne, Quaternion.coe_inj]
    exact (lengthSq_pos (hv j r i)).ne'
  have e := arcs.estimates hs (fun j => (both_integrable le_rfl (C j) M).1)
    (both_integrable le_rfl 1 M).2
  apply quaternionic_augmented_from_estimates (T := Frequency × Arch) (B := B) (D := D) L hv _ k
  rw [quaternionicCap]
  exact ⟨spectral, K, μ, e, η, fun _ => inferInstance, z, ρ, inferInstance, hlocal, hi⟩

end FiniteBorsuk.Hurwitz
