import FiniteBorsuk.DoubleCap
import FiniteBorsuk.RealCharacters
import FiniteBorsuk.RealRadial
import FiniteBorsuk.AugmentApplications

/-!
# Specialization to the real arithmetic chart and real sphere

The outstanding Fourier inversion is an equality of integrals for
each finite congruence cutoff. The hypotheses contain no independence
bound, cap inequality or estimate on the mass of a neighborhood.
-/

noncomputable section
open MeasureTheory Filter ShadowVerification ShadowVerification.Spherical
open FiniteBorsuk.RealCap FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealTransfer.System
attribute [local instance] primeFact

variable (A : System 9) [MeasurableSpace A.Params] [BorelSpace A.Params]
    {T : Type*} [MeasurableSpace T]

/-- The two radial averages come from the same measurable density.
The inversion constant is absorbed in the normalization of ν. -/
structure Inversion (ν : Measure T) (k : T → ℝ) (mass : ℝ) where
  cut : ℕ → Set T
  measurable : ∀ j, MeasurableSet (cut j)
  exhaust : ∀ᵐ t ∂ν, ∀ᶠ j in atTop, t ∈ cut j
  integrable : Integrable k ν
  a : S
  b : S
  orth : inner ℝ (a : E) (b : E) = 0
  density : Mark A (S × ℝ)
  radial : ProbabilityMeasure ℝ
  incident : ProbabilityMeasure ℝ
  ac : (radial : Measure ℝ) ≪ (incident : Measure ℝ)
  identity : ∀ j,
    let f := density.fiber (incident : Measure ℝ)
    (∑ r : Frequency j, A.characterIntegral (f.left.pairs f.right
      (OrthogonalIncidence.measure a b)) r) =
      ∫ t, (cut j).indicator k t ∂ν
  mass_eq : mass = ∫ u, (density.fiber (radial : Measure ℝ)).average
      (probability (volume : Measure E)) u ∂A.law

variable {A} {ν : Measure T} {k : T → ℝ} {mass : ℝ}

def Inversion.incidence (I : A.Inversion ν k mass) :
    Incidence ν k A.η 0 A.law mass (1 - 177 / (128 * Real.sqrt 2)) := by
  let f := I.density.fiber (I.incident : Measure ℝ)
  let g := I.density.fiber (I.radial : Measure ℝ)
  let μ := probability (volume : Measure E)
  let κ := OrthogonalIncidence.measure I.a I.b
  refine f.left.incidence_data f.right (κ := κ) I.cut I.measurable I.exhaust I.integrable
    (fun j => (f.left.character_sum f.right κ j).symm.trans (I.identity j))
    _ (g.average_int μ) I.mass_eq ?_
  apply Eventually.of_forall
  intro u hz
  exact radial_bound volume I.a I.b I.orth
    (f := fun x => f.eval (u,x)) (g := fun x => g.eval (u,x))
    (f.measurable.comp (measurable_const.prodMk measurable_id))
    (fun _ => (f.bounds _).1) (g.section_int μ u) (fun _ => (g.bounds _).2)
    (fun x => I.density.fiber_zero _ _ I.ac (u,x)) (f.left.product_int f.right κ u) hz

theorem Inversion.bound (I : A.Inversion ν k mass) (hz : ∫ t, k t ∂ν = 0) :
    mass ≤ 1 - 177 / (128 * Real.sqrt 2) :=
  I.incidence.bound A.neighborhood_mass hz

attribute [local instance] boolMetric
variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

open Finite44 in
theorem real_from_inversion (L : Lists Y Vec) (hv : ∀ j r i, L.vector j r i ≠ 0)
    {K : T → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    {μ : ProbabilityMeasure Y}
    (h : Estimates Prod.fst ν K (selections L (fun x y => dot x y ≠ 0)) μ)
    (hi : ∀ Q : ProbabilityMeasure (Y × Bool), Q.map Prod.fst = μ →
      Nonempty (A.Inversion ν (pair K Q) (score (weight Y) Q))) (l : ℕ) :
    Augment.Obstruction (44+l) (45+l) := by
  apply real_augmented_from_estimates (T := T) (B := A.Params) (D := A.Params) L hv _ l
  rw [realCap]
  exact ⟨ν, K, μ, h, A.η, fun _ => inferInstance, 0, A.law, inferInstance,
    A.neighborhood_mass, fun Q hQ => (hi Q hQ).map Inversion.incidence⟩

end FiniteBorsuk.RealTransfer.System
