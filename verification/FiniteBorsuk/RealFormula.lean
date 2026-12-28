import FiniteBorsuk.RealApplication
import FiniteBorsuk.Selection
import FiniteBorsuk.RealEstimates

/-!
# From per-character inversion to the finite geometric obstruction

In this version the parameter laws, the compactification map and the
Fourier kernels are fixed before selecting a limit. The mark of the
limit is its Radon–Nikodym density pulled back along the map. We use
counting measure on the union of the finite character groups and
Lebesgue measure on the real frequency line.
-/

noncomputable section
open MeasureTheory Filter ShadowVerification ShadowVerification.Spherical
open FiniteBorsuk.RealCap FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealTransfer.System
attribute [local instance] primeFact boolMetric

variable {A : System 9} [MeasurableSpace A.Params] [BorelSpace A.Params]
  {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def polarLaw (A : System 9) [MeasurableSpace A.Params] [BorelSpace A.Params]
    (ρ : ProbabilityMeasure ℝ) : Measure (A.Params × S × ℝ) :=
  A.law.prod ((probability (volume : Measure E)).prod (ρ : Measure ℝ))

def profile (P : ProbabilityMeasure (Y × Bool)) {π : A.Params × S × ℝ → Y} (hπ : Measurable π) :
    Mark A (S × ℝ) where
  eval x := density P (π x)
  measurable := (density_measurable P).comp hπ
  bounds _ := density_bounds _ _

omit [BorelSpace Y] in
theorem profile_mass (P : ProbabilityMeasure (Y × Bool)) {π : A.Params × S × ℝ → Y}
    {ρ : ProbabilityMeasure ℝ}
    (hπ : MeasurePreserving π (A.polarLaw ρ) (P.map Prod.fst : Measure Y)) :
    score (weight Y) P = ∫ u, ((profile P hπ.measurable).fiber (ρ : Measure ℝ)).average
      (probability (volume : Measure E)) u ∂A.law := by
  let F := profile P hπ.measurable
  let μ := probability (volume : Measure E)
  let η := μ.prod (ρ : Measure ℝ)
  have hF : Integrable F.eval (A.law.prod η) := Mark.integrable_bounded F.measurable F.bounds
  rw [pullback_mass P hπ]
  refine (integral_prod _ hF).trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun u => integral_prod _ (F.section_int η u)

abbrev Spectrum := GlobalFrequency × ℝ
def spectrumLaw : Measure Spectrum := Measure.count.prod volume

/- The boxes hypothesis includes convergence of unmarked samples,
identification of individual matrix entries and the estimate at each limiting law.
The finite minor arc estimate, dissection and vanishing edge count are derived.
The last identity is required separately for each individual character.
The positive real normalization constant can be included in K. -/
open Finite44 in
theorem real_from_formula
    (L : Lists Y Vec) (hv : ∀ j r i, L.vector j r i ≠ 0)
    {K : Spectrum → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    {μ : ProbabilityMeasure Y}
    (H : Boxes L K μ)
    (a b : S) (ho : inner ℝ (a : E) (b : E) = 0)
    (ρ σ : ProbabilityMeasure ℝ) (hac : (ρ : Measure ℝ) ≪ (σ : Measure ℝ))
    {π : A.Params × S × ℝ → Y} (hπ : MeasurePreserving π (A.polarLaw ρ) (μ : Measure Y))
    (formula : ∀ P : ProbabilityMeasure (Y × Bool), P.map Prod.fst = μ →
      ∀ j, ∀ r : Frequency j,
        let f := (profile P hπ.measurable).fiber (σ : Measure ℝ)
        A.characterIntegral (f.left.pairs f.right (OrthogonalIncidence.measure a b)) r =
          ∫ x : ℝ, pair K P (embedFrequency j r, x))
    (l : ℕ) : Augment.Obstruction (44+l) (45+l) := by
  obtain ⟨h⟩ := H.build hv
  refine real_from_inversion (A := A) L hv h ?_ l
  intro P hP
  have hp : MeasurePreserving π (A.polarLaw ρ) (P.map Prod.fst : Measure Y) := hP.symm ▸ hπ
  refine ⟨⟨fun j => Prod.fst ⁻¹' cutoff j, fun j => measurable_fst (cutoff_measurable j),
    Eventually.of_forall fun z => eventually_cutoff z.1, H.last_integrable P hP, a, b, ho,
    profile P hπ.measurable, ρ, σ, hac, ?_, profile_mass P hp⟩⟩
  intro j
  exact (Finset.sum_congr rfl fun r _ => formula P hP j r).trans
    (spectral_sum volume (pair K P) (H.last_integrable P hP) j)

end FiniteBorsuk.RealTransfer.System
