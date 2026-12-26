module

public import FiniteBorsuk.HurwitzChartSum

/-!
# Reduction to a real Fourier identity for a single arithmetic character

Finite orthogonality, the cutoff integral, and the group difference
identify the weighted incidence functional, including its scalar factor.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices FiniteBorsuk.Hurwitz.Lattice
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Quaternion Classical NNReal

attribute [local instance] primeFact boolMetric residueTopology residueDiscrete
  ambientMetric ambientMeas digitsMetric observationMeas baseMeas baseMetric

variable (A : System)
attribute [local instance] baseBorel

private theorem apply_both {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] (f : Y → Y → ℂ) (d : X → Y) (hd : Continuous d) :
    Continuous (fun p : X × X => f (d p.1) (d p.2)) :=
  (continuous_of_discreteTopology (f := Function.uncurry f)).comp (hd.prodMap hd)

theorem character_continuous (i : Frequency) : Continuous (A.character i) := by
  apply apply_both (digitWave (precision i) i) (fun x => digits (precision i) (A.arithmetic x))
  simp_rw [A.digits_eq]
  exact (continuous_of_discreteTopology (f := A.encode (precision i))).comp
    (A.projection_continuous _ _)

theorem finite_inversion (G : A.Base × A.Base → ℝ) (hG : Integrable G (A.law.prod A.law))
    (j : ℕ) :
    (∑ a, ∫ b, (A.character (RationalGrid.embed (modulus j) a) b).re * G b
      ∂A.law.prod A.law) =
      (weight (RealTransfer.primesThrough j) j : ℝ) *
        ∫ b in A.pairEvent j, G b ∂A.law.prod A.law := by
  have hi (i : Frequency) : Integrable (fun b => (A.character i b).re * G b)
      (A.law.prod A.law) := by
    refine hG.bdd_mul (c := 1) (Complex.measurable_re.comp (A.character_continuous i).measurable).aestronglyMeasurable
      (Eventually.of_forall fun b => ?_)
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans_eq (norm_digitWave _ _ _)
  have he : MeasurableSet (A.pairEvent j) := by
    rw [A.pairEvent_eq]
    exact (measurable_fst.mul measurable_snd.inv) (A.event_closed _ _).measurableSet
  rw [← integral_finsetSum _ (fun a _ => hi _), ← integral_indicator he,
    ← integral_const_mul, weight_eq]
  apply integral_congr_ae
  refine Eventually.of_forall fun b => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Complex.re_sum, A.character_sum j b]
  by_cases h : b ∈ A.pairEvent j
  · rw [ite_eq_left h, Set.indicator_of_mem h]
    norm_cast
  · simp [h]

variable (κ : Measure (S × S)) [IsProbabilityMeasure κ]

theorem product_integrable (P : ProbabilityMeasure Marked) :
    Integrable (A.product κ P) (A.law.prod A.law) := by
  let F := fun z => density P (A.place z)
  have hF : Measurable F := (density_measurable P).comp A.place_measurable
  let f : Mark A.Base ((S × ℝ) × (S × ℝ)) :=
    ⟨fun z => F (z.1,z.2.1), hF.comp (measurable_fst.prodMk measurable_snd.fst),
      fun _ => density_bounds _ _⟩
  let g : Mark A.Base ((S × ℝ) × (S × ℝ)) :=
    ⟨fun z => F (z.1,z.2.2), hF.comp (measurable_fst.prodMk measurable_snd.snd),
      fun _ => density_bounds _ _⟩
  exact Integrable.of_bound (f.pairs_measurable g (Radial.incidenceLaw κ)).aestronglyMeasurable
    1 (Eventually.of_forall fun _ => f.pairs_norm_le g (Radial.incidenceLaw κ) _ _)

variable (c : ℝ≥0)

def Moment : Prop :=
  ∀ P : ProbabilityMeasure Marked, P.map Prod.fst = A.marginal → ∀ i : Frequency,
    (∫ t, pair kernel P (i,t)) =
      (c : ℝ) * ∫ b, (A.character i b).re * A.product κ P b ∂A.law.prod A.law

theorem inversion_of_moment (h : A.Moment κ c) : A.Inversion c κ := by
  intro P hp hi j
  refine (RationalGrid.spectral_sum (modulus j) _ hi).trans ?_
  simp_rw [h P hp]
  rw [← Finset.mul_sum, A.finite_inversion _ (A.product_integrable κ P) j,
    NNReal.coe_mul, mul_assoc]

end FiniteBorsuk.Hurwitz.Chart.Local.System
