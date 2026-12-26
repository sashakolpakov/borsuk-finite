module

public import FiniteBorsuk.HurwitzArithmetic
public import FiniteBorsuk.HurwitzUniform
public import FiniteBorsuk.HurwitzDistribution
public import FiniteBorsuk.HurwitzRadial

/-!
# Identification of the quaternionic lattice limit

Every finite observation of the chart law has the same uniform distribution as
the residue classes used by the corresponding lattice list. The polar law gives
the other factor of the limiting measure.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open MeasureTheory
open FiniteBorsuk.Transfer
open FiniteBorsuk.RealTransfer (primesThrough)
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open FiniteBorsuk.Hurwitz.Lattice
open scoped Quaternion Classical
attribute [local instance] primeFact boolMetric residueTopology residueDiscrete
  ambientMetric ambientMeas digitsMetric observationMeas

variable (A : System)

theorem encode_eq_iff (j : ℕ) (x y : A.Residues (primesThrough j) j) :
    A.encode j x = A.encode j y ↔
      ∀ p, point (Heis.equiv (x p)) = point (Heis.equiv (y p)) := by
  constructor
  · intro h p
    funext i
    apply (Quaternion.equivTuple _).injective
    funext l
    exact congrFun (congrFun h (i,l)) p
  · intro h
    funext i p
    simp only [encode, IntegralFrame.read, h p]

variable [MeasurableSpace A.Base] [BorelSpace A.Base]

theorem digits_uniform (j : ℕ) (f : Digits j → ℝ) :
    (∫ z, f (digits j (A.arithmetic z)) ∂A.law) =
      (∑ t ∈ A.cylinders.residues j, f t) / (A.cylinders.residues j).card := by
  simp_rw [A.digits_eq]
  rw [A.integral_projection _ _ (fun x => f (A.encode j x))]
  refine uniform_image (A.encode j) ?_ f
  intro a x y
  rw [A.encode_eq_iff, A.encode_eq_iff]
  exact forall_congr' fun p => Heis.point_eq_mul ((A p.val).hyp j) _ _ _

def place (z : A.Base × (S × ℝ)) : Ambient :=
  (toCube (fromPolar z.2), A.arithmetic z.1)

theorem place_measurable : Measurable A.place := by
  have := A.metrizable
  have : Continuous A.place :=
    (continuous_toCube.comp (continuous_fromPolar.comp continuous_snd)).prodMk
      (A.continuous_arithmetic.comp continuous_fst)
  exact this.measurable

def marginal : ProbabilityMeasure Ambient :=
  ⟨(A.law.prod (polarLaw : Measure (S × ℝ))).map A.place,
    (Measure.isProbabilityMeasure_map_iff A.place_measurable.aemeasurable).mpr inferInstance⟩

theorem place_preserving :
    MeasurePreserving A.place (A.law.prod (polarLaw : Measure (S × ℝ)))
      (A.marginal : Measure Ambient) :=
  ⟨A.place_measurable, rfl⟩

theorem matches_marginal : A.cylinders.Matches A.marginal :=
  A.cylinders.matches_of_product A.law (polarLaw : Measure (S × ℝ)) A.arithmetic
    fromPolar A.place_preserving polar_shell A.digits_uniform

end FiniteBorsuk.Hurwitz.Chart.Local.System
