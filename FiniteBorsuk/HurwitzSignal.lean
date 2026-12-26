import FiniteBorsuk.HurwitzMoment
import FiniteBorsuk.HurwitzPolarWave
import FiniteBorsuk.RealRepack

/-!
# Slicing a marked law before real inversion

Retain the density of the original marked law at both endpoints.
A measure-preserving rearrangement groups the two arithmetic
parameters together, leaving a real Fourier integral on each slice.
-/

noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete repack integro_swap
  integrable_unit)
open scoped Quaternion Classical ENNReal

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] Chart.Local.primeFact boolMetric residueTopology residueDiscrete
  ambientMetric ambientMeas digitsMetric digitsMeas

attribute [local instance] activeBorel activeCountable

def fullWave (z : Frequency × Arch) (p : Ambient × Ambient) :=
  observedWave (precision z.1) z (active (precision z.1) p.1, active (precision z.1) p.2)

theorem fullWave_measurable (z : Frequency × Arch) : Measurable (fullWave z) :=
  ((continuous_observedWave _ _).comp ((continuous_active _).prodMap
    (continuous_active _))).measurable

def signal (P : ProbabilityMeasure Marked) (z : Frequency × Arch) (p : Ambient × Ambient) :=
  fullWave z p * (density P p.1 : ℂ) * (density P p.2 : ℂ)

theorem signal_measurable (P : ProbabilityMeasure Marked) (z : Frequency × Arch) :
    Measurable (signal P z) := by
  have hd := Complex.continuous_ofReal.measurable.comp (density_measurable P)
  exact ((fullWave_measurable z).mul (hd.comp measurable_fst)).mul (hd.comp measurable_snd)

theorem signal_bound (P : ProbabilityMeasure Marked) (z : Frequency × Arch)
    (p : Ambient × Ambient) : ‖signal P z p‖ ≤ 1 := by
  rw [signal,fullWave,norm_mul,norm_mul,norm_observedWave,one_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (density_bounds P _).1,
    Real.norm_of_nonneg (density_bounds P _).1]
  exact (mul_le_of_le_one_right (density_bounds P _).1 (density_bounds P _).2).trans
    (density_bounds P _).2

theorem integral_signal (P : ProbabilityMeasure Marked) (z : Frequency × Arch) :
    (∫ p, fullWave z p ∂(Transfer.selected P).prod (Transfer.selected P)) =
      ∫ p, signal P z p ∂(P.map Prod.fst : Measure Ambient).prod
        (P.map Prod.fst : Measure Ambient) := by
  let f (x : Ambient) := ENNReal.ofReal (density P x)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (density_measurable P)
  have hm : Measurable (fun p : Ambient × Ambient => f p.1 * f p.2) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [← selected_density P,prod_withDensity hf hf,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [f,ENNReal.toReal_mul,ENNReal.toReal_ofReal (density_bounds P _).1,
    Complex.real_smul,Complex.ofReal_mul,signal]
  ring

theorem pair_signal (P : ProbabilityMeasure Marked) (z : Frequency × Arch) :
    pair kernel P z = (∫ p, signal P z p ∂(P.map Prod.fst : Measure Ambient).prod
      (P.map Prod.fst : Measure Ambient)).re := by
  let s := precision z.1
  have h := projected_selected (s := s) P
  rw [pair_project P (s := s) le_rfl, ← integral_signal,
    ← integro_swap (h.prod h) (continuous_observedWave s z).measurable]
  rfl

end FiniteBorsuk.Hurwitz.Lattice

namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact boolMetric residueTopology residueDiscrete
  ambientMetric ambientMeas baseMeas baseMetric baseBorel

variable (A : System) (P : ProbabilityMeasure Marked)

def slice (b : A.Base) (x : Polar) := density P (A.place (b,x))

theorem slice_joint : Measurable (Function.uncurry (A.slice P)) :=
  (density_measurable P).comp A.place_measurable

theorem slice_measurable (b : A.Base) : Measurable (A.slice P b) :=
  (density_measurable P).comp (A.place_measurable.comp
    ((measurable_const (a := b)).prodMk (measurable_id (α := Polar))))

theorem slice_bound (b : A.Base) (x : Polar) : |A.slice P b x| ≤ 1 :=
  (abs_of_nonneg (density_bounds P _).1).trans_le (density_bounds P _).2

def weighted (i : Frequency) (b : A.Base × A.Base) (t : Arch) :=
  A.character i b * polarMoment (A.slice P b.1) (A.slice P b.2) t

theorem pair_weighted (hp : P.map Prod.fst = A.marginal) (i : Frequency) (t : Arch) :
    pair kernel P (i,t) = (∫ b, A.weighted P i b t ∂A.law.prod A.law).re := by
  have hm := (A.place_preserving.prod A.place_preserving).comp
    (repack A.law (polarLaw : Measure Polar))
  have hme := signal_measurable P (i,t)
  let F := signal P (i,t) ∘
    (fun z : (A.Base × A.Base) × (Polar × Polar) =>
      (A.place (z.1.1,z.2.1), A.place (z.1.2,z.2.2)))
  have hi : Integrable F ((A.law.prod A.law).prod
      ((polarLaw : Measure Polar).prod (polarLaw : Measure Polar))) :=
    integrable_unit (hme.comp hm.measurable) (fun _ => signal_bound _ _ _)
  rw [pair_signal, hp, ← integro_swap hm hme]
  refine congrArg Complex.re ((integral_prod F hi).trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  dsimp only
  rw [weighted, polarMoment, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  change A.character i b * polarWave t p.1 p.2 * (A.slice P b.1 p.1 : ℂ) *
    (A.slice P b.2 p.2 : ℂ) = _
  simp only [mul_assoc]

end FiniteBorsuk.Hurwitz.Chart.Local.System
