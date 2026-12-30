import FiniteBorsuk.RealSharpCongruence
import FiniteBorsuk.RealSharpTransfer

/-! The bound on the limiting mass in §6, for an arbitrary
subprobability on the limiting chart. -/

noncomputable section
open MeasureTheory Filter Set Topology FiniteBorsuk.Transfer ShadowVerification
open scoped Classical
namespace FiniteBorsuk.RealSharp.System.Series
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System

variable [Dimension]
attribute [local instance] primeFact boolMetric ambientMetric ambientMeas integralBorel
variable (A : System d) [MeasurableSpace A.Params] [BorelSpace A.Params]

/-- The mass estimate applies to any limiting submeasure satisfying
the character identity and the order bound of the second limit. -/
theorem mass_bound {Q : FiniteMeasure Ambient}
    (h : (Q : Measure Ambient) ≤ (A.target (radii (d-1)) : Measure Ambient))
    (hz : Zero Q) : (Q : Measure Ambient).real univ ≤ alpha d := by
  obtain ⟨P,hP,he⟩ := lift_selected h
  have hp : MeasurePreserving A.chartPoint (A.polarLaw (radii (d-1)))
      (P.map Prod.fst : Measure Ambient) := hP.symm ▸ A.chart_preserving (radii (d-1))
  have hpair : pair (realKernel scale) P = (fun z => scale^2 * (kernel Q z).re) := by
    funext z
    have hpp := hp.prod hp
    rw [kernel,← he,selected_product,← hpp.map_eq,
      integral_map (f := fun p : Ambient × Ambient => signal P z p.1 p.2)
        hpp.measurable.aemeasurable (signal_measurable P z).aestronglyMeasurable,
      pair_pullback P z hp]
    rfl
  have hi : Integrable (pair (realKernel scale) P) law :=
    hpair.symm ▸ hz.1.re.const_mul (scale^2)
  have hzero : (∫ t, pair (realKernel scale) P t ∂law) = 0 := by
    have hr : (∫ z, (kernel Q z).re ∂law) = (∫ z, kernel Q z ∂law).re := integral_re hz.1
    rw [hpair,integral_const_mul,hr,hz.2,Complex.zero_re,mul_zero]
  have hm : (Q : Measure Ambient).real univ = score (weight Ambient) P := by
    rw [← he,density_mass]
    have hd := density_integral P (fun _ => 1)
    simpa only [mul_one,integral_const,smul_eq_mul] using hd.symm
  have H : Nonempty (A.Inversion law (pair (realKernel scale) P) (score (weight Ambient) P)) := by
    refine ⟨⟨fun j => Prod.fst ⁻¹' cutoff j, fun j => measurable_fst (cutoff_measurable j),
      Eventually.of_forall fun z => eventually_cutoff z.1,hi,axis 0,axis 1,axes_orthogonal,
      profile P hp.measurable,radii (d-1),radii (d-2),radii_ac _ _,?_,profile_mass P hp⟩⟩
    intro j
    exact (Finset.sum_congr rfl fun r _ =>
      A.formula_from_moments moment_formula P hP j r).trans
        (spectral_sum volume (pair (realKernel scale) P) hi j)
  obtain ⟨I⟩ := H
  rw [hm]
  exact I.incidence.bound A.neighborhood_mass hzero

end FiniteBorsuk.RealSharp.System.Series
