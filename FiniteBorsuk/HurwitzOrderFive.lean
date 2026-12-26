import FiniteBorsuk.HurwitzGlobalRows
import FiniteBorsuk.HurwitzSignal
import FiniteBorsuk.HurwitzInversion

/-!
# The order-five theorem from the compact cap inequality

The proof uses the actual shell, chart, finite quotients, lattice lists,
and Haar-distributed orthogonal frames. The geometric input is isolated
here so the transfer proof is independent of the numerical estimate.
Finite52 applies it with the compact cap theorem from HurwitzCap.
-/

noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Quaternion Classical NNReal

namespace FiniteBorsuk.Hurwitz

attribute [local instance] Chart.Local.primeFact boolMetric residueTopology residueDiscrete


open FiniteBorsuk.Hurwitz.Lattice

namespace Chart.Local.System

attribute [local instance] ambientMetric ambientMeas baseMeas baseMetric baseBorel

variable (A : System)

private theorem weighted_aux {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (u : X → Polar → ℝ)
    (hu : Measurable (Function.uncurry u)) (hsec : ∀ x, Measurable (u x))
    (hb : ∀ x y, |u x y| ≤ 1) (w : X × X → ℂ)
    (hw : Measurable w) (hw1 : ∀ z, ‖w z‖ = 1) :
    Integrable (fun z : (X × X) × Arch => w z.1 * polarMoment (u z.1.1) (u z.1.2) z.2)
      ((ρ.prod ρ).prod volume) := by
  have hf : Measurable (fun z : (X × X) × Polar => u z.1.1 z.2) :=
    hu.comp (measurable_fst.fst.prodMk measurable_snd)
  have hg : Measurable (fun z : (X × X) × Polar => u z.1.2 z.2) :=
    hu.comp (measurable_fst.snd.prodMk measurable_snd)
  have hme := moment_measurable (f := fun p : X × X => u p.1) (g := fun p => u p.2) hf hg
  obtain ⟨M,hM,h⟩ := polar_bound
  have hi : Integrable (fun z : (X × X) × Arch => M z.2) ((ρ.prod ρ).prod volume) :=
    hM.comp_snd _
  refine hi.mono' ((hw.comp measurable_fst).mul hme).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul, hw1, one_mul]
  exact h _ _ (hsec _) (hsec _) (hb _) (hb _) _

theorem weighted_integrable (P : ProbabilityMeasure Marked) (i : Frequency) :
    Integrable (Function.uncurry (A.weighted P i)) ((A.law.prod A.law).prod volume) :=
  weighted_aux A.law (A.slice P) (A.slice_joint P) (A.slice_measurable P)
    (A.slice_bound P) (A.character i) (A.character_continuous i).measurable
    (fun _ => norm_digitWave _ _ _)

theorem moment_of_real {c : ℝ≥0} (h : RealFormula c) :
    A.Moment Frame.orthogonalLaw c := by
  intro P hp i
  have hi := A.weighted_integrable P i
  have hei : (∫ t, (∫ p, A.weighted P i p t ∂A.law.prod A.law).re) =
      (∫ t, ∫ p, A.weighted P i p t ∂A.law.prod A.law).re :=
    integral_re hi.integral_prod_right
  have hswap : (∫ t, ∫ p, A.weighted P i p t ∂A.law.prod A.law) =
      ∫ p, (∫ t, A.weighted P i p t) ∂A.law.prod A.law :=
    (integral_integral_swap hi).symm
  have he : (∫ p, (∫ t, A.weighted P i p t).re ∂A.law.prod A.law) =
      (∫ p, (∫ t, A.weighted P i p t) ∂A.law.prod A.law).re :=
    integral_re hi.integral_prod_left
  simp_rw [A.pair_weighted P hp]
  rw [hei, hswap, ← he, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  have hs := h _ _ (A.slice_measurable P b.1) (A.slice_measurable P b.2)
    (A.slice_bound P b.1) (A.slice_bound P b.2)
  dsimp only
  unfold weighted
  rw [integral_const_mul, hs]
  change (A.character i b * ((↑(c:ℝ) : ℂ) *
    (↑(A.product Frame.orthogonalLaw P b) : ℂ))).re = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The majorant is uniform in the congruence level and the marking. -/
theorem major_bound :
    A.Major (realConstant * Real.sqrt (2^20 * 2^21 * 2^20)) :=
  fun j W hw => Eventually.of_forall
    (A.cylinders.level_major (by positivity) A.operator_bound j W hw)

end Chart.Local.System

/-- An angular cap inequality implies the finite Borsuk obstruction.
No arithmetic, Fourier, regularity or finite-sampling hypotheses remain. -/
theorem quaternionic_order_five (hcap : Frame.ProjectiveCap) (k : ℕ) :
    Augment.Obstruction (44+k) (51+k) := by
  obtain ⟨A⟩ := Chart.Local.exists_system
  exact A.five normalization Frame.orthogonalLaw normalization_pos A.major_bound
    (Frame.cap_of_projective hcap)
    (A.inversion_of_moment _ normalization (A.moment_of_real real_inversion)) k

end FiniteBorsuk.Hurwitz
