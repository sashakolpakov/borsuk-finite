import FiniteBorsuk.RealRepack
import FiniteBorsuk.RealPullback
import FiniteBorsuk.RealDecay

/-!
# Inversion for arbitrary marked laws from a scalar shell identity

The scalar identity only uses two functions of direction and radius.
Plancherel gives an integrable majorant independent of the parameters,
so we may integrate over the chart *after* performing real inversion.
-/

noncomputable section
open MeasureTheory Filter Topology ShadowVerification ShadowVerification.Spherical
open FiniteBorsuk.RealCap FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealTransfer.System

attribute [local instance] primeFact boolMetric ambientMetric ambientMeas

local instance : SFinite angularLaw := by
  unfold angularLaw
  infer_instance

abbrev ShellVar := S × ℝ
abbrev Observable := ShellVar → ℝ

def moment (f g : Observable) (t : ℝ) : ℂ :=
  ∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
    (f x : ℂ) * (g y : ℂ) ∂angularLaw ∂angularLaw

def incidenceMoment (f g : Observable) : ℝ :=
  ∫ p, (∫ r, f (p.1,r) ∂(radii 7 : Measure ℝ)) *
    (∫ s, g (p.2,s) ∂(radii 7 : Measure ℝ))
    ∂OrthogonalIncidence.measure (axis 0) (axis 1)

def MomentFormula : Prop :=
  ∀ (f g : Observable), Measurable f → Measurable g →
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    (scale : ℂ)^2 * (∫ t, moment f g t) = (incidenceMoment f g : ℂ)

private theorem measurable_averages {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
    (ν : Measure B) [SFinite ν] (u : B → B → ℝ)
    (hu : Measurable (Function.uncurry u))
    {f g : X → B → ℝ} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : X × ℝ => ∫ y, ∫ x,
      Complex.exp (2 * Real.pi * Complex.I * p.2 * (u x y : ℝ)) *
      (f p.1 x : ℂ) * (g p.1 y : ℂ) ∂ν ∂ν) := by
  let F (z : ((X × ℝ) × B) × B) :=
    Complex.exp (2 * Real.pi * Complex.I * z.1.1.2 * (u z.2 z.1.2 : ℝ)) *
      (f z.1.1.1 z.2 : ℂ) * (g z.1.1.1 z.1.2 : ℂ)
  have hfm : Measurable (fun z : ((X × ℝ) × B) × B => f z.1.1.1 z.2) :=
    hf.comp (measurable_fst.fst.fst.prodMk measurable_snd)
  have hgm : Measurable (fun z : ((X × ℝ) × B) × B => g z.1.1.1 z.1.2) :=
    hg.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)
  have hd : Measurable (fun z : ((X × ℝ) × B) × B => u z.2 z.1.2) :=
    hu.comp (measurable_snd.prodMk measurable_fst.snd)
  have h : Measurable F :=
    (Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        measurable_fst.fst.snd)).mul (Complex.continuous_ofReal.measurable.comp hd))).mul
      (Complex.continuous_ofReal.measurable.comp hfm) |>.mul
      (Complex.continuous_ofReal.measurable.comp hgm)
  let G (p : (X × ℝ) × B) := ∫ x, F (p,x) ∂ν
  have hG : StronglyMeasurable G :=
    h.stronglyMeasurable.integral_prod_right (f := fun p x => F (p,x)) (ν := ν)
  exact (hG.integral_prod_right (f := fun p y => G (p,y)) (ν := ν)).measurable

theorem moment_measurable {X : Type*} [MeasurableSpace X]
    {f g : X → Observable} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : X × ℝ => moment (f z.1) (g z.1) z.2) := by
  have h : Measurable (fun p : ShellVar × ShellVar => pointOf p.1 ⬝ᵥ pointOf p.2) :=
    ((pointOf_continuous.comp continuous_fst).dotProduct
      (pointOf_continuous.comp continuous_snd)).measurable
  exact measurable_averages angularLaw (fun x y => pointOf x ⬝ᵥ pointOf y) h hf hg

theorem moment_bound :
    ∃ M : ℝ → ℝ, Integrable M ∧ ∀ (f g : Observable), Measurable f → Measurable g →
      (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) → ∀ t, ‖moment f g t‖ ≤ M t := by
  obtain ⟨C,_,h⟩ := real_decay
  refine ⟨fun t => C * (1 + ‖t‖)^(-(9:ℝ)/2), ?_, ?_⟩
  · rw [neg_div]
    exact (integrable_one_add_norm (μ := (volume : Measure ℝ))
      (show (Module.finrank ℝ ℝ : ℝ) < 9 / 2 by norm_num)).const_mul C
  · intro f g hf hg hf1 hg1 t
    exact h t (fun x => (f x : ℂ)) (fun y => (g y : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) (Complex.continuous_ofReal.measurable.comp hg)
      (fun x => by simpa using hf1 x) (fun y => by simpa using hg1 y)

theorem moment_integrable {f g : Observable} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) : Integrable (moment f g) := by
  obtain ⟨M,hM,h⟩ := moment_bound
  have hf' : Measurable (fun p : ℝ × ShellVar => f p.2) := hf.comp measurable_snd
  have hg' : Measurable (fun p : ℝ × ShellVar => g p.2) := hg.comp measurable_snd
  have hh := moment_measurable (f := fun _ : ℝ => f) (g := fun _ => g) hf' hg'
  have hm := hh.comp (measurable_id.prodMk (measurable_id (α := ℝ)))
  exact hM.mono' hm.aestronglyMeasurable (Eventually.of_forall (h f g hf hg hf1 hg1))

variable (A : System 9) [MeasurableSpace A.Params] [BorelSpace A.Params]
  (P : ProbabilityMeasure (Ambient × Bool))

def sectionMark (b : A.Params) (x : ShellVar) := density P (A.chartPoint (b,x))

theorem section_measurable (b : A.Params) : Measurable (A.sectionMark P b) :=
  (density_measurable P).comp (A.continuous_chartPoint.measurable.comp
    (measurable_const.prodMk measurable_id))

omit [MeasurableSpace A.Params] [BorelSpace A.Params] in
theorem section_bound (b : A.Params) (x : ShellVar) : |A.sectionMark P b x| ≤ 1 := by
  unfold sectionMark
  rw [abs_of_nonneg (density_bounds _ _).1]
  exact (density_bounds _ _).2

def weightedMoment {j : ℕ} (r : Frequency j) (p : A.Params × A.Params) (t : ℝ) :=
  A.character r p.1 p.2 * moment (A.sectionMark P p.1) (A.sectionMark P p.2) t

theorem weighted_integrable {j : ℕ} (r : Frequency j) :
    Integrable (Function.uncurry (A.weightedMoment P r)) ((A.law.prod A.law).prod volume) := by
  have hm := (density_measurable P).comp A.continuous_chartPoint.measurable
  have hme := moment_measurable (f := fun p : A.Params × A.Params => A.sectionMark P p.1)
    (g := fun p => A.sectionMark P p.2)
    (hm.comp (measurable_fst.fst.prodMk measurable_snd))
    (hm.comp (measurable_fst.snd.prodMk measurable_snd))
  obtain ⟨M,hM,h⟩ := moment_bound
  have hi : Integrable (fun z : (A.Params × A.Params) × ℝ => M z.2)
      ((A.law.prod A.law).prod volume) := hM.comp_snd _
  refine hi.mono' (((A.character_measurable r).comp measurable_fst).mul
    hme).aestronglyMeasurable (Eventually.of_forall ?_)
  intro z
  change ‖A.weightedMoment P r z.1 z.2‖ ≤ _
  rw [weightedMoment, norm_mul, character, phase_norm, one_mul]
  exact h _ _ (A.section_measurable P z.1.1) (A.section_measurable P z.1.2)
    (A.section_bound P z.1.1) (A.section_bound P z.1.2) z.2

omit [MeasurableSpace A.Params] [BorelSpace A.Params] in
theorem character_chart {j : ℕ} (r : Frequency j) (b c : A.Params) :
    (embedFrequency j r).val (A.chartVector b ⬝ᵥ A.chartVector c) = A.character r b c := by
  change phase r _ = phase r _
  apply congrArg (phase r)
  funext p
  simp only [chartResidue, chartVector, dotProduct, Finset.sum_apply, Pi.mul_apply]

private theorem split_signal_chart {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (z : Param) {v : X × Y → Ambient} (hv : Measurable v) :
    (∫ p, signal P z (v p.1) (v p.2) ∂(μ.prod ν).prod (μ.prod ν)) =
      ∫ p, ∫ y, ∫ x, signal P z (v (p.1,x)) (v (p.2,y)) ∂ν ∂ν ∂μ.prod μ := by
  have hm := (signal_measurable P z).comp
    ((hv.comp (measurable_fst (β := X × Y))).prodMk (hv.comp measurable_snd))
  exact split_pair μ ν (fun p => signal P z (v p.1) (v p.2)) hm
    (fun p => signal_bound P z (v p.1) (v p.2))

theorem pair_moments (hP : P.map Prod.fst = A.target (radii 8)) {j : ℕ} (r : Frequency j)
    (t : ℝ) : pair (realKernel scale) P (embedFrequency j r,t) =
      scale^2 * (∫ p, A.weightedMoment P r p t ∂A.law.prod A.law).re := by
  have hp : MeasurePreserving A.chartPoint (A.law.prod angularLaw)
      (P.map Prod.fst : Measure Ambient) := hP.symm ▸ A.chart_preserving (radii 8)
  let z : Param := (embedFrequency j r,t)
  have hs := split_signal_chart P A.law angularLaw z hp.measurable
  rw [pair_pullback P z hp]
  refine congrArg (fun x : ℂ => scale^2 * x.re) (hs.trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change (∫ y, ∫ x, (embedFrequency j r).val (A.chartVector p.1 ⬝ᵥ A.chartVector p.2) *
    Complex.exp (2 * Real.pi * Complex.I * t * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
      (A.sectionMark P p.1 x : ℂ) * (A.sectionMark P p.2 y : ℂ) ∂angularLaw ∂angularLaw) = _
  simp only [A.character_chart, weightedMoment, moment, mul_assoc, integral_const_mul]

theorem formula_from_moments (h : MomentFormula) : A.Formula := by
  intro Q hQ j r
  have hi := A.weighted_integrable Q r
  have hei : (∫ t, (∫ p, A.weightedMoment Q r p t ∂A.law.prod A.law).re) =
      (∫ t, ∫ p, A.weightedMoment Q r p t ∂A.law.prod A.law).re :=
    integral_re hi.integral_prod_right
  have hswap : (∫ t, ∫ p, A.weightedMoment Q r p t ∂A.law.prod A.law) =
      ∫ p, (∫ t, A.weightedMoment Q r p t) ∂A.law.prod A.law :=
    (integral_integral_swap hi).symm
  have he : (∫ p, (∫ t, A.weightedMoment Q r p t).re ∂A.law.prod A.law) =
      (∫ p, (∫ t, A.weightedMoment Q r p t) ∂A.law.prod A.law).re :=
    integral_re hi.integral_prod_left
  simp only [A.pair_moments Q hQ]
  rw [integral_const_mul, hei, hswap, ← he, ← integral_const_mul]
  unfold characterIntegral
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change (A.character r p.1 p.2).re *
      incidenceMoment (A.sectionMark Q p.1) (A.sectionMark Q p.2) =
      scale ^ 2 * (∫ t, A.weightedMoment Q r p t).re
  have hs := h _ _ (A.section_measurable Q p.1) (A.section_measurable Q p.2)
    (A.section_bound Q p.1) (A.section_bound Q p.2)
  unfold weightedMoment
  rw [integral_const_mul]
  calc
    _ = (A.character r p.1 p.2 *
        (incidenceMoment (A.sectionMark Q p.1) (A.sectionMark Q p.2) : ℂ)).re := by simp
    _ = _ := by
      rw [← hs, mul_left_comm, ← Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end FiniteBorsuk.RealTransfer.System
