import FiniteBorsuk.RealSharpAveraging
import FiniteBorsuk.RealSharpAngular
import FiniteBorsuk.RealSharpCombine
import LeanShadow.IncidenceDensityRecovery

/-!
# Specialization to the real arithmetic chart and real sphere

The outstanding Fourier inversion is an equality of integrals for
each finite congruence cutoff. The hypotheses contain no independence
bound, cap inequality or estimate on the mass of a neighborhood.
-/

noncomputable section
open MeasureTheory Filter ShadowVerification ShadowVerification.Spherical
open FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] primeFact

theorem zero_incidence_alpha (a b : Angle) (hab : inner ℝ (a : Eucl) (b : Eucl) = 0)
    (A : Set Angle) (hA : MeasurableSet A)
    (hz : OrthogonalIncidence.measure a b (A ×ˢ A) = 0) :
    area volume A ≤ alpha d := by
  have h := IncidenceRecovery.representatives_avoid a b hab A A hA hA hz
  have hm := HaarDensity.representative_measurable A hA
  rw [← HaarDensity.representative_area volume A hA a]
  exact le_csSup (areas_bddAbove d) ⟨_,hm,h,rfl⟩

/-- The radial mass function g need only vanish where the incidence
profile f vanishes. They can use different equivalent radial densities. -/
theorem radial_alpha_bound (a b : Angle) (hab : inner ℝ (a : Eucl) (b : Eucl) = 0)
    {f g : Angle → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hg : Integrable g (probability volume))
    (hle : ∀ x, g x ≤ 1) (hs : ∀ x, f x = 0 → g x = 0)
    (hi : Integrable (fun p : Angle × Angle => f p.1 * f p.2) (OrthogonalIncidence.measure a b))
    (hz : ∫ p : Angle × Angle, f p.1 * f p.2 ∂(OrthogonalIncidence.measure a b) = 0) :
    (∫ x, g x ∂(probability volume)) ≤ alpha d := by
  let A := {x | 0 < f x}
  have hm : MeasurableSet A := measurableSet_lt measurable_const hf
  have h0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun p : Angle × Angle => mul_nonneg (hn p.1) (hn p.2)) hi).mp hz
  have hz' : OrthogonalIncidence.measure a b (A ×ˢ A) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h0)
    intro p hp
    exact (mul_pos (show 0 < f p.1 from hp.1) (show 0 < f p.2 from hp.2)).ne'
  apply le_trans _ (zero_incidence_alpha a b hab A hm hz')
  rw [area, ← integral_indicator_one hm]
  apply integral_mono hg ((integrable_const (1 : ℝ)).indicator hm)
  intro x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    exact hle x
  · rw [Set.indicator_of_notMem hx, hs x (le_antisymm (not_lt.mp hx) (hn x))]



variable (A : System d) [MeasurableSpace A.Params] [BorelSpace A.Params]
    {T : Type*} [MeasurableSpace T]

/-- The two radial averages come from the same measurable density.
The inversion constant is absorbed in the normalization of ν. -/
structure Inversion (ν : Measure T) (k : T → ℝ) (mass : ℝ) where
  cut : ℕ → Set T
  measurable : ∀ j, MeasurableSet (cut j)
  exhaust : ∀ᵐ t ∂ν, ∀ᶠ j in atTop, t ∈ cut j
  integrable : Integrable k ν
  a : Angle
  b : Angle
  orth : inner ℝ (a : Eucl) (b : Eucl) = 0
  density : Mark A (Angle × ℝ)
  radial : ProbabilityMeasure ℝ
  incident : ProbabilityMeasure ℝ
  ac : (radial : Measure ℝ) ≪ (incident : Measure ℝ)
  identity : ∀ j,
    let f := density.fiber (incident : Measure ℝ)
    (∑ r : Frequency j, A.characterIntegral (f.left.pairs f.right
      (OrthogonalIncidence.measure a b)) r) =
      ∫ t, (cut j).indicator k t ∂ν
  mass_eq : mass = ∫ u, (density.fiber (radial : Measure ℝ)).average
      (probability (volume : Measure Eucl)) u ∂A.law

variable {A} {ν : Measure T} {k : T → ℝ} {mass : ℝ}

def Inversion.incidence (I : A.Inversion ν k mass) :
    Incidence ν k A.η 0 A.law mass (alpha d) := by
  let f := I.density.fiber (I.incident : Measure ℝ)
  let g := I.density.fiber (I.radial : Measure ℝ)
  let μ := probability (volume : Measure Eucl)
  let κ := OrthogonalIncidence.measure I.a I.b
  refine f.left.incidence_data f.right (κ := κ) I.cut I.measurable I.exhaust I.integrable
    (fun j => (f.left.character_sum f.right κ j).symm.trans (I.identity j))
    _ (g.average_int μ) I.mass_eq ?_
  apply Eventually.of_forall
  intro u hz
  exact radial_alpha_bound I.a I.b I.orth
    (f := fun x => f.eval (u,x)) (g := fun x => g.eval (u,x))
    (f.measurable.comp (measurable_const.prodMk measurable_id))
    (fun _ => (f.bounds _).1) (g.section_int μ u) (fun _ => (g.bounds _).2)
    (fun x => I.density.fiber_zero _ _ I.ac (u,x)) (f.left.product_int f.right κ u) hz

end FiniteBorsuk.RealSharp.System

end

/-!
# From per-character inversion to the finite upper bound

In this version the parameter laws, the compactification map and the
Fourier kernels are fixed before selecting a limit. The mark of the
limit is its Radon–Nikodym density pulled back along the map. We use
counting measure on the union of the finite character groups and
Lebesgue measure on the real frequency line.
-/

noncomputable section
open MeasureTheory Filter ShadowVerification ShadowVerification.Spherical
open FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] primeFact boolMetric

variable {A : System d} [MeasurableSpace A.Params] [BorelSpace A.Params]
  {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/- The boxes hypothesis includes convergence of unmarked samples,
identification of individual matrix entries and the estimate at each limiting law.
The finite minor arc estimate, dissection and vanishing edge count are derived.
The last identity is required separately for each individual character.
The positive real normalization constant can be included in K. -/
theorem real_from_formula
    (L : Lists Y (IV d)) (hv : ∀ j r i, L.vector j r i ≠ 0)
    {K : Spectrum → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    {μ : ProbabilityMeasure Y}
    (H : Boxes L K μ)
    (a b : Angle) (ho : inner ℝ (a : Eucl) (b : Eucl) = 0)
    (ρ σ : ProbabilityMeasure ℝ) (hac : (ρ : Measure ℝ) ≪ (σ : Measure ℝ))
    {π : A.Params × Angle × ℝ → Y} (hπ : MeasurePreserving π (A.polarLaw ρ) (μ : Measure Y))
    (formula : ∀ P : ProbabilityMeasure (Y × Bool), P.map Prod.fst = μ →
      ∀ j, ∀ r : Frequency j,
        let f := (profile P hπ.measurable).fiber (σ : Measure ℝ)
        A.characterIntegral (f.left.pairs f.right (OrthogonalIncidence.measure a b)) r =
          ∫ x : ℝ, pair K P (embedFrequency j r, x))
    : Nonempty (Inputs L (fun x y => dot x y ≠ 0) (alpha d) Spectrum A.Params A.Params) := by
  obtain ⟨h⟩ := H.build hv
  refine ⟨⟨Measure.count.prod volume, K, μ, h, A.η, fun _ => inferInstance, 0, A.law,
    inferInstance, A.neighborhood_mass, ?_⟩⟩
  intro P hP
  have hp : MeasurePreserving π (A.polarLaw ρ) (P.map Prod.fst : Measure Y) := hP.symm ▸ hπ
  refine ⟨Inversion.incidence (A := A) ?_⟩
  refine ⟨fun j => Prod.fst ⁻¹' cutoff j, fun j => measurable_fst (cutoff_measurable j),
    Eventually.of_forall fun z => eventually_cutoff z.1, H.last_integrable P hP, a, b, ho,
    profile P hπ.measurable, ρ, σ, hac, ?_, profile_mass P hp⟩
  intro j
  exact (Finset.sum_congr rfl fun r _ => formula P hP j r).trans
    (spectral_sum volume (pair K P) (H.last_integrable P hP) j)

end FiniteBorsuk.RealSharp.System

end

noncomputable section
open MeasureTheory Filter Topology ShadowVerification
open FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

attribute [local instance] primeFact boolMetric ambientMetric ambientMeas
  residueTopology residueDiscrete digitsMetric digitsOpen

variable (A : System d) [MeasurableSpace A.Params] [BorelSpace A.Params]

/-- Real inversion for a single arithmetic character, without any
summation over denominators. -/
def Formula : Prop :=
  ∀ P : ProbabilityMeasure (Ambient × Bool), P.map Prod.fst = A.target (radii (d-1)) →
    ∀ j, ∀ r : Frequency j,
      let f := (profile P A.continuous_chartPoint.measurable).fiber (radii (d-2) : Measure ℝ)
      A.characterIntegral (f.left.pairs f.right
        (OrthogonalIncidence.measure (axis 0) (axis 1))) r =
        ∫ x : ℝ, pair (realKernel scale) P (embedFrequency j r, x)

/-- All other inputs of the transfer are provided. -/
theorem upper_of_analytic (hr : A.Riemann) (hm : A.Major) (hi : A.Formula) :
    sInf (ratios d) ≤ alpha d := by
  obtain ⟨D, hD⟩ := hm
  have h := A.boxes scale_pos.le (A.level (radii (d-1)))
    (fun j => tendsto_of_digit_limits (D := Cube) (hr j))
    (A.congruence_limit (radii (d-1))) hD
  obtain ⟨H⟩ := real_from_formula A.lists A.nonzero h (axis 0) (axis 1) axes_orthogonal
    (radii (d-1)) (radii (d-2)) (radii_ac _ _) (A.chart_preserving (radii (d-1))) hi
  exact A.upper H (alpha_nonneg _)

end FiniteBorsuk.RealSharp.System
end

/-!
# Inversion for arbitrary marked laws from a scalar shell identity

The scalar identity only uses two functions of direction and radius.
Plancherel gives an integrable majorant independent of the parameters,
so we may integrate over the chart *after* performing real inversion.
-/

noncomputable section
open MeasureTheory Filter Topology ShadowVerification ShadowVerification.Spherical
open FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

attribute [local instance] primeFact boolMetric ambientMetric ambientMeas

local instance : SFinite angularLaw := by
  unfold angularLaw
  infer_instance

abbrev ShellVar := Angle × ℝ
abbrev Observable := ShellVar → ℝ

def moment (f g : Observable) (t : ℝ) : ℂ :=
  ∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
    (f x : ℂ) * (g y : ℂ) ∂angularLaw ∂angularLaw

def incidenceMoment (f g : Observable) : ℝ :=
  ∫ p, (∫ r, f (p.1,r) ∂(radii (d-2) : Measure ℝ)) *
    (∫ s, g (p.2,s) ∂(radii (d-2) : Measure ℝ))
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
  refine ⟨fun t => C * (1 + ‖t‖)^(-(d:ℝ)/2), ?_, ?_⟩
  · rw [neg_div]
    exact (integrable_one_add_norm (μ := (volume : Measure ℝ))
      (show (Module.finrank ℝ ℝ : ℝ) < d / 2 by
        have hd : (7:ℝ) ≤ d := by exact_mod_cast d_ge
        norm_num
        linarith)).const_mul C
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

variable (A : System d) [MeasurableSpace A.Params] [BorelSpace A.Params]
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

theorem pair_moments (hP : P.map Prod.fst = A.target (radii (d-1))) {j : ℕ} (r : Frequency j)
    (t : ℝ) : pair (realKernel scale) P (embedFrequency j r,t) =
      scale^2 * (∫ p, A.weightedMoment P r p t ∂A.law.prod A.law).re := by
  have hp : MeasurePreserving A.chartPoint (A.law.prod angularLaw)
      (P.map Prod.fst : Measure Ambient) := hP.symm ▸ A.chart_preserving (radii (d-1))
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

end FiniteBorsuk.RealSharp.System
end

/-!
# Finite transfer for all real orders at least seven

The latitude density and radial Fourier inversion evaluate the scalar
moment on the shell. This supplies the last analytic identity needed
for the transfer. The conclusions have no analytic hypotheses.
-/

noncomputable section
open MeasureTheory Filter Topology ShadowVerification
open scoped Classical

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

private theorem integrate_radii (f g : Observable) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) :
    (∫ r : ℝ × ℝ, ∫ p, f (p.1,r.1) * g (p.2,r.2)
      ∂OrthogonalIncidence.measure (axis 0) (axis 1)
      ∂(radii (d-2) : Measure ℝ).prod (radii (d-2) : Measure ℝ)) = incidenceMoment f g := by
  let F (z : (ℝ × ℝ) × Angle × Angle) := f (z.2.1,z.1.1) * g (z.2.2,z.1.2)
  have hm : Measurable F :=
    (hf.comp (measurable_snd.fst.prodMk measurable_fst.fst)).mul
      (hg.comp (measurable_snd.snd.prodMk measurable_fst.snd))
  have hi : Integrable F (((radii (d-2) : Measure ℝ).prod (radii (d-2) : Measure ℝ)).prod
      (OrthogonalIncidence.measure (axis 0) (axis 1))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, F, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 _)).trans (hg1 _)
  refine (integral_prod F hi).symm.trans ((integral_prod_symm F hi).trans ?_)
  exact integral_congr_ae (Eventually.of_forall fun p =>
    integral_prod_mul (fun r => f (p.1,r)) (fun r => g (p.2,r)))

theorem moment_formula : MomentFormula := by
  intro f g hf hg hf1 hg1
  let H (z : ℝ × ℝ × ℝ) := angularAverage (fun x => f (x,z.1)) (fun y => g (y,z.2.1)) z.2.2
  have he : moment f g = oscillatory H := funext (angular_oscillation f g hf hg hf1 hg1)
  have hfm (r : ℝ) : Measurable (fun x => f (x,r)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hgm (s : ℝ) : Measurable (fun y => g (y,s)) :=
    hg.comp (measurable_id.prodMk measurable_const)
  have hc (r s : ℝ) : Continuous (fun a => H (r,s,a)) :=
    angularAverage_continuous (hfm r) (hgm s) (fun _ => hf1 _) (fun _ => hg1 _)
  have hb (z : ℝ × ℝ × ℝ) : |H z| ≤ 1 :=
    angularAverage_bound (hfm z.1) (hgm z.2.1) (fun _ => hf1 _) (fun _ => hg1 _) _
  have hi : Integrable (oscillatory H) := he ▸ moment_integrable hf hg hf1 hg1
  rw [he, radial_inversion H (angularAverage_measurable hf hg) hb hc hi]
  rw [integral_complex_ofReal]
  apply congrArg Complex.ofReal
  refine Eq.trans ?_ (integrate_radii f g hf hg hf1 hg1)
  exact integral_congr_ae (Eventually.of_forall fun p =>
    angularAverage_zero (hfm p.1) (hgm p.2) (fun _ => hf1 _) (fun _ => hg1 _))

end FiniteBorsuk.RealSharp.System

namespace FiniteBorsuk.RealSharp

/-- Theorem 3. Rational lines are represented by finite families of
integer vectors with no real proportionalities between distinct elements.
The angular supremum is over measurable pointwise independent subsets
of the sphere. The proof needs neither cap optimality nor a cap formula. -/
theorem finite_transfer (n : ℕ) [NeZero n] (hn : 7 ≤ n) :
    sInf (ratios n) = alpha n := by
  refine le_antisymm ?_ (lower_bound n)
  letI : Dimension := ⟨n,hn⟩
  let A : System d := Classical.choice (RealTransfer.exists_system d_ge)
  let _ : MeasurableSpace A.Params := borel _
  let _ : BorelSpace A.Params := ⟨rfl⟩
  exact System.upper_of_analytic A (System.riemann_proved A) (System.major_proved A)
    (System.formula_from_moments A System.moment_formula)

end FiniteBorsuk.RealSharp
end
