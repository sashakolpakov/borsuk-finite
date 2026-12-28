import FiniteBorsuk.RealCancellation
import FiniteBorsuk.RealNine

/-!
# Pulling back a marked pair integral

Selecting both marks restricts the product law to the product of the
selected measures. Relative to the unmarked marginals its density is
the product of the two selection densities.
-/

noncomputable section

open MeasureTheory Filter Topology FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealTransfer.System

attribute [local instance] primeFact boolMetric ambientMetric ambientMeas

def wave (z : Param) (x y : Ambient) : ℂ :=
  z.1.val (x.2 ⬝ᵥ y.2) *
    Complex.exp (2 * Real.pi * Complex.I * z.2 * (realPart x ⬝ᵥ realPart y : ℝ))

theorem wave_continuous (z : Param) : Continuous (Function.uncurry (wave z)) :=
  ((frequency_continuous z.1).comp (continuous_fst.snd.dotProduct continuous_snd.snd)).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_realPart.comp continuous_fst).dotProduct
        (continuous_realPart.comp continuous_snd)))))

theorem wave_norm (z : Param) (x y : Ambient) : ‖wave z x y‖ = 1 := by
  simp [wave, frequency_norm, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

def signal (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) (x y : Ambient) : ℂ :=
  wave z x y * (density P x : ℂ) * (density P y : ℂ)

theorem signal_measurable (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) :
    Measurable (Function.uncurry (signal P z)) := by
  have h := Complex.continuous_ofReal.measurable.comp (density_measurable P)
  exact ((wave_continuous z).measurable.mul (h.comp measurable_fst)).mul (h.comp measurable_snd)

theorem signal_bound (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) (x y : Ambient) :
    ‖signal P z x y‖ ≤ 1 := by
  rw [signal, norm_mul, norm_mul, wave_norm, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (density_bounds P x).1, Real.norm_of_nonneg (density_bounds P y).1]
  exact (mul_le_of_le_one_right (density_bounds P x).1 (density_bounds P y).2).trans
    (density_bounds P x).2

/-- The clipped density gives exactly the selected law on all measurable sets. -/
private theorem selected_density {Y : Type*} [MeasurableSpace Y]
    (P : ProbabilityMeasure (Y × Bool)) :
    (P.map Prod.fst : Measure Y).withDensity
      (fun y => ENNReal.ofReal (density P y)) = selected P := by
  refine Eq.trans ?_ (Measure.withDensity_rnDeriv_eq _ _
    (Measure.absolutelyContinuous_of_le (selected_le P)))
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le (selected_le P)] with y hy
  have hb := ENNReal.toReal_mono ENNReal.one_ne_top (show _ ≤ (1 : ENNReal) from hy)
  rw [ENNReal.toReal_one] at hb
  rw [density, min_eq_left hb, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hy

private theorem selected_product (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) :
    (∫ p, wave z p.1 p.2 ∂(selected P).prod (selected P)) =
      ∫ p, signal P z p.1 p.2
        ∂(P.map Prod.fst : Measure Ambient).prod (P.map Prod.fst : Measure Ambient) := by
  let f (x : Ambient) := ENNReal.ofReal (density P x)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (density_measurable P)
  have hm : Measurable (fun p : Ambient × Ambient => f p.1 * f p.2) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [← selected_density P, prod_withDensity hf hf,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [f, ENNReal.toReal_mul, ENNReal.toReal_ofReal (density_bounds P _).1,
    Complex.real_smul, Complex.ofReal_mul, signal]
  ring

private theorem pair_wave (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) :
    pair (realKernel scale) P z =
      scale^2 * (∫ p, wave z p.1 p.2 ∂(selected P).prod (selected P)).re := by
  let B := {a : Ambient × Bool | a.2 = true}
  have hb : MeasurableSet B := measurable_snd (measurableSet_singleton true)
  have hp : MeasurePreserving Prod.fst ((P : Measure (Ambient × Bool)).restrict B)
      (selected P) := ⟨measurable_fst, rfl⟩
  have hpp := hp.prod hp
  rw [Measure.prod_restrict] at hpp
  let W := Function.uncurry (wave z)
  have hi : Integrable W ((selected P).prod (selected P)) :=
    Integrable.of_bound (wave_continuous z).aestronglyMeasurable 1
      (Eventually.of_forall fun p => (wave_norm z p.1 p.2).le)
  have hr : (∫ p, (W p).re ∂(selected P).prod (selected P)) =
      (∫ p, wave z p.1 p.2 ∂(selected P).prod (selected P)).re := integral_re hi
  have hm : Measurable (fun p => (W p).re) :=
    Complex.continuous_re.measurable.comp (wave_continuous z).measurable
  rw [← hr, ← hpp.map_eq, integral_map hpp.measurable.aemeasurable hm.aestronglyMeasurable,
    ← integral_const_mul, ← integral_indicator (hb.prod hb)]
  unfold pair
  apply integral_congr_ae
  filter_upwards with p
  change entry scale realPart Prod.snd z p.1 p.2 = _
  simp only [Set.indicator_apply, Set.mem_prod, B, Set.mem_ofPred_eq, entry,
    Prod.map_fst, Prod.map_snd, W, Function.uncurry, wave]

/-- Pull back the pair kernel along any parametrization with the required marginal. -/
theorem pair_pullback (P : ProbabilityMeasure (Ambient × Bool)) (z : Param)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {π : X → Ambient} (hp : MeasurePreserving π μ (P.map Prod.fst : Measure Ambient)) :
    pair (realKernel scale) P z =
      scale^2 * (∫ p, signal P z (π p.1) (π p.2) ∂μ.prod μ).re := by
  have h := hp.prod hp
  rw [pair_wave, selected_product, ← h.map_eq,
    integral_map (f := fun p : Ambient × Ambient => signal P z p.1 p.2)
      h.measurable.aemeasurable (signal_measurable P z).aestronglyMeasurable]
  rfl

end FiniteBorsuk.RealTransfer.System
