import FiniteBorsuk.RealSharpMajor

/-! The full complex character identity for finite subprobability
measures. The unrestricted product integral is with counting measure on
the reduced rational frequencies and Lebesgue measure on ℝ. We include
the first limit with a moving arc mask and the unmasked passage. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped Classical
namespace FiniteBorsuk.RealSharp.System.Series
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] primeFact ambientMetric ambientMeas

abbrev law := (Measure.count : Measure GlobalFrequency).prod (volume : Measure ℝ)

def kernel (P : FiniteMeasure Ambient) (z : Param) : ℂ :=
  ∫ x, wave z x.1 x.2 ∂(P : Measure Ambient).prod (P : Measure Ambient)

/-- Absolute convergence and vanishing of the whole complex integral. -/
def Zero (P : FiniteMeasure Ambient) : Prop :=
  Integrable (kernel P) law ∧ (∫ z, kernel P z ∂law) = 0

theorem Zero.explicit {P : FiniteMeasure Ambient} (h : Zero P) :
    Summable (fun χ => ∫ t, ‖kernel P (χ,t)‖) ∧
    (∑' χ, ∫ t, kernel P (χ,t)) = 0 := by
  constructor
  · have hi := integrable_count_iff.mp h.1.norm.integral_prod_left
    exact hi.congr fun χ => Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)
  · have he := h.2
    rw [integral_prod _ h.1,integral_countable h.1.integral_prod_left] at he
    simpa [measureReal_def] using he

theorem kernel_measurable (P : FiniteMeasure Ambient) : Measurable (kernel P) := by
  apply measurable_from_prod_countable_right
  intro χ
  let f (t : ℝ) (p : Ambient × Ambient) := wave (χ,t) p.1 p.2
  have hc : Continuous (Function.uncurry f) := by
    change Continuous (fun z : ℝ × Ambient × Ambient =>
      χ.val (z.2.1.2 ⬝ᵥ z.2.2.2) * Complex.exp (2*Real.pi*Complex.I*z.1*
        (realPart z.2.1 ⬝ᵥ realPart z.2.2 : ℝ)))
    exact ((frequency_continuous χ).comp
      (continuous_snd.fst.snd.dotProduct continuous_snd.snd.snd)).mul
        (Complex.continuous_exp.comp ((continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp ((continuous_realPart.comp continuous_snd.fst).dotProduct
            (continuous_realPart.comp continuous_snd.snd)))))
  exact (hc.measurable.stronglyMeasurable.integral_prod_right (f := f)
    (ν := (P : Measure Ambient).prod (P : Measure Ambient))).measurable

theorem zero_measure : Zero (0 : FiniteMeasure Ambient) := by
  have : kernel (0 : FiniteMeasure Ambient) = 0 := by funext; simp [kernel]
  simp [Zero,this]

local instance ambient_nonempty : Nonempty Ambient := ⟨(toCube 0,0)⟩

private theorem product_normalize (P : FiniteMeasure Ambient) :
    P.prod P = (P.mass * P.mass) • (P.normalize.prod P.normalize).toFiniteMeasure := by
  have he : (P : Measure Ambient) = P.mass • (P.normalize : Measure Ambient) :=
    congrArg (fun M : FiniteMeasure Ambient => (M : Measure Ambient)) P.self_eq_mass_smul_normalize
  apply Subtype.ext
  change (P : Measure Ambient).prod (P : Measure Ambient) =
    (P.mass * P.mass) • (P.normalize : Measure Ambient).prod (P.normalize : Measure Ambient)
  rw [he,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]

theorem kernel_tendsto {P : ℕ → FiniteMeasure Ambient} {Q : FiniteMeasure Ambient}
    (hP : Tendsto P atTop (𝓝 Q)) (hQ : Q ≠ 0) (z : Param) :
    Tendsto (fun n => kernel (P n) z) atTop (𝓝 (kernel Q z)) := by
  have hp := FiniteMeasure.tendsto_normalize_of_tendsto hP hQ
  have ht := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hp.prodMk_nhds hp))
  have hl : Tendsto (fun n => (P n).prod (P n)) atTop (𝓝 (Q.prod Q)) := by
    simp only [product_normalize]
    exact (hP.mass.mul hP.mass).smul ht
  let g : BoundedContinuousFunction (Ambient × Ambient) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨Function.uncurry (wave z),wave_continuous z⟩
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hl g

theorem pass {P : ℕ → FiniteMeasure Ambient} {Q : FiniteMeasure Ambient}
    (hP : Tendsto P atTop (𝓝 Q)) {a : ℕ → Param → ℂ}
    (ha : ∀ z, Tendsto (fun n => a n z) atTop (𝓝 1))
    (hm : ∀ n, Measurable (a n)) {B : Param → ℝ} (hb : Integrable B law)
    (hB : ∀ n z, ‖a n z * kernel (P n) z‖ ≤ B z)
    (hz : ∀ n, (∫ z, a n z * kernel (P n) z ∂law) = 0) : Zero Q := by
  by_cases hQ : Q = 0
  · rw [hQ]; exact zero_measure
  have ht (z) : Tendsto (fun n => a n z * kernel (P n) z) atTop (𝓝 (kernel Q z)) := by
    simpa using (ha z).mul (kernel_tendsto hP hQ z)
  refine ⟨hb.mono' (kernel_measurable _).aestronglyMeasurable
    (Eventually.of_forall fun z => le_of_tendsto (ht z).norm
      (Eventually.of_forall fun n => hB n z)),?_⟩
  have h := tendsto_integral_of_dominated_convergence B
    (fun n => ((hm n).mul (kernel_measurable (P n))).aestronglyMeasurable) hb
    (fun n => Eventually.of_forall (hB n)) (Eventually.of_forall ht)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (hz n).symm))

end FiniteBorsuk.RealSharp.System.Series
