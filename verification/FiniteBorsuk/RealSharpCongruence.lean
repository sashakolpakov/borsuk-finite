import FiniteBorsuk.RealSharpLimits

/-! The second limit for arbitrary finite submeasures of the congruence
laws. Each submeasure can be marked, so the uniform two-variable estimate
applies without any regularity requirement on its density. -/

noncomputable section
open MeasureTheory Filter Set Topology FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealSharp.System.Series
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System

attribute [local instance] boolMetric

section
variable {X : Type*} [MeasurableSpace X]

/-- Complete a dominated measure to a marked probability law. -/
theorem lift_selected {μ : ProbabilityMeasure X} {ν : FiniteMeasure X}
    (h : (ν : Measure X) ≤ (μ : Measure X)) :
    ∃ P : ProbabilityMeasure (X × Bool), P.map Prod.fst = μ ∧ selected P = ν := by
  let f (b : Bool) (x : X) := (x,b)
  have hf (b) : Measurable (f b) := measurable_id.prodMk measurable_const
  let R : Measure X := (μ : Measure X) - (ν : Measure X)
  let M := R.map (f false) + (ν : Measure X).map (f true)
  have hm : M.map Prod.fst = (μ : Measure X) := by
    unfold M
    rw [Measure.map_add _ _ measurable_fst,
      Measure.map_map measurable_fst (hf false),Measure.map_map measurable_fst (hf true)]
    change R.map id + (ν : Measure X).map id = _
    rw [Measure.map_id,Measure.map_id]
    exact Measure.sub_add_cancel_of_le h
  have hprob : IsProbabilityMeasure M := by
    constructor
    have hh := congrArg (fun m : Measure X => m univ) hm
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using hh
  let P : ProbabilityMeasure (X × Bool) := ⟨M,hprob⟩
  refine ⟨P,Subtype.ext hm,?_⟩
  ext s hs
  rw [selected,Measure.map_apply measurable_fst hs,Measure.restrict_apply (measurable_fst hs)]
  let U := Prod.fst ⁻¹' s ∩ {p : X × Bool | p.2 = true}
  have hu : MeasurableSet U := (measurable_fst hs).inter (measurable_snd
    (measurableSet_singleton true))
  change M U = _
  unfold M
  rw [Measure.add_apply,Measure.map_apply (hf false) hu,
    Measure.map_apply (hf true) hu]
  have h₀ : f false ⁻¹' U = ∅ := by ext; simp [f,U]
  have h₁ : f true ⁻¹' U = s := by ext; simp [f,U]
  rw [h₀,h₁,measure_empty,zero_add]

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]

private theorem lift_test (P : ProbabilityMeasure (X × Bool))
    (g : BoundedContinuousFunction X ℝ) :
    (∫ x, g x ∂selected P) = ∫ p, weight X p * g p.1 ∂(P : Measure (X × Bool)) := by
  let B := {p : X × Bool | p.2 = true}
  have hb : MeasurableSet B := measurable_snd (measurableSet_singleton true)
  rw [selected, integral_map measurable_fst.aemeasurable
    g.continuous.measurable.aestronglyMeasurable,← integral_indicator hb]
  apply integral_congr_ae
  filter_upwards with p
  change B.indicator (fun z => g z.1) p = (if p.2 then 1 else 0) * g p.1
  by_cases h : p.2 = true <;> simp [indicator,B,h]

/-- Domination survives weak convergence on both sides. -/
theorem limit_le {R : ℕ → ProbabilityMeasure X} {P : ℕ → FiniteMeasure X}
    {μ : ProbabilityMeasure X} {Q : FiniteMeasure X}
    (hR : Tendsto R atTop (𝓝 μ)) (hP : Tendsto P atTop (𝓝 Q))
    (h : ∀ n, (P n : Measure X) ≤ (R n : Measure X)) :
    (Q : Measure X) ≤ (μ : Measure X) := by
  choose T hT hs using fun n => lift_selected (h n)
  obtain ⟨V,φ,hφ,hV⟩ := CompactSpace.tendsto_subseq T
  have hm : V.map Prod.fst = μ := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hV continuous_fst
    simp only [Function.comp_apply,hT] at ht
    exact tendsto_nhds_unique ht (hR.comp hφ.tendsto_atTop)
  have he : Q = (⟨selected V,inferInstance⟩ : FiniteMeasure X) := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro g
    let u : BoundedContinuousFunction (X × Bool) ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun p => weight X p * g p.1,(weight X).continuous.mul (g.continuous.comp continuous_fst)⟩
    apply tendsto_nhds_unique ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (hP.comp hφ.tendsto_atTop)) g)
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hV) u
    change Tendsto (fun n => ∫ x, g x ∂(P (φ n) : Measure X)) atTop
      (𝓝 (∫ x, g x ∂selected V))
    simp_rw [← hs,lift_test]
    exact ht
  rw [he,← hm]
  exact selected_le V

end

variable [Dimension]
attribute [local instance] primeFact ambientMetric ambientMeas integralBorel

omit [Dimension] in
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

theorem selected_product (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) :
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

variable (A : System d) [MeasurableSpace A.Params] [BorelSpace A.Params]

/-- The uniform estimate for all dominated submeasures, including the
noiseless target. The same constant works before and after passage to
the limit. -/
theorem kernel_bound :
    ∃ C : ℝ, ∀ μ : ProbabilityMeasure Ambient,
    (μ = A.target (radii (d-1)) ∨ ∃ j, μ = A.level (radii (d-1)) j) →
    ∀ ν : FiniteMeasure Ambient, (ν : Measure Ambient) ≤ (μ : Measure Ambient) →
    ∀ z, ‖kernel ν z‖ ≤ mixedBound C z := by
  obtain ⟨C,h⟩ := A.joint_control
  refine ⟨C,?_⟩
  intro μ hμ ν hν z
  obtain ⟨P,hP,he⟩ := lift_selected hν
  obtain ⟨noise,hn⟩ := A.withNoise_law μ hμ
  have hp : MeasurePreserving (A.withNoise noise) A.noiseLaw
      (P.map Prod.fst : Measure Ambient) := hP.symm ▸ hn
  have hpp := hp.prod hp
  rw [kernel,← he,selected_product,← hpp.map_eq,
    integral_map (f := fun p : Ambient × Ambient => signal P z p.1 p.2)
      hpp.measurable.aemeasurable (signal_measurable P z).aestronglyMeasurable]
  exact h P noise z

/-- Lemma `limit` of the real transfer. No provenance or regularity
of the submeasures is required. -/
theorem congruence {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {P : ℕ → FiniteMeasure Ambient} {Q : FiniteMeasure Ambient}
    (hP : Tendsto P atTop (𝓝 Q))
    (h : ∀ n, (P n : Measure Ambient) ≤ (A.level (radii (d-1)) (j n) : Measure Ambient))
    (hz : ∀ n, Zero (P n)) :
    (Q : Measure Ambient) ≤ (A.target (radii (d-1)) : Measure Ambient) ∧ Zero Q := by
  refine ⟨limit_le ((A.congruence_limit (radii (d-1))).comp hj) hP h,?_⟩
  obtain ⟨C,hC⟩ := kernel_bound A
  refine pass hP (a := fun _ _ => 1) (fun _ => tendsto_const_nhds)
    (fun _ => measurable_const) (mixedBound_integrable C) ?_ ?_
  · intro n z
    rw [one_mul]
    exact hC _ (Or.inr ⟨j n,rfl⟩) _ (h n) z
  · intro n
    simpa only [one_mul] using (hz n).2

/-- Equivalently, it suffices to assume only the displayed scalar
identity at each finite level. The absolute majorant follows from the
order bound. -/
theorem congruence_of_series {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {P : ℕ → FiniteMeasure Ambient} {Q : FiniteMeasure Ambient}
    (hP : Tendsto P atTop (𝓝 Q))
    (h : ∀ n, (P n : Measure Ambient) ≤ (A.level (radii (d-1)) (j n) : Measure Ambient))
    (hz : ∀ n, (∑' χ, ∫ t, kernel (P n) (χ,t)) = 0) :
    (Q : Measure Ambient) ≤ (A.target (radii (d-1)) : Measure Ambient) ∧ Zero Q := by
  obtain ⟨C,hC⟩ := kernel_bound A
  apply congruence A hj hP h
  intro n
  have hi : Integrable (kernel (P n)) law :=
    (mixedBound_integrable C).mono' (kernel_measurable _).aestronglyMeasurable
      (Eventually.of_forall (hC _ (Or.inr ⟨j n,rfl⟩) _ (h n)))
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,integral_countable hi.integral_prod_left]
  simpa [measureReal_def] using (hz n)

end FiniteBorsuk.RealSharp.System.Series
