import FiniteBorsuk.RealSharpCylinderDigits

/-! Unmarked full-list convergence in the first limit, with the
normalization by the cylinder mass rather than by the observed count. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped Classical
namespace FiniteBorsuk.RealSharp.System.Cylinder
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] primeFact ambientMetric ambientMeas
  integralBorel residueTopology residueDiscrete digitsMetric digitsOpen

local instance nonempty : Nonempty Ambient := ⟨(toCube 0,0)⟩

private theorem normalize (P : FiniteMeasure Ambient) (g : Ambient → ℝ) :
    (∫ y, g y ∂(P : Measure Ambient)) =
      (P.mass : ℝ) * ∫ y, g y ∂(P.normalize : Measure Ambient) := by
  nth_rw 1 [P.self_eq_mass_smul_normalize]
  change (∫ y, g y ∂(P.mass • (P.normalize : Measure Ambient))) = _
  rw [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]

theorem full_limit :
    Tendsto (fun r => empirical (all r)) atTop (𝓝 law.toFiniteMeasure) := by
  let M (r : ℕ) := empirical (all r)
  have hmass : Tendsto (fun r => ((M r).mass : ℝ)) atTop (𝓝 1) := by
    have hm := mesh_limit_digits (s:=0) 1
    simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, integral_const, smul_eq_mul,
      mul_one,probReal_univ] at hm
    exact hm
  have hn : Tendsto (fun r => (M r).normalize) atTop (𝓝 law) := by
    apply tendsto_of_digit_limits
    intro s
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    have ht := (mesh_limit_digits g).div hmass one_ne_zero
    have hmap (P : ProbabilityMeasure Ambient) :
        (∫ z, g z ∂(P.map (observe s) : Measure (Cube × Digits s))) =
        ∫ z, g (observe s z) ∂(P : Measure Ambient) :=
      integral_map (continuous_observe s).measurable.aemeasurable
        g.continuous.measurable.aestronglyMeasurable
    rw [div_one] at ht
    rw [hmap law]
    refine ht.congr' ?_
    filter_upwards [hmass.eventually_ne one_ne_zero] with r hr
    change (∫ z, g (observe s z) ∂(M r : Measure Ambient)) / ((M r).mass : ℝ) = _
    rw [hmap,normalize, mul_div_cancel_left₀ _ hr]
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have ht := hmass.mul ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hn) g)
  rw [one_mul] at ht
  exact ht.congr' (Eventually.of_forall fun r => (normalize _ _).symm)

/-- Any predicate determined by residues modulo q defines a clopen
cylinder, since q divides the modulus at level q. -/
theorem isClopen_of_residue {q : ℕ} (hq : 0 < q) {C : Set IntegralSpace}
    (h : ∀ x ∈ C, ∀ y : IntegralSpace, x + (q : IntegralSpace) * y ∈ C) :
    IsClopen C := by
  let D := digits q '' C
  have he : C = digits q ⁻¹' D := by
    ext x
    refine ⟨fun hx => ⟨x,hx,rfl⟩,?_⟩
    rintro ⟨y,hy,he⟩
    obtain ⟨w,rfl⟩ := (digits_eq_iff_add_modulus q x y).mp he.symm
    obtain ⟨k,hk⟩ := dvd_modulus hq
    rw [hk,Nat.cast_mul,mul_assoc]
    exact h y hy _
  have hd : IsClopen D := isClopen_discrete _
  rw [he]
  exact hd.preimage (continuous_digits q)

def keep (C : Set IntegralSpace) : Set Ambient := Prod.snd ⁻¹' C

theorem test_cont {C : Set IntegralSpace} (hc : IsClopen C)
    {g : Ambient → ℝ} (hg : Continuous g) : Continuous ((keep C).indicator g) := by
  have hu : IsClopen (keep C) := hc.preimage continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ keep C
  · apply (hg.continuousAt).congr_of_eventuallyEq
    filter_upwards [hu.isOpen.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · apply (continuousAt_const (y := 0)).congr_of_eventuallyEq
    filter_upwards [hu.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact indicator_of_notMem hy _

def list (C : Set IntegralSpace) (r : ℕ) : Finset (Box r) :=
  (all r).filter fun x => (point x).2 ∈ C

def rescale (P : FiniteMeasure Ambient) (C : Set IntegralSpace) : FiniteMeasure Ambient :=
  ⟨ENNReal.ofReal (uniformIntegral.real C)⁻¹ • (P : Measure Ambient),by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

def target (C : Set IntegralSpace) : FiniteMeasure Ambient :=
  rescale ⟨(law : Measure Ambient).restrict (keep C),inferInstance⟩ C

/-- The target is the product of shell probability and Haar conditioned on C. -/
theorem target_eq {C : Set IntegralSpace} (hc : IsClopen C) :
    (target C : Measure Ambient) =
      ((ENNReal.ofReal (uniformIntegral.real C)⁻¹ • uniformIntegral.restrict C).prod μ).map paste := by
  have hu : MeasurableSet (keep C) := (hc.preimage continuous_snd).isClosed.measurableSet
  have hset : paste ⁻¹' keep C = C ×ˢ (univ : Set Cube) := by ext; simp [keep,paste]
  change ENNReal.ofReal (uniformIntegral.real C)⁻¹ •
    ((uniformIntegral.prod μ).map paste).restrict (keep C) = _
  rw [Measure.restrict_map paste_cont.measurable hu,hset,← Measure.prod_restrict,
    Measure.restrict_univ,Measure.prod_smul_left,Measure.map_smul _ paste_cont.measurable.aemeasurable]

theorem target_prob {C : Set IntegralSpace} (hc : IsClopen C) (hC : 0 < uniformIntegral C) :
    IsProbabilityMeasure (target C : Measure Ambient) := by
  rw [target_eq hc]
  apply (Measure.isProbabilityMeasure_map_iff paste_cont.measurable.aemeasurable).mpr
  letI : IsProbabilityMeasure (ENNReal.ofReal (uniformIntegral.real C)⁻¹ • uniformIntegral.restrict C) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ, univ_inter,
      measureReal_def,ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hC.ne' (measure_ne_top _ _)),
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.inv_mul_cancel hC.ne' (measure_ne_top _ _)]
  infer_instance

theorem as_restrict {C : Set IntegralSpace} (hc : IsClopen C) (r : ℕ) :
    (empirical (list C r) : Measure Ambient) =
      (empirical (all r) : Measure Ambient).restrict (keep C) := by
  ext s hs
  rw [Measure.restrict_apply hs]
  have hu : MeasurableSet (keep C) := (hc.preimage continuous_snd).isClosed.measurableSet
  simp only [empirical, FiniteMeasure.toMeasure_mk, Measure.smul_apply,
    Measure.map_apply (measurable_of_countable point) hs,
    Measure.map_apply (measurable_of_countable point) (hs.inter hu),
    Measure.restrict_apply (measurable_of_countable point hs),
    Measure.restrict_apply (measurable_of_countable point (hs.inter hu))]
  congr 2
  ext x
  simp only [keep,mem_inter_iff,mem_preimage,list,Finset.mem_coe,Finset.mem_filter]
  tauto

/-- Joint weak equidistribution for every fixed positive-mass cylinder,
at all successive positive integer radii. -/
theorem cylinder_limit {C : Set IntegralSpace} (hc : IsClopen C) :
    Tendsto (fun r => rescale (empirical (list C r)) C) atTop (𝓝 (target C)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  let f : BoundedContinuousFunction Ambient ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨(keep C).indicator g,test_cont hc g.continuous⟩
  have h := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp full_limit) f
  have hu : MeasurableSet (keep C) := (hc.preimage continuous_snd).isClosed.measurableSet
  have hi (P : FiniteMeasure Ambient) :
      (∫ x, f x ∂(P : Measure Ambient)) = ∫ x in keep C, g x ∂(P : Measure Ambient) :=
    integral_indicator hu
  have he : (target C : Measure Ambient) = ENNReal.ofReal (uniformIntegral.real C)⁻¹ •
      (law.toFiniteMeasure : Measure Ambient).restrict (keep C) := rfl
  rw [he, integral_smul_measure,smul_eq_mul,← hi law.toFiniteMeasure]
  refine ((h.const_mul _)).congr' ?_
  filter_upwards with r
  change _ = (∫ x, g x ∂(ENNReal.ofReal (uniformIntegral.real C)⁻¹ •
    (empirical (list C r) : Measure Ambient)))
  rw [integral_smul_measure, as_restrict hc,hi,smul_eq_mul]

theorem test_formula {r : ℕ} (C : Set IntegralSpace) (T : Finset (Box r))
    (f : Ambient → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂(rescale (empirical T) C : Measure Ambient)) =
      (∑ x ∈ T, f (point x)) /
        (uniformIntegral.real C * volume.real shell * ((r+1:ℕ):ℝ)^d) := by
  change (∫ x, f x ∂(ENNReal.ofReal (uniformIntegral.real C)⁻¹ •
    (empirical T : Measure Ambient))) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    empirical_integral T _ hf,div_eq_mul_inv]
  simp only [mul_inv]
  ring

/-- The list size is asymptotic to ρ |D| N^d. -/
theorem count_limit {C : Set IntegralSpace} (hc : IsClopen C)
    (hC : 0 < uniformIntegral C) :
    Tendsto (fun r => ((list C r).card:ℝ) /
      (uniformIntegral.real C * volume.real shell * ((r+1:ℕ):ℝ)^d)) atTop (𝓝 1) := by
  letI := target_prob hc hC
  have h := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (cylinder_limit hc))
    (1 : BoundedContinuousFunction Ambient ℝ)
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply] at h
  simp_rw [test_formula C _ _ measurable_const] at h
  simpa [Finset.sum_const,nsmul_eq_mul] using h

end FiniteBorsuk.RealSharp.System.Cylinder
