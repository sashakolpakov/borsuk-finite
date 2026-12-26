module

public import FiniteBorsuk.HurwitzRadial
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Pointwise recovery by small random rotations

If a measurable set has zero internal incidence, removing a null set
makes it pointwise independent. The proof uses compact approximation,
a majority test and summability of the discarded masses. It does not
require a differentiation theorem on a projective manifold.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace FiniteBorsuk.Hurwitz.Recovery

variable {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]

/-- Fubini followed by the majority test. The set D records pairs (x,g)
for which a point x is lost under the random transformation g. -/
private theorem majority (σ : Measure X) [IsProbabilityMeasure σ]
    (τ : Measure G) [IsProbabilityMeasure τ] {D : Set (X × G)} (hD : MeasurableSet D)
    (δ : ℝ) (hδ : ∀ᵐ g ∂τ, σ.real ((fun x => (x,g)) ⁻¹' D) ≤ δ) :
    σ.real {x | (1:ℝ)/2 ≤ τ.real (Prod.mk x ⁻¹' D)} ≤ 2*δ := by
  let F (x : X) (g : G) : ℝ := D.indicator 1 (x,g)
  have hi : Integrable (Function.uncurry F) (σ.prod τ) :=
    (integrable_const (1 : ℝ)).indicator hD
  have h₁ (x : X) : (∫ g, F x g ∂τ) = τ.real (Prod.mk x ⁻¹' D) :=
    integral_indicator_one (hD.preimage (measurable_const.prodMk measurable_id))
  have h₂ (g : G) : (∫ x, F x g ∂σ) = σ.real ((fun x => (x,g)) ⁻¹' D) :=
    integral_indicator_one (hD.preimage (measurable_id.prodMk measurable_const))
  have hb : (∫ x, ∫ g, F x g ∂τ ∂σ) ≤ δ := by
    rw [integral_integral_swap hi]
    refine (integral_mono_ae hi.integral_prod_right (integrable_const δ) ?_).trans ?_
    · filter_upwards [hδ] with g hg
      exact (h₂ g).le.trans hg
    · simp
  have he : Integrable (fun x => ∫ g, F x g ∂τ) σ := hi.integral_prod_left
  have hn : 0 ≤ᵐ[σ] (fun x => ∫ g, F x g ∂τ) :=
    Eventually.of_forall fun x => measureReal_nonneg.trans_eq (h₁ x).symm
  have h := (mul_meas_ge_le_integral_of_nonneg hn he (1/2)).trans hb
  simp_rw [h₁] at h
  linarith

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]
  [Group G] [MetricSpace G] [BorelSpace G]
  (σ : Measure X) [IsProbabilityMeasure σ] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsOpenPosMeasure]
  (R : G → X → X) (hR : Continuous (Function.uncurry R)) (h1 : ∀ x, R 1 x = x)
  (hp : ∀ g, MeasurePreserving (R g) σ σ)
  (rel : X → X → Prop) {E : Set X} (hE : MeasurableSet E)
  (hz : ∀ x y, rel x y → μ {g | R g x ∈ E ∧ R g y ∈ E} = 0)

include hR h1 hp hE hz

private theorem discard (ε : ℝ) (hε : 0 < ε) :
    ∃ B : Set X, σ.real B ≤ 4*ε ∧
      ∀ x ∈ E, x ∉ B → ∀ y ∈ E, y ∉ B → ¬ rel x y := by
  obtain ⟨K,hK,hc,hκ⟩ := hE.exists_isCompact_sdiff_lt (measure_ne_top σ E)
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨U,hU,ho,_,hυ⟩ := hE.exists_isOpen_sdiff_lt (measure_ne_top σ E)
    (ENNReal.ofReal_pos.mpr hε).ne'
  have hsub : ({1} : Set G) ×ˢ K ⊆ Function.uncurry R ⁻¹' U := by
    rintro ⟨g,x⟩ ⟨hg,hx⟩
    change g = 1 at hg
    change R g x ∈ U
    rw [hg,h1]
    exact hU (hK hx)
  obtain ⟨V,W,hV,_,h1V,hW,hvw⟩ := generalized_tube_lemma
    isCompact_singleton hc (ho.preimage hR) hsub
  let τ := cond μ V
  have hv : 0 < μ V := hV.measure_pos μ ⟨1,h1V (Set.mem_singleton _)⟩
  have : IsProbabilityMeasure τ := cond_isProbabilityMeasure hv.ne'
  let D : Set (X × G) := {z | z.1 ∈ E ∧ R z.2 z.1 ∉ E}
  have hd : MeasurableSet D := (hE.preimage measurable_fst).inter
    (hE.compl.preimage (hR.measurable.comp measurable_swap))
  have hm : ∀ᵐ g ∂τ, σ.real ((fun x => (x,g)) ⁻¹' D) ≤ 2*ε := by
    filter_upwards [ae_cond_mem hV.measurableSet] with g hg
    have hs : ((fun x => (x,g)) ⁻¹' D) ⊆ (E \ K) ∪ R g ⁻¹' (U \ E) := by
      intro x hx
      by_cases h : x ∈ K
      · exact Or.inr ⟨hvw (show (g,x) ∈ V ×ˢ W from ⟨hg,hW h⟩),hx.2⟩
      · exact Or.inl ⟨hx.1,h⟩
    refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
    rw [(hp g).measureReal_preimage (ho.measurableSet.diff hE).nullMeasurableSet, two_mul]
    exact add_le_add (ENNReal.toReal_lt_of_lt_ofReal hκ).le
      (ENNReal.toReal_lt_of_lt_ofReal hυ).le
  let B := {x | (1:ℝ)/2 ≤ τ.real (Prod.mk x ⁻¹' D)}
  refine ⟨B,(majority σ τ hd _ hm).trans (by linarith),?_⟩
  intro x hx hbx y hy hby hxy
  have hz' : τ {g | R g x ∈ E ∧ R g y ∈ E} = 0 := cond_absolutelyContinuous (hz x y hxy)
  let C := (Prod.mk x ⁻¹' D) ∪ (Prod.mk y ⁻¹' D)
  have hu : C =ᵐ[τ] (univ : Set G) := by
    filter_upwards [ae_iff.mpr (show τ {g | ¬ ¬ (R g x ∈ E ∧ R g y ∈ E)} = 0 by
      simpa using hz')] with g hg
    apply propext
    simp only [C,D, mem_union, mem_preimage, mem_ofPred_eq, hx, hy, true_and, mem_univ, iff_true]
    exact not_and_or.mp hg
  have hl := measureReal_union_le (μ := τ) (Prod.mk x ⁻¹' D) (Prod.mk y ⁻¹' D)
  rw [measureReal_congr hu,probReal_univ] at hl
  exact (not_lt_of_ge hl) (by
    have hxx : τ.real (Prod.mk x ⁻¹' D) < 1/2 := lt_of_not_ge hbx
    have hyy : τ.real (Prod.mk y ⁻¹' D) < 1/2 := lt_of_not_ge hby
    linarith)

/-- The same representative works for every pointwise pair. A different
neighborhood may be used at each stage of the approximation. -/
theorem independent_representative :
    ∃ F ⊆ E, MeasurableSet F ∧ F =ᵐ[σ] E ∧ ∀ x ∈ F, ∀ y ∈ F, ¬ rel x y := by
  choose B hB hi using fun n : ℕ => discard σ μ R hR h1 hp rel hE hz
    ((1/2)^n) (by positivity)
  have ht : ∑' n, σ (B n) ≠ ∞ := by
    have he (n : ℕ) : σ (B n) ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (1/2))^n := by
      have h := ENNReal.ofReal_le_ofReal (hB n)
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)] at h
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum he)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by norm_num)).ne')
  let N := toMeasurable σ (limsup B atTop)
  have hn : σ N = 0 := (measure_toMeasurable _).trans (measure_limsup_atTop_eq_zero ht)
  refine ⟨E \ N,sdiff_subset,hE.diff (measurableSet_toMeasurable _ _),?_,?_⟩
  · filter_upwards [show ∀ᵐ x ∂σ, x ∉ N from by simpa [ae_iff] using hn] with x hx
    apply propext
    simp [hx]
  · have hnever (x : X) (hx : x ∈ E \ N) : ∀ᶠ n in atTop, x ∉ B n :=
      not_frequently.mp fun h => hx.2 (subset_toMeasurable σ _
        (mem_limsup_iff_frequently_mem.mpr h))
    intro x hx y hy
    obtain ⟨n,hx',hy'⟩ := ((hnever x hx).and (hnever y hy)).exists
    exact hi n x hx.1 hx' y hy.1 hy'

omit hz
variable [MeasurableMul G] [μ.IsMulRightInvariant]
  (hmul : ∀ g h x, R (g*h) x = R g (R h x))
  (a b : X) (hframe : ∀ x y, rel x y → ∃ g, R g a = x ∧ R g b = y)

include hmul hframe

/-- Transitivity on ordered related pairs reduces the zero-incidence
hypothesis to a single frame, rotated by Haar probability. -/
theorem representative_of_frame
    (hzero : μ {g | R g a ∈ E ∧ R g b ∈ E} = 0) :
    ∃ F ⊆ E, MeasurableSet F ∧ F =ᵐ[σ] E ∧ ∀ x ∈ F, ∀ y ∈ F, ¬ rel x y := by
  refine independent_representative σ μ R hR h1 hp rel hE ?_
  intro x y hxy
  obtain ⟨h,rfl,rfl⟩ := hframe x y hxy
  have hm (x : X) : Measurable (fun g => R g x) :=
    hR.measurable.comp (measurable_id.prodMk measurable_const)
  have hs : MeasurableSet {g | R g a ∈ E ∧ R g b ∈ E} :=
    (hE.preimage (hm a)).inter (hE.preimage (hm b))
  have he := (measurePreserving_mul_right μ h).measure_preimage hs.nullMeasurableSet
  simpa only [preimage_ofPred_eq,hmul] using he.trans hzero

omit hE

/-- A cap inequality for ordinary independent sets implies the exact
angular hypothesis used by `Radial.cap`. -/
theorem angular_cap {α : ℝ}
    (hcap : ∀ F : Set X, MeasurableSet F → (∀ x ∈ F, ∀ y ∈ F, ¬ rel x y) → σ.real F ≤ α)
    (E : Set X) (hE : MeasurableSet E)
    (hzero : (μ.map (fun g => (R g a, R g b))) (E ×ˢ E) = 0) :
    σ.real E ≤ α := by
  have hm (x : X) : Measurable (fun g => R g x) :=
    hR.measurable.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply ((hm a).prodMk (hm b)) (hE.prod hE)] at hzero
  obtain ⟨F,_,hF,he,hi⟩ :=
    representative_of_frame σ μ R hR h1 hp rel hE hmul a b hframe hzero
  exact (measureReal_congr he.symm).trans_le (hcap F hF hi)

/-- A measurable parametrization of unit vectors by lines and phases
transfers the pointwise projective cap bound to the angular hypothesis
of the order-five transfer theorem. The phases at the endpoints are
sampled independently. -/
theorem projective_angular_cap {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
    {α : ℝ} (ν : Measure T) [IsProbabilityMeasure ν]
    (ω : Measure Y) (κ : Measure (Y × Y)) (f : X × T → Y)
    (hf : MeasurePreserving f (σ.prod ν) ω)
    (hk : MeasurePreserving (Prod.map f f)
      (Radial.paired (μ.map (fun g => (R g a, R g b))) ν) κ)
    (hcap : ∀ F : Set X, MeasurableSet F → (∀ x ∈ F, ∀ y ∈ F, ¬ rel x y) → σ.real F ≤ α) :
    ∀ A : Set Y, MeasurableSet A → κ (A ×ˢ A) = 0 → ω.real A ≤ α := by
  intro A hA hz
  have hzero := (hk.measure_preimage (hA.prod hA).nullMeasurableSet).trans hz
  rw [← hf.measureReal_preimage hA.nullMeasurableSet]
  exact Radial.cap_prod σ _ ν ν Measure.AbsolutelyContinuous.rfl
    (angular_cap σ μ R hR h1 hp rel hmul a b hframe hcap)
    _ (hA.preimage hf.measurable) hzero

end FiniteBorsuk.Hurwitz.Recovery
