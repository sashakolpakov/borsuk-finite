module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Pointwise recovery by small random rotations

If a measurable pair of sets has zero incidence, removing null sets
makes it pointwise avoiding. This extends the single-set argument in
`HurwitzRecovery` to two different sets sharing a random rotation. The proof uses compact approximation,
a majority test and summability of the discarded masses. It does not
require a differentiation theorem on a projective manifold.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace FiniteBorsuk.RankCap.Recovery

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
  {E : Set X} (hE : MeasurableSet E)

include hR h1 hp hE in
private theorem small_loss (ε : ℝ) (hε : 0 < ε) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧
    ∀ (τ : Measure G) [IsProbabilityMeasure τ], (∀ᵐ g ∂τ, g ∈ V) →
    ∃ B : Set X, σ.real B ≤ 4*ε ∧
      ∀ x ∈ E, x ∉ B → τ.real {g | R g x ∉ E} < 1/2 := by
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
  refine ⟨V,hV,h1V (Set.mem_singleton _),?_⟩
  intro τ hτ hv
  let D : Set (X × G) := {z | z.1 ∈ E ∧ R z.2 z.1 ∉ E}
  have hd : MeasurableSet D := (hE.preimage measurable_fst).inter
    (hE.compl.preimage (hR.measurable.comp measurable_swap))
  have hm : ∀ᵐ g ∂τ, σ.real ((fun x => (x,g)) ⁻¹' D) ≤ 2*ε := by
    filter_upwards [hv] with g hg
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
  intro x hx hbx
  have hq : τ.real (Prod.mk x ⁻¹' D) < 1/2 := lt_of_not_ge hbx
  simpa only [D, preimage,mem_ofPred_eq,hx,true_and] using hq

variable {F : Set X} (hF : MeasurableSet F)
  (rel : X → X → Prop)
  (hz : ∀ x y, rel x y → μ {g | R g x ∈ E ∧ R g y ∈ F} = 0)

include hR h1 hp hE hF hz

private theorem discard (ε : ℝ) (hε : 0 < ε) :
    ∃ B : Set X, σ.real B ≤ 8*ε ∧
      ∀ x ∈ E, x ∉ B → ∀ y ∈ F, y ∉ B → ¬ rel x y := by
  obtain ⟨V,hV,h1V,hv⟩ := small_loss σ R hR h1 hp hE ε hε
  obtain ⟨W,hW,h1W,hw⟩ := small_loss σ R hR h1 hp hF ε hε
  let τ := cond μ (V ∩ W)
  have hm : 0 < μ (V ∩ W) := (hV.inter hW).measure_pos μ ⟨1,h1V,h1W⟩
  have : IsProbabilityMeasure τ := cond_isProbabilityMeasure hm.ne'
  have hτ : ∀ᵐ g ∂τ, g ∈ V ∩ W := ae_cond_mem (hV.inter hW).measurableSet
  obtain ⟨B,hB,hi⟩ := hv τ (hτ.mono fun _ h => h.1)
  obtain ⟨C,hC,hj⟩ := hw τ (hτ.mono fun _ h => h.2)
  refine ⟨B ∪ C,(measureReal_union_le _ _).trans (by linarith),?_⟩
  intro x hx hbx y hy hby hxy
  have hz' : τ {g | R g x ∈ E ∧ R g y ∈ F} = 0 := cond_absolutelyContinuous (hz x y hxy)
  have hu : ({g | R g x ∉ E} ∪ {g | R g y ∉ F}) =ᵐ[τ] (univ : Set G) := by
    filter_upwards [ae_iff.mpr (show τ {g | ¬ ¬ (R g x ∈ E ∧ R g y ∈ F)} = 0 by
      simpa using hz')] with g hg
    apply propext
    simp only [mem_union,mem_ofPred_eq, mem_univ, iff_true]
    exact not_and_or.mp hg
  have hl := measureReal_union_le (μ := τ) {g | R g x ∉ E} {g | R g y ∉ F}
  rw [measureReal_congr hu,probReal_univ] at hl
  linarith [hi x hx (fun h => hbx (.inl h)),hj y hy (fun h => hby (.inr h))]

/-- Removing the same null set in each copy rules out every related pair. -/
theorem representatives :
    ∃ N : Set X, MeasurableSet N ∧ σ N = 0 ∧
      ∀ x ∈ E, x ∉ N → ∀ y ∈ F, y ∉ N → ¬ rel x y := by
  choose B hB hi using fun n : ℕ => discard σ μ R hR h1 hp hE hF rel hz
    ((1/2)^n) (by positivity)
  have ht : ∑' n, σ (B n) ≠ ∞ := by
    have he (n : ℕ) : σ (B n) ≤ ENNReal.ofReal 8 * (ENNReal.ofReal (1/2))^n := by
      have h := ENNReal.ofReal_le_ofReal (hB n)
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)] at h
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum he)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by norm_num)).ne')
  let N := toMeasurable σ (limsup B atTop)
  have hn : σ N = 0 := (measure_toMeasurable _).trans (measure_limsup_atTop_eq_zero ht)
  refine ⟨N,measurableSet_toMeasurable _ _,hn,?_⟩
  have hnever (x : X) (hx : x ∉ N) : ∀ᶠ n in atTop, x ∉ B n :=
    not_frequently.mp fun h => hx (subset_toMeasurable σ _
      (mem_limsup_iff_frequently_mem.mpr h))
  intro x hx hxN y hy hyN
  obtain ⟨n,hx',hy'⟩ := ((hnever x hxN).and (hnever y hyN)).exists
  exact hi n x hx hx' y hy hy'

end FiniteBorsuk.RankCap.Recovery
