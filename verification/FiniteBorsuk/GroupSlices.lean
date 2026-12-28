module

public import FiniteBorsuk.Incidence
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Diagonal localization on compact parameter groups

An arbitrary finite law on the difference c = x y⁻¹, together with Haar
probability for y, gives a law of (x,y) with proportional Haar marginals.
The order of the factors agrees with the hyperbolic matrix chart.
Translation in L² gives continuity for each fixed real incident pair.
Dominated convergence then allows any measurable probability space Ω of
incident pairs, with no topology or smoothness needed on Ω.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.GroupSlices

open MeasureTheory Filter Topology
open scoped NNReal

variable {G Ω : Type*} [MeasurableSpace G] [MeasurableSpace Ω]

/-- A bounded measurable evaluation of one endpoint of an incident pair. -/
structure Mark (G Ω : Type*) [MeasurableSpace G] [MeasurableSpace Ω] where
  eval : G × Ω → ℝ
  measurable : Measurable eval
  bounds : ∀ z, eval z ∈ Set.Icc 0 1

variable [Group G]

/-- Draw the difference and the second endpoint independently. -/
def coupling (ρ η : Measure G) : Measure (G × G) :=
  (η.prod ρ).map (fun z => (z.1 * z.2, z.2))

variable [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G]

section Coupling
variable (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]

omit [IsProbabilityMeasure ρ] in
theorem coupling_marginals (η : Measure G) [IsFiniteMeasure η] :
    (coupling ρ η).map Prod.fst = η Set.univ • ρ ∧
    (coupling ρ η).map Prod.snd = η Set.univ • ρ := by
  have hm : Measurable (fun z : G × G => (z.1 * z.2, z.2)) := by fun_prop
  unfold coupling
  rw [Measure.map_map measurable_fst hm, Measure.map_map measurable_snd hm]
  refine ⟨?_, Measure.map_snd_prod⟩
  have h := congrArg (Measure.map (Prod.snd : G × G → G))
    (measurePreserving_prod_mul η ρ).map_eq
  rw [Measure.map_map measurable_snd (measurePreserving_prod_mul η ρ).measurable,
    Measure.map_snd_prod] at h
  exact h

theorem coupling_difference (η : Measure G) [IsFiniteMeasure η] :
    (coupling ρ η).map (fun z => z.1 * z.2⁻¹) = η := by
  unfold coupling
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, Measure.map_fst_prod]

/-- A scaled Haar restriction on the difference gives precisely a
restriction on pairs, also for noncommutative parameter groups. -/
theorem coupling_restrict (a : ℝ≥0) {Z : Set G} (hZ : MeasurableSet Z) :
    coupling ρ (a • ρ.restrict Z) =
      a • (ρ.prod ρ).restrict {p : G × G | p.1 * p.2⁻¹ ∈ Z} := by
  let : ρ.IsMulRightInvariant :=
    ⟨fun g => Measure.isHaarMeasure_eq_of_isProbabilityMeasure (ρ.map (· * g)) ρ⟩
  let S := {p : G × G | p.1 * p.2⁻¹ ∈ Z}
  have hs : MeasurableSet S := (measurable_fst.mul measurable_snd.inv) hZ
  have hp := ((measurePreserving_mul_prod ρ ρ).restrict_preimage hs).map_eq
  have he : (fun z : G × G => (z.1 * z.2, z.2)) ⁻¹' S = Z ×ˢ Set.univ := by
    ext p
    simp [S]
  rw [he, ← Measure.prod_restrict, Measure.restrict_univ] at hp
  unfold coupling
  rw [Measure.prod_smul_left, Measure.map_smul _ (by fun_prop), hp]

end Coupling

namespace Mark

variable (f g : Mark G Ω) (κ : Measure Ω) [IsProbabilityMeasure κ]
  (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]

def pairs (x y : G) := ∫ w, f.eval (x,w) * g.eval (y,w) ∂κ

def correlation (c : G) := ∫ y, f.pairs g κ (c*y) y ∂ρ

omit [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [BorelSpace G] [IsProbabilityMeasure κ] in
theorem pairs_nonneg (x y : G) : 0 ≤ f.pairs g κ x y :=
  integral_nonneg fun _ => mul_nonneg (f.bounds _).1 (g.bounds _).1

omit [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G] in
theorem pairs_measurable : Measurable (fun z : G × G => f.pairs g κ z.1 z.2) := by
  let H (z : G × G) (w : Ω) := f.eval (z.1,w) * g.eval (z.2,w)
  have h : Measurable (Function.uncurry H) :=
    (f.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (g.measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right (f := H) (ν := κ)).measurable

omit [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G] in
lemma norm_le (z : G × Ω) : ‖f.eval z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (f.bounds _).1]
  exact (f.bounds z).2

omit [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G] in
lemma prod_norm_le (x y : G) (w : Ω) : ‖f.eval (x,w) * g.eval (y,w)‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (f.norm_le _)).trans (g.norm_le _)

omit [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G] in
theorem pairs_norm_le (x y : G) : ‖f.pairs g κ x y‖ ≤ 1 := by
  simpa [pairs] using norm_integral_le_of_norm_le_const (μ := κ)
    (Eventually.of_forall (f.prod_norm_le g x y))

omit [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [ρ.IsHaarMeasure] in
theorem diagonal_integrable : Integrable (fun b => f.pairs g κ b b) ρ := by
  have h := (f.pairs_measurable g κ).comp (measurable_id.prodMk measurable_id)
  exact Integrable.of_bound h.aestronglyMeasurable 1
    (Eventually.of_forall fun _ => f.pairs_norm_le g κ _ _)

omit [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [ρ.IsHaarMeasure] in
lemma memLp (w : Ω) : MemLp (fun b => f.eval (b,w)) 2 ρ :=
  MemLp.of_bound (f.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    1 (Eventually.of_forall fun b => f.norm_le (b,w))

theorem continuous_at_pair (w : Ω) :
    Continuous (fun c => ∫ y, f.eval (c*y,w) * g.eval (y,w) ∂ρ) := by
  let τ (c : G) : C(G, G) := ⟨(c * ·), continuous_const.mul continuous_id⟩
  have hτ : Continuous τ :=
    ContinuousMap.continuous_of_continuous_uncurry τ (continuous_fst.mul continuous_snd)
  have hmp (c : G) : MeasurePreserving (τ c) ρ ρ := measurePreserving_mul_left ρ c
  have hf := f.memLp ρ w
  have hg := g.memLp ρ w
  let F := hf.toLp _
  let H := hg.toLp _
  have hc : Continuous (fun c => Lp.compMeasurePreserving (τ c) (hmp c) F) :=
    continuous_const.compMeasurePreservingLp hτ hmp (by norm_num)
  have hi : Continuous (fun c => inner ℝ (Lp.compMeasurePreserving (τ c) (hmp c) F) H) :=
    hc.inner continuous_const
  refine hi.congr fun c => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  have hfc := (Lp.coeFn_compMeasurePreserving F (hmp c)).trans
    ((hmp c).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  filter_upwards [hg.coeFn_toLp, hfc] with y hy hy'
  rw [Real.inner_apply, hy']
  exact congrArg (fun t => f.eval (c*y,w) * t) hy

theorem correlation_continuous : Continuous (f.correlation g κ ρ) := by
  let F (c y : G) (w : Ω) := f.eval (c*y,w) * g.eval (y,w)
  have hm (c : G) : StronglyMeasurable (Function.uncurry (F c)) :=
    ((f.measurable.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)).mul
      g.measurable).stronglyMeasurable
  have hi (c : G) : Integrable (Function.uncurry (F c)) (ρ.prod κ) :=
    Integrable.of_bound (hm c).aestronglyMeasurable 1
      (Eventually.of_forall fun z => f.prod_norm_le g (c*z.1) z.1 z.2)
  have ht : Continuous (fun c => ∫ w, ∫ y, F c y w ∂ρ ∂κ) := by
    refine continuous_of_dominated
      (fun c => ((hm c).integral_prod_left (f := F c)).aestronglyMeasurable)
      ?_ (integrable_const 1) (Eventually.of_forall (f.continuous_at_pair g ρ))
    intro c
    filter_upwards with w
    simpa [F] using norm_integral_le_of_norm_le_const (μ := ρ)
      (Eventually.of_forall fun y => f.prod_norm_le g (c*y) y w)
  exact ht.congr fun c => (integral_integral_swap (hi c)).symm

omit [ρ.IsHaarMeasure] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [BorelSpace G] [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ] in
theorem correlation_nonneg (c : G) : 0 ≤ f.correlation g κ ρ c :=
  integral_nonneg fun y => f.pairs_nonneg g κ (c*y) y

omit [ρ.IsHaarMeasure] in
theorem integral_coupling (η : Measure G) [IsFiniteMeasure η] :
    (∫ c, f.correlation g κ ρ c ∂η) =
      ∫ p, f.pairs g κ p.1 p.2 ∂coupling ρ η := by
  have hm : Measurable (fun z : G × G => (z.1 * z.2, z.2)) := by fun_prop
  unfold coupling
  rw [integral_map hm.aemeasurable (f.pairs_measurable g κ).aestronglyMeasurable]
  symm
  apply integral_prod
  exact Integrable.of_bound ((f.pairs_measurable g κ).comp hm).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => f.pairs_norm_le g κ _ _)

omit [IsProbabilityMeasure κ] in
/-- Rewrite a scaled positive difference kernel on the original product
space as the coupled integral appearing in the cutoff hypothesis. -/
theorem integral_coupling_restrict (a : ℝ≥0) {Z : Set G} (hZ : MeasurableSet Z) :
    (∫ p, f.pairs g κ p.1 p.2 ∂coupling ρ (a • ρ.restrict Z)) =
      (a : ℝ) * ∫ p in {p : G × G | p.1 * p.2⁻¹ ∈ Z},
        f.pairs g κ p.1 p.2 ∂ρ.prod ρ := by
  rw [coupling_restrict ρ a hZ, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

variable (η : ℕ → Measure G) [∀ j, IsFiniteMeasure (η j)]

theorem correlation_integrable (j : ℕ) : Integrable (f.correlation g κ ρ) (η j) :=
  (f.correlation_continuous g κ ρ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Vanishing in coupled averages forces zero incidence on almost every
equal slice, even if the diagonal has Haar product measure zero. -/
theorem zero_on_slices
    (hlocal : ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c ≤ (η j).real U)
    (hz : Tendsto (fun j => ∫ p, f.pairs g κ p.1 p.2 ∂coupling ρ (η j)) atTop (𝓝 0)) :
    ∀ᵐ b ∂ρ, f.pairs g κ b b = 0 := by
  have h := Transfer.diagonal (f.correlation_continuous g κ ρ)
    (f.correlation_nonneg g κ ρ) (f.correlation_integrable g κ ρ η) hlocal
    (by simp_rw [f.integral_coupling g κ ρ]; exact hz)
  exact (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun b => f.pairs_nonneg g κ b b)
    (f.diagonal_integrable g κ ρ)).mp (by simpa [correlation] using h)

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} {k : T → ℝ}
    (cut : ℕ → Set T) (hcut : ∀ j, MeasurableSet (cut j))
    (hex : ∀ᵐ t ∂ν, ∀ᶠ j in atTop, t ∈ cut j) (hk : Integrable k ν)
    (hinv : ∀ j, (∫ p, f.pairs g κ p.1 p.2 ∂coupling ρ (η j)) =
      ∫ t, (cut j).indicator k t ∂ν)

include hcut hex hk hinv in
theorem zero_on_slices_of_cutoff
    (hlocal : ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c ≤ (η j).real U)
    (hz : ∫ t, k t ∂ν = 0) : ∀ᵐ b ∂ρ, f.pairs g κ b b = 0 := by
  have h := Transfer.cutoff_diagonal (f.correlation_continuous g κ ρ)
    (f.correlation_nonneg g κ ρ) (f.correlation_integrable g κ ρ η) hlocal
    hcut hex hk hz (fun j => (f.integral_coupling g κ ρ (η j)).trans (hinv j))
  exact (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun b => f.pairs_nonneg g κ b b)
    (f.diagonal_integrable g κ ρ)).mp (by simpa [correlation] using h)

/-- Assemble the analytic input of the common transfer theorem. The
inversion hypothesis is on coupled pairs. Positivity near the identity
is used separately by Transfer.Incidence.bound. -/
def incidence_data {mass α : ℝ}
    (m : G → ℝ) (hm : Integrable m ρ) (heq : mass = ∫ b, m b ∂ρ)
    (hcap : ∀ᵐ b ∂ρ, f.pairs g κ b b = 0 → m b ≤ α) :
    Transfer.Incidence ν k η 1 ρ mass α where
  cutoff := cut
  measurable := hcut
  exhaust := hex
  integrable := hk
  F := f.correlation g κ ρ
  continuous := f.correlation_continuous g κ ρ
  nonneg := f.correlation_nonneg g κ ρ
  finite := f.correlation_integrable g κ ρ η
  inversion j := (f.integral_coupling g κ ρ (η j)).trans (hinv j)
  sliceMass := m
  slicePairs b := f.pairs g κ b b
  mass_eq := heq
  diagonal_eq := by simp [correlation]
  mass_int := hm
  pairs_int := f.diagonal_integrable g κ ρ
  pairs_nonneg := Eventually.of_forall fun b => f.pairs_nonneg g κ b b
  cap := hcap

end Mark
end FiniteBorsuk.GroupSlices
