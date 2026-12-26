module

public import FiniteBorsuk.RealCorrelation
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Continuity and integrability for the real two-slice incidence

Ω can be the compact space of real incident pairs. The two input functions
can evaluate one bounded measurable density at the first or the second
endpoint respectively. The correlation is continuous by the L² translation
action on the product of the parameter group with Ω.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer.System

open MeasureTheory Filter Topology

variable {n : ℕ} {A : System n} [MeasurableSpace A.Params] [BorelSpace A.Params]
  {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]

/-- One bounded measurable endpoint evaluation. -/
structure Mark (A : System n) [MeasurableSpace A.Params] (Ω : Type*) [MeasurableSpace Ω] where
  eval : A.Params × Ω → ℝ
  measurable : Measurable eval
  bounds : ∀ z, eval z ∈ Set.Icc 0 1

namespace Mark

variable (f g : Mark A Ω)

def pairs (κ : Measure Ω) (b b' : A.Params) := ∫ w, f.eval (b,w) * g.eval (b',w) ∂κ

omit [BorelSpace A.Params] [IsProbabilityMeasure κ] in
theorem pairs_nonneg (b b' : A.Params) : 0 ≤ f.pairs g κ b b' :=
  integral_nonneg fun _ => mul_nonneg (f.bounds _).1 (g.bounds _).1

omit [BorelSpace A.Params] in
theorem pairs_norm_le (b b' : A.Params) : ‖f.pairs g κ b b'‖ ≤ 1 := by
  unfold pairs
  have h (w : Ω) : ‖f.eval (b,w) * g.eval (b',w)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f.bounds _).1 (g.bounds _).1)]
    exact (mul_le_of_le_one_left (g.bounds _).1 (f.bounds _).2).trans (g.bounds _).2
  simpa using norm_integral_le_of_norm_le_const (μ := κ) (Eventually.of_forall h)

omit [BorelSpace A.Params] in
theorem pairs_measurable :
    Measurable (fun z : A.Params × A.Params => f.pairs g κ z.1 z.2) := by
  let H (z : A.Params × A.Params) (w : Ω) := f.eval (z.1,w) * g.eval (z.2,w)
  have h : Measurable (Function.uncurry H) :=
    (f.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (g.measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right (f := H) (ν := κ)).measurable

theorem shifted_integrable :
    Integrable (fun z : A.Params × A.Params => f.pairs g κ z.2 (z.2 + z.1)) (A.law.prod A.law) := by
  have h : Measurable (fun z : A.Params × A.Params => f.pairs g κ z.2 (z.2 + z.1)) :=
    (f.pairs_measurable g (κ := κ)).comp (measurable_snd.prodMk (measurable_snd.add measurable_fst))
  exact Integrable.of_bound h.aestronglyMeasurable 1
    (Eventually.of_forall fun _ => f.pairs_norm_le g _ _)

theorem diagonal_integrable : Integrable (fun b => f.pairs g κ b b) A.law := by
  have h : Measurable (fun b => f.pairs g κ b b) :=
    (f.pairs_measurable g (κ := κ)).comp (measurable_id.prodMk measurable_id)
  exact Integrable.of_bound h.aestronglyMeasurable 1
    (Eventually.of_forall fun _ => f.pairs_norm_le g _ _)

theorem memLp : MemLp f.eval 2 (A.law.prod κ) := by
  refine MemLp.of_bound f.measurable.aestronglyMeasurable 1 (Eventually.of_forall ?_)
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (f.bounds _).1]
  exact (f.bounds z).2

variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]

theorem correlation_continuous : Continuous (A.correlation (f.pairs g κ)) := by
  let := A.compact
  let μ := A.law.prod κ
  let τ (c : A.Params) : C(A.Params × Ω, A.Params × Ω) :=
    ⟨fun z => (z.1 + c, z.2), (continuous_fst.add continuous_const).prodMk continuous_snd⟩
  have hτ : Continuous τ := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_snd.fst.add continuous_fst).prodMk continuous_snd.snd
  have hmp (c : A.Params) : MeasurePreserving (τ c) μ μ :=
    (measurePreserving_add_right A.law c).prod (MeasurePreserving.id κ)
  have hf : MemLp f.eval 2 μ := f.memLp
  have hg : MemLp g.eval 2 μ := g.memLp
  let F := hf.toLp f.eval
  let G := hg.toLp g.eval
  have hc : Continuous (fun c => Lp.compMeasurePreserving (τ c) (hmp c) G) :=
    continuous_const.compMeasurePreservingLp hτ hmp (by norm_num)
  have hi : Continuous (fun c => inner ℝ F (Lp.compMeasurePreserving (τ c) (hmp c) G)) :=
    continuous_const.inner hc
  refine hi.congr fun c => ?_
  rw [L2.inner_def]
  have hint : Integrable (f.eval * (g.eval ∘ τ c)) μ :=
    hf.integrable_mul (hg.comp_measurePreserving (hmp c))
  refine Eq.trans ?_ (integral_prod _ hint)
  apply integral_congr_ae
  have hgc := (Lp.coeFn_compMeasurePreserving G (hmp c)).trans
    ((hmp c).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
  filter_upwards [hf.coeFn_toLp, hgc] with z hz hz'
  rw [Real.inner_apply, hz', Pi.mul_apply]
  exact congrArg (fun t => t * (g.eval ∘ τ c) z) hz

theorem zero_on_slices (hz : Tendsto (A.pairIntegral (f.pairs g κ)) atTop (𝓝 0)) :
    ∀ᵐ b ∂A.law, f.pairs g κ b b = 0 :=
  A.zero_on_slices _ (f.shifted_integrable g) (f.diagonal_integrable g)
    (f.pairs_nonneg g) (f.correlation_continuous g) hz

def incidence_data {T : Type*} [MeasurableSpace T] {ν : Measure T} {k : T → ℝ}
    {mass α : ℝ} (cut : ℕ → Set T) (hcut : ∀ j, MeasurableSet (cut j))
    (hex : ∀ᵐ t ∂ν, ∀ᶠ j in atTop, t ∈ cut j) (hk : Integrable k ν)
    (hinv : ∀ j, A.pairIntegral (f.pairs g κ) j = ∫ t, (cut j).indicator k t ∂ν)
    (m : A.Params → ℝ) (hm : Integrable m A.law) (heq : mass = ∫ b, m b ∂A.law)
    (hcap : ∀ᵐ b ∂A.law, f.pairs g κ b b = 0 → m b ≤ α) :
    Transfer.Incidence ν k A.η 0 A.law mass α :=
  A.incidence_data cut hcut hex hk _ (f.shifted_integrable g) (f.diagonal_integrable g)
    (f.pairs_nonneg g) (f.correlation_continuous g) hinv m hm heq hcap

end Mark
end FiniteBorsuk.RealTransfer.System
