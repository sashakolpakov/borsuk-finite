module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# A compact-set obstruction to agreement of all moments

Take high powers of a continuous kernel attaining 2 on the forbidden
relation. If A is independent, these powers on a compact subset of A
grow strictly slower than their full row averages. Their contribution
from the discarded part is controlled by the column averages.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology

namespace FiniteBorsuk.RankCap

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

omit [T2Space X] [μ.IsOpenPosMeasure] in
private theorem kernel_bound (A C : Set X) (hC : MeasurableSet C) (hsub : C ⊆ A)
    (f : X → X → ℝ) (hc : Continuous f.uncurry) (hn : ∀ x y, 0 ≤ f x y)
    (hs : ∀ x y, f x y = f y x) {I M : ℝ}
    (hi : ∀ x, (∫ y, f x y ∂μ) = I)
    (ha : ∀ x, (∫ y in A, f x y ∂μ) = μ.real A * I)
    (hb : ∀ x ∈ C, ∀ y ∈ C, f x y ≤ M) :
    (μ.real A * μ.real C - (μ.real A - μ.real C)) * I ≤ μ.real C^2 * M := by
  have hf (x : X) : Integrable (f x) μ :=
    (show Continuous (f x) from hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₁ (x : X) (hx : x ∈ C) :
      μ.real A * I - μ.real C * M ≤ ∫ y in A \ C, f x y ∂μ := by
    rw [setIntegral_sdiff hC (hf x).integrableOn hsub,ha]
    apply sub_le_sub_left
    have h := setIntegral_mono_on (hf x).integrableOn (integrable_const M) hC (hb x hx)
    rwa [setIntegral_const,smul_eq_mul] at h
  have h₂ (y : X) : (∫ x in C, f x y ∂μ) ≤ I := by
    simp_rw [fun x => hs x y]
    rw [← hi y]
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (hn y)) (hf y)
  have hpair : Integrable (Function.uncurry f) ((μ.restrict C).prod (μ.restrict (A \ C))) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := setIntegral_ge_of_const_le_real hC (measure_ne_top _ _) h₁ hpair.integral_prod_left
  rw [integral_integral_swap hpair] at h
  have h' := integral_mono hpair.integral_prod_right (integrable_const I) h₂
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,measureReal_sdiff hsub hC] at h'
  linarith only [h.trans h']

theorem kernel_conflict [μ.InnerRegularCompactLTTop] {A : Set X} (hA : MeasurableSet A)
    (hp : 0 < μ.real A) (f : X → X → ℝ) (hc : Continuous f.uncurry)
    (hn : ∀ x y, 0 ≤ f x y) (hs : ∀ x y, f x y = f y x)
    (hl : ∀ x ∈ A, ∀ y ∈ A, f x y < 2) (ht : ∃ x y, f x y = 2)
    (hrow : ∀ j : ℕ, ∃ I : ℝ, (∀ x, (∫ y, f x y ^ j ∂μ) = I) ∧
      (∀ x, (∫ y in A, f x y ^ j ∂μ) = μ.real A * I)) : False := by
  have hle : μ.real A ≤ 1 := measureReal_le_one
  have hp' : 0 < μ.real A - (μ.real A)^2/4 := by nlinarith
  have hlt : μ.real A - (μ.real A)^2/4 < μ.real A := by nlinarith
  obtain ⟨C,hsub,hC,hc'⟩ := hA.exists_lt_isCompact_of_ne_top (measure_ne_top μ A)
    ((ENNReal.ofReal_lt_iff_lt_toReal hp'.le (measure_ne_top μ A)).mpr hlt)
  have hC' := (ENNReal.ofReal_lt_iff_lt_toReal hp'.le (measure_ne_top μ C)).mp hc'
  change μ.real A - (μ.real A)^2/4 < μ.real C at hC'
  have hcp := hp'.trans hC'
  have hne : C.Nonempty := nonempty_of_measure_ne_zero
    (fun h : μ C = 0 => hcp.ne' (by simp [measureReal_def,h]))
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := (hC.prod hC).exists_isMaxOn (hne.prod hne) hc.continuousOn
  have hm := hl a (hsub hab.1) b (hsub hab.2)
  obtain ⟨d,hmd,hd⟩ := exists_between hm
  have hd' := (hn a b).trans_lt hmd
  obtain ⟨x,y,hxy⟩ := ht
  let U := {z | d < f x z}
  have hu : IsOpen U := isOpen_lt continuous_const (show Continuous (f x) from
    hc.comp (continuous_const.prodMk continuous_id))
  have hup : 0 < μ.real U := ENNReal.toReal_pos
    (hu.measure_pos μ ⟨y,show d < f x y from hd.trans_eq hxy.symm⟩).ne' (measure_ne_top _ _)
  let c := μ.real A * μ.real C - (μ.real A - μ.real C)
  have hpos : 0 < c := by
    unfold c
    have he : μ.real A/2 < μ.real C := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left he hp]
  have hh (j : ℕ) : c * μ.real U ≤ μ.real C ^ 2 * (f a b / d)^j := by
    obtain ⟨I,hi,ha⟩ := hrow j
    have h₁ : d^j * μ.real U ≤ I := by
      rw [← hi x]
      have hh : Integrable (fun z => f x z ^ j) μ :=
        ((show Continuous (f x) from hc.comp
          (continuous_const.prodMk continuous_id)).pow j).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact (setIntegral_ge_of_const_le_real hu.measurableSet (measure_ne_top μ U)
        (fun z hz => pow_le_pow_left₀ hd'.le (le_of_lt hz) j) hh.integrableOn).trans
        (integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall (fun z => pow_nonneg (hn x z) j)) hh)
    have h₂ := kernel_bound A C hC.measurableSet hsub (fun x y => f x y ^ j) (hc.pow j)
      (fun x y => pow_nonneg (hn x y) j) (fun x y => by rw [hs x y]) hi ha
      (M:=(f a b)^j) (fun x hx y hy => pow_le_pow_left₀ (hn x y)
        (hmax (show (x,y) ∈ C ×ˢ C from ⟨hx,hy⟩)) j)
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hd' j)]
    exact (show c * μ.real U * d^j = c * (d^j * μ.real U) by ring).le.trans
      ((mul_le_mul_of_nonneg_left h₁ hpos.le).trans h₂)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (hn a b) hd'.le) ((div_lt_one hd').mpr hmd)).const_mul (μ.real C^2)
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hh)
  rw [mul_zero] at h
  exact (mul_pos hpos hup).not_ge h

end FiniteBorsuk.RankCap
