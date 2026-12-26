module

public import FiniteBorsuk.Marked
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Selecting the marked points of a weak limit

Every marked law has a measurable density in [0,1] with respect
to its first marginal. This holds for arbitrary marked laws, including
subsequential weak limits. The density can be pulled back along any
measurable parametrization with the prescribed distribution.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set

namespace FiniteBorsuk.Transfer

variable {Y : Type*} [MeasurableSpace Y]

def selected (P : ProbabilityMeasure (Y × Bool)) : Measure Y :=
  ((P : Measure (Y × Bool)).restrict {p | p.2 = true}).map Prod.fst

theorem selected_le (P : ProbabilityMeasure (Y × Bool)) :
    selected P ≤ (P.map Prod.fst : Measure Y) :=
  Measure.map_mono Measure.restrict_le_self measurable_fst

instance selected_finite (P : ProbabilityMeasure (Y × Bool)) : IsFiniteMeasure (selected P) :=
  isFiniteMeasure_of_le _ (selected_le P)

def density (P : ProbabilityMeasure (Y × Bool)) (y : Y) : ℝ :=
  min ((selected P).rnDeriv (P.map Prod.fst : Measure Y) y).toReal 1

theorem density_measurable (P : ProbabilityMeasure (Y × Bool)) : Measurable (density P) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const

theorem density_bounds (P : ProbabilityMeasure (Y × Bool)) (y : Y) :
    density P y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩

theorem density_integral (P : ProbabilityMeasure (Y × Bool)) (h : Y → ℝ) :
    (∫ y, density P y * h y ∂(P.map Prod.fst : Measure Y)) =
      ∫ y, h y ∂selected P := by
  refine Eq.trans ?_ (integral_toReal_rnDeriv_mul
    (Measure.absolutelyContinuous_of_le (selected_le P)) (f := h))
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le (selected_le P)] with y hy
  unfold density
  have he := ENNReal.toReal_mono ENNReal.one_ne_top (show _ ≤ (1 : ENNReal) from hy)
  rw [ENNReal.toReal_one] at he
  rw [min_eq_left he]

attribute [local instance] boolMetric
variable [MetricSpace Y] [CompactSpace Y]

theorem density_mass (P : ProbabilityMeasure (Y × Bool)) :
    score (weight Y) P = ∫ y, density P y ∂(P.map Prod.fst : Measure Y) := by
  let B : Set (Y × Bool) := {p | p.2 = true}
  have hm : MeasurableSet B := measurable_snd (measurableSet_singleton true)
  have he : (fun p => weight Y p) = B.indicator (1 : Y × Bool → ℝ) := by
    funext p
    change (if p.2 = true then (1:ℝ) else 0) = _
    by_cases hp : p.2 = true <;> simp [indicator, B, hp]
  have hd := density_integral P (fun _ => 1)
  simp only [mul_one, integral_const, smul_eq_mul] at hd
  unfold score
  rw [he, integral_indicator_one hm, hd]
  simp [selected, Measure.real, Measure.map_apply measurable_fst MeasurableSet.univ, B]

theorem pullback_mass (P : ProbabilityMeasure (Y × Bool))
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {π : Z → Y}
    (hp : MeasurePreserving π μ (P.map Prod.fst : Measure Y)) :
    score (weight Y) P = ∫ z, density P (π z) ∂μ := by
  rw [density_mass, ← hp.map_eq, integral_map hp.measurable.aemeasurable
    (density_measurable P).aestronglyMeasurable]

end FiniteBorsuk.Transfer
