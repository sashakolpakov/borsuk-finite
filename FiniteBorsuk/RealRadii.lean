module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Radial probabilities for the annulus

On [1/2, 1], the measure with density proportional to x^k is equivalent
to restricted Lebesgue measure for every natural k. In dimension nine
the volume law uses k = 8 and the incidence law uses k = 7.
-/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace FiniteBorsuk.RealTransfer.System

/-- Mass of the unnormalized radial density. -/
def radiusMass (k : ℕ) : ℝ := (1 - (1 / 2 : ℝ)^(k + 1)) / (k + 1)

theorem radiusMass_pos (k : ℕ) : 0 < radiusMass k := by
  unfold radiusMass
  exact div_pos (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num)
    (Nat.succ_ne_zero k))) (by positivity)

theorem radiusMass_eq (k : ℕ) :
    (∫ x in Set.Icc (1 / 2 : ℝ) 1, x^k) = radiusMass k := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_pow, one_pow, radiusMass]

private theorem density_pos (k : ℕ) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (1 / 2 : ℝ) 1), 0 < x^k / radiusMass k := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact div_pos (pow_pos ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1) k)
    (radiusMass_pos k)

private theorem density_continuous (k : ℕ) :
    Continuous (fun x : ℝ => x^k / radiusMass k) :=
  (continuous_id.pow k).div_const _

/-- Probability with density x^k divided by its mass on [1/2, 1]. -/
def radii (k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(volume.restrict (Set.Icc (1 / 2 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal (x^k / radiusMass k)), by
    constructor
    have hi : IntegrableOn (fun x : ℝ => x^k / radiusMass k) (Set.Icc (1 / 2) 1) :=
      (density_continuous k).integrableOn_Icc
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi ((density_pos k).mono fun _ h => h.le),
      integral_div, radiusMass_eq, div_self (radiusMass_pos k).ne', ENNReal.ofReal_one]⟩

theorem radii_ac_restrict (k : ℕ) :
    (radii k : Measure ℝ) ≪ volume.restrict (Set.Icc (1 / 2 : ℝ) 1) :=
  withDensity_absolutelyContinuous _ _

theorem restrict_ac_radii (k : ℕ) :
    volume.restrict (Set.Icc (1 / 2 : ℝ) 1) ≪ (radii k : Measure ℝ) :=
  withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp (density_continuous k).measurable).aemeasurable
    ((density_pos k).mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')

theorem radii_ac (k l : ℕ) : (radii k : Measure ℝ) ≪ (radii l : Measure ℝ) :=
  (radii_ac_restrict k).trans (restrict_ac_radii l)

theorem radii_ae (k : ℕ) :
    ∀ᵐ x ∂(radii k : Measure ℝ), x ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  (radii_ac_restrict k).ae_le (ae_restrict_mem measurableSet_Icc)

/-- Evaluation against the normalized real density, for arbitrary test functions. -/
theorem integral_radii (k : ℕ) (f : ℝ → ℝ) :
    (∫ x, f x ∂(radii k : Measure ℝ)) =
      (∫ x in Set.Icc (1 / 2 : ℝ) 1, x^k * f x) / radiusMass k := by
  change (∫ x, f x ∂(volume.restrict (Set.Icc (1 / 2 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal (x^k / radiusMass k))) = _
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x^k / radiusMass k)) :=
    ENNReal.measurable_ofReal.comp (density_continuous k).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  filter_upwards [density_pos k] with x hx
  simp only [ENNReal.toReal_ofReal hx.le, smul_eq_mul, div_mul_eq_mul_div]

end FiniteBorsuk.RealTransfer.System
