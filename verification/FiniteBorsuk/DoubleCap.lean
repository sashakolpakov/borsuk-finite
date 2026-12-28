import LeanShadow.DoubleCap
import LeanShadow.IncidenceDensityRecovery
import FiniteBorsuk.CapIntegrals
import Reduction

/-!
# Real cap and zero-incidence bound in order nine

LeanShadow (vendored under Apache 2.0) supplies the area inequality
and the construction of a representative by group density. The theorems
below evaluate its actual angular integral, and treat a radial selection
dominated by the support of a nonnegative function with zero pair moment.
-/

noncomputable section
open Set MeasureTheory Filter ShadowVerification ShadowVerification.Spherical
namespace FiniteBorsuk.RealCap

abbrev E := EuclideanSpace ℝ (Fin 9)
abbrev S := Sphere E

variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem order_nine (A : Set S) (hA : NullMeasurableSet A (probability μ))
    (hind : Avoids A A) :
    area μ A ≤ 1 - 177 / (128 * Real.sqrt 2) := by
  have hd : 2 < Module.finrank ℝ E := by simp [E]
  have h := DoubleCap.double_cap_bound μ hd A hA hind
  rw [← FiniteBorsuk.realCap]
  simpa only [DoubleCap.delta, CapFunctions.capMass, CapFunctions.normalizer,
    CapFunctions.sinPrimitive, Fintype.card_fin, show 9 - 2 = (7:ℕ) by decide] using h

theorem zero_incidence (a b : S) (hab : inner ℝ (a : E) (b : E) = 0)
    (A : Set S) (hA : MeasurableSet A)
    (hz : OrthogonalIncidence.measure a b (A ×ˢ A) = 0) :
    area μ A ≤ 1 - 177 / (128 * Real.sqrt 2) := by
  have h := IncidenceRecovery.representatives_avoid a b hab A A hA hA hz
  have hm := HaarDensity.representative_measurable A hA
  rw [← HaarDensity.representative_area μ A hA a]
  exact order_nine μ _ hm.nullMeasurableSet h

/-- The radial mass function g need only vanish where the incidence
profile f vanishes. They can use different equivalent radial densities. -/
theorem radial_bound (a b : S) (hab : inner ℝ (a : E) (b : E) = 0)
    {f g : S → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hg : Integrable g (probability μ))
    (hle : ∀ x, g x ≤ 1) (hs : ∀ x, f x = 0 → g x = 0)
    (hi : Integrable (fun p : S × S => f p.1 * f p.2) (OrthogonalIncidence.measure a b))
    (hz : ∫ p : S × S, f p.1 * f p.2 ∂(OrthogonalIncidence.measure a b) = 0) :
    (∫ x, g x ∂(probability μ)) ≤ 1 - 177 / (128 * Real.sqrt 2) := by
  let A := {x | 0 < f x}
  have hm : MeasurableSet A := measurableSet_lt measurable_const hf
  have h0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun p : S × S => mul_nonneg (hn p.1) (hn p.2)) hi).mp hz
  have hz' : OrthogonalIncidence.measure a b (A ×ˢ A) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h0)
    intro p hp
    exact (mul_pos (show 0 < f p.1 from hp.1) (show 0 < f p.2 from hp.2)).ne'
  apply le_trans _ (zero_incidence μ a b hab A hm hz')
  rw [area, ← integral_indicator_one hm]
  apply integral_mono hg ((integrable_const (1 : ℝ)).indicator hm)
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact hle x
  · rw [indicator_of_notMem hx, hs x (le_antisymm (not_lt.mp hx) (hn x))]

theorem strict (A : Set S) (hA : NullMeasurableSet A (probability μ))
    (hind : Avoids A A) : area μ A < 1 / 45 :=
  lt_of_le_of_lt (order_nine μ A hA hind) Finite44.cap_lt

end FiniteBorsuk.RealCap
