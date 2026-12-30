import FiniteBorsuk.HeightMeasure

/-! The two marginal identities needed to balance the local incidence measure. -/

noncomputable section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
namespace FiniteBorsuk.Height

def omega8 := volume.real (ball (0 : EuclideanSpace ℝ (Fin 8)) 1)

def offset (y : Space) (s : ℝ) (z : Space) := ⟪y,z⟫ / (s * ‖z‖)

def profile (t : ℝ) := (max (1 - t^2) 0)^4

def slice (y : Space) (s : ℝ) (z : Space) :=
  omega8 * s^8 / ‖z‖ * profile (offset y s z)

/-- Unnormalized incidence measure restricted to the two open balls. -/
structure Slices (x y : Space) (s : ℝ) where
  Λ : Measure (Space × Space)
  finite : IsFiniteMeasure Λ
  support : ∀ᵐ z ∂Λ, z.1 ∈ ball x s ∧ z.2 ∈ ball y s ∧ ⟪z.1,z.2⟫ = 0
  first : ∀ (f : Space → ℝ) (C : ℝ), Measurable f → (∀ z, |f z| ≤ C) →
    (∫ z, f z.1 ∂Λ) = ∫ z in ball x s, f z * slice y s z
  second : ∀ (f : Space → ℝ) (C : ℝ), Measurable f → (∀ z, |f z| ≤ C) →
    (∫ z, f z.2 ∂Λ) = ∫ z in ball y s, f z * slice x s z

end FiniteBorsuk.Height
