import FiniteBorsuk.HeightPacking
import FiniteBorsuk.HeightTerminal

/-! From a pair of equal-radius good centers in one prefix to the
integral estimates required by the finite counting argument. -/
noncomputable section
open Configuration PointCount PointCount.Scales
open MeasureTheory Set ShadowVerification.Spherical
open scoped Classical

namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

def CapBound := ∀ A : Set Direction, MeasurableSet A → Avoids A A →
      area (volume : Measure Space) A ≤ alpha

variable {J : ℕ} [NeZero J]

omit [NeZero J] in
theorem Layers.frac (p : Layers J) (i : ℕ) :
    goodFraction (p.good i) = p.G i := by
  rw [Layers.G,avg,goodFraction,div_mul_eq_div_div]

/-- The remaining estimates are local to the two lists determined by
the accepted centers. They have no counting or sampling conclusion
as a premise. -/
def LocalEstimates (p : Layers J) (C : List Vector9) (m N : ℕ)
    (tag : ∀ i, Vector9 → Tags (J^i)) (keep : Vector9 → Bool) :=
  ∀ i < 16, ∀ t x, x ∈ p.good i t → ∀ y, y ∈ p.good i t →
    ‖x‖ = ‖y‖ → inner ℝ x y = 0 →
    LocalCount.Inputs ℝ m (J^i) (invS i) N (128*m^2) (rectangle (Records.orth id)
      (localList C (tag i) keep (position N) (invS i) t x)
      (localList C (tag i) keep (position N) (invS i) t y))

theorem Layers.integrals (cap : CapBound) (p : Layers J) {C : List Vector9} {m N : ℕ}
    {tag : ∀ i, Vector9 → Tags (J^i)} {keep : Vector9 → Bool}
    (mass : 1/45 - 2/10000000 ≤ p.F 16) (h : LocalEstimates p C m N tag keep) :
    IntegralEstimates ℝ C N m J := by
  refine ⟨p.F,p.G,Cells.missed,alpha,sub_le_self _ (by positivity),alpha_identity,
    p.initial,mass,p.step,fun i _ => Cells.missed_le i,?_⟩
  intro i hi hg
  apply Centers.blocks
  rw [← p.frac] at hg
  exact partnered_of_local (p.good i) cap (p.compact i) (p.in_shell i) hg
    (invS_pos i) (tag_card _) (tag i) keep (position N) (h i hi)

end FiniteBorsuk.Height
