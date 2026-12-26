import FiniteBorsuk.RealLaws

/-!
# Order nine with the actual lists, measures, and Fourier kernel

Three analytic statements remain as hypotheses. Each is a predicate on
specified objects. None refers to an independence or coloring bound.
-/

noncomputable section
open MeasureTheory Filter Topology ShadowVerification
open FiniteBorsuk.RealCap FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealTransfer.System

attribute [local instance] primeFact boolMetric ambientMetric ambientMeas
  residueTopology residueDiscrete digitsMetric digitsOpen

def axis (i : Fin 9) : S :=
  ⟨EuclideanSpace.single i (1 : ℝ), by simp⟩

theorem axes_orthogonal : inner ℝ (axis 0 : E) (axis 1 : E) = 0 := by
  simp [axis, EuclideanSpace.inner_single_left]

/-- The squared kernel scale cancels the radial Jacobians and
the angular density at zero. The latter is 35/32 in dimension 9. -/
def scale : ℝ := Real.sqrt (32 / 35) * (radiusMass 8 / radiusMass 7)

theorem scale_pos : 0 < scale :=
  mul_pos (Real.sqrt_pos.2 (by norm_num)) (div_pos (radiusMass_pos _) (radiusMass_pos _))

theorem scale_cancel :
    scale ^ 2 * (35 / 32) * (radiusMass 7 / radiusMass 8) ^ 2 = 1 := by
  rw [scale, mul_pow, Real.sq_sqrt (by norm_num)]
  have h₁ := (radiusMass_pos 7).ne'
  have h₂ := (radiusMass_pos 8).ne'
  field_simp

variable (A : System 9) [MeasurableSpace A.Params] [BorelSpace A.Params]

/-- Weak convergence of the normalized annular sums with one fixed
finite set of residue digits observed at a time. -/
def Riemann : Prop :=
  ∀ j m, Tendsto (fun r => (fullList A.lists j r).map (observe m)) atTop
    (𝓝 ((A.level (radii 8) j).map (observe m)))

/-- Uniformity over the congruence levels and all markings. -/
def Major : Prop :=
  ∃ D : ℝ, ∀ ν, (ν = A.target (radii 8) ∨ ∃ j, ν = A.level (radii 8) j) →
    ∀ P : ProbabilityMeasure (Ambient × Bool), P.map Prod.fst = ν →
      ∀ᵐ z ∂Measure.count.prod volume, ‖pair (realKernel scale) P z‖ ≤ mixedBound D z

/-- Real inversion for a single arithmetic character, without any
summation over denominators. -/
def Formula : Prop :=
  ∀ P : ProbabilityMeasure (Ambient × Bool), P.map Prod.fst = A.target (radii 8) →
    ∀ j, ∀ r : Frequency j,
      let f := (profile P A.continuous_chartPoint.measurable).fiber (radii 7 : Measure ℝ)
      A.characterIntegral (f.left.pairs f.right
        (OrthogonalIncidence.measure (axis 0) (axis 1))) r =
        ∫ x : ℝ, pair (realKernel scale) P (embedFrequency j r, x)

/-- All other inputs of the order-nine reduction are provided. -/
theorem real_nine (hr : A.Riemann) (hm : A.Major) (hi : A.Formula) (k : ℕ) :
    Augment.Obstruction (44+k) (45+k) := by
  obtain ⟨D, hD⟩ := hm
  have h := A.boxes scale_pos.le (A.level (radii 8))
    (fun j => tendsto_of_digit_limits (D := Cube) (hr j))
    (A.congruence_limit (radii 8)) hD
  exact real_from_formula A.lists A.nonzero h (axis 0) (axis 1) axes_orthogonal
    (radii 8) (radii 7) (radii_ac _ _) (A.chart_preserving (radii 8)) hi k

end FiniteBorsuk.RealTransfer.System
