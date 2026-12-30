import FiniteBorsuk.DoubleCap
import FiniteBorsuk.HeightInitial
import FiniteBorsuk.HeightIntegration
import FiniteBorsuk.RationalSamples

/-!
Section 7.1 and the reduction of Theorem 1 to local estimates for
the actual pairs of lists in the good-center construction.
-/
noncomputable section
open MeasureTheory Configuration PointCount SieveData Amplification
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

theorem cap_bound : CapBound :=
  fun A hA h => RealCap.order_nine volume A hA.nullMeasurableSet h

def keep (x : Vector9) := decide (trimmed M N₄₄ T₄₄ x)

theorem kept_iff (x : Vector9) : keep x = true ↔ trimmed M N₄₄ T₄₄ x :=
  decide_eq_true_iff

/-- Exactly the local estimates on every equal-norm perpendicular
pair of good centers in the same prefix of a large sublist. -/
def LocalBounds :=
  ∀ (C : List Vector9) (h : C.Sublist Paper.A), cutoff Paper.n ≤ C.length →
    LocalEstimates (empirical h) C M N₄₄ tagOf keep

theorem edges_of_local (h : LocalBounds) : HeightEdges M N₄₄ u v :=
  Paper.from_integrals (K := ℝ) (fun C sub large =>
    Layers.integrals cap_bound (empirical sub) (initial_mass sub large) (h C sub large))

theorem count_of_local (h : LocalBounds) :
    CountBounds Paper.n (Selection.pow10 16000000) Paper.samples :=
  Paper.count (edges_of_local h)

theorem sample_of_local (h : LocalBounds) :
    ∃ t ∈ Paper.samples, Paper.EuclideanSample t := by
  obtain ⟨t,ht⟩ := Paper.exists_sample (edges_of_local h)
  exact ⟨t,ht,Paper.sample_metric ht⟩

end FiniteBorsuk.Height
