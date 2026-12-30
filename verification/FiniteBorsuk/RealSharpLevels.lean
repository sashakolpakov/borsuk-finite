module

public import FiniteBorsuk.RealEquidistribution
public import FiniteBorsuk.RealSharpGrid

/-!
# Fixed residue tests for the arbitrary-dimensional real samples

Level j retains the whole real coordinate, all primes through j, and
the first j digits at each such prime in each coordinate.
The metric and measurable space on the domain agree with the choices
in RealLists when D is the real cube.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
open MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] primeFact

abbrev Digits (j : ℕ) := Fin d → Frequency j

abbrev residueTopology (n : ℕ) : TopologicalSpace (ZMod n) := ⊥
attribute [local instance] residueTopology
local instance residueDiscrete (n : ℕ) : DiscreteTopology (ZMod n) := ⟨rfl⟩
abbrev digitsMetric (j : ℕ) : MetricSpace (Digits j) :=
  TopologicalSpace.metrizableSpaceMetric (Digits j)
attribute [local instance] digitsMetric

/-- The reduction in the paper, including its trivial level zero. -/
def digits (j : ℕ) (x : Fin d → ScalarRing) : Digits j :=
  fun i p => PadicInt.toZModPow j (x i p.val)

private theorem continuous_digit {p : ℕ} [Fact p.Prime] (j : ℕ) :
    Continuous (PadicInt.toZModPow j : ℤ_[p] → ZMod (p ^ j)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply (continuousAt_const (y := PadicInt.toZModPow j x)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (p : ℝ) ^ (-(j : ℤ)) by positivity)]
    with y hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hy).le

theorem continuous_digits (j : ℕ) : Continuous (digits j) := by
  exact continuous_pi fun i => continuous_pi fun p =>
    (continuous_digit j).comp ((continuous_apply p.val).comp (continuous_apply i))

private theorem digit_lower {p : ℕ} [Fact p.Prime] {i j : ℕ} (h : i ≤ j)
    {x y : ℤ_[p]} (he : PadicInt.toZModPow j x = PadicInt.toZModPow j y) :
    PadicInt.toZModPow i x = PadicInt.toZModPow i y := by
  rw [← PadicInt.cast_toZModPow i j h x, ← PadicInt.cast_toZModPow i j h y, he]

theorem digits_nested (i j : ℕ) (h : i ≤ j) (x y : Fin d → ScalarRing)
    (he : digits j x = digits j y) : digits i x = digits i y := by
  funext l p
  exact digit_lower h (congrFun (congrFun he l) ⟨p.val, primesThrough_mono h p.prop⟩)

theorem digits_separate (x y : Fin d → ScalarRing)
    (he : ∀ j, digits j x = digits j y) : x = y := by
  funext l p
  apply PadicInt.ext_of_toZModPow.mp
  intro i
  let j := max i p.val
  have hp : p ∈ primesThrough j := by
    rw [primesThrough, Set.Finite.mem_toFinset]
    exact le_max_right i p.val
  exact digit_lower (le_max_left i p.val) (congrFun (congrFun (he j) l) ⟨p,hp⟩)

abbrev Compactification (D : Type*) := D × (Fin d → ScalarRing)

abbrev compactificationMetric (D : Type*) [MetricSpace D] : MetricSpace (Compactification D) :=
  TopologicalSpace.metrizableSpaceMetric (Compactification D)
attribute [local instance] compactificationMetric
abbrev compactificationMeas (D : Type*) [MetricSpace D] : MeasurableSpace (Compactification D) :=
  borel (Compactification D)
attribute [local instance] compactificationMeas
local instance compactificationBorel (D : Type*) [MetricSpace D] :
    BorelSpace (Compactification D) := ⟨rfl⟩

variable {D : Type*}

def observe (j : ℕ) (z : Compactification D) : D × Digits j := (z.1, digits j z.2)

theorem continuous_observe [MetricSpace D] (j : ℕ) :
    Continuous (observe (D := D) j) :=
  continuous_fst.prodMk ((continuous_digits j).comp continuous_snd)

theorem observe_nested (i j : ℕ) (h : i ≤ j) (x y : Compactification D)
    (he : observe j x = observe j y) : observe i x = observe i y :=
  Prod.ext (Prod.mk.inj he).1 (digits_nested i j h x.2 y.2 (Prod.mk.inj he).2)

theorem observe_separate (x y : Compactification D)
    (he : ∀ j, observe j x = observe j y) : x = y :=
  Prod.ext (Prod.mk.inj (he 0)).1 (digits_separate _ _ fun j => (Prod.mk.inj (he j)).2)

variable [MetricSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
  {P : ℕ → ProbabilityMeasure (Compactification D)} {μ : ProbabilityMeasure (Compactification D)}

local instance digitsOpen (D : Type*) [MetricSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] (j : ℕ) : OpensMeasurableSpace (D × Digits j) :=
  inferInstance

/-- First limit. Convergence at each fixed level jointly with the real
coordinate implies weak convergence of the complete laws. -/
theorem tendsto_of_digit_limits
    (h : ∀ j, Tendsto (fun r => (P r).map (observe j)) atTop (𝓝 (μ.map (observe j)))) :
    Tendsto P atTop (𝓝 μ) :=
  tendsto_of_levels observe continuous_observe observe_nested observe_separate h

/-- Second limit. Agreement at every fixed level eventually suffices. -/
theorem tendsto_of_eventual_digits
    (h : ∀ j, ∀ᶠ r in atTop, (P r).map (observe j) = μ.map (observe j)) :
    Tendsto P atTop (𝓝 μ) :=
  tendsto_of_eventually_levels observe continuous_observe observe_nested observe_separate h

/-- In particular it suffices to check a single equality at stage j,
for that stage's own modulus. -/
theorem tendsto_of_matching_digits
    (h : ∀ᶠ j in atTop, (P j).map (observe j) = μ.map (observe j)) :
    Tendsto P atTop (𝓝 μ) :=
  tendsto_of_matching_levels observe continuous_observe observe_nested observe_separate
    tendsto_id h

end FiniteBorsuk.RealSharp.System
