module

public import FiniteBorsuk.MatrixSplitTower
public import FiniteBorsuk.MatrixSplitCountPoint

/-!
# Positive incidence mass at every fixed depth

In the split chart fixing W leaves an additive map of (Z,T).
The finite count at j! therefore works uniformly in j, including
all powers of two. No rank condition on the equations is needed.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split

open MeasureTheory Filter Topology
open scoped ENNReal Classical


open Pivot
attribute [local instance] baseMetric baseMeas
local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩

variable {k h b : ℕ}

/-- Reduction of the h integral equations to an additive map. -/
def equations (A : Equations k h) (n : ℕ) [NeZero n] :
    Block k k n →+ (Fin h → ZMod n) where
  toFun := Pivot.test A
  map_zero' := by ext; simp [Pivot.test]
  map_add' := by
    intro x y
    ext
    simp [Pivot.test, mul_add, Finset.sum_add_distrib]

def event (A : Equations k h) (b j : ℕ) : Set (Base k b) :=
  {x | equations A j.factorial ((2 : ZMod j.factorial) • C (project j x)) = 0}

theorem measurable_event (A : Equations k h) (b j : ℕ) :
    MeasurableSet (event A b j) :=
  ((isOpen_discrete {p : Level k b j |
    equations A j.factorial ((2 : ZMod j.factorial) • C p) = 0}).preimage
    (continuous_project j)).measurableSet

def incidence (A : Equations k h) (b : ℕ) (c : ℝ) (j : ℕ) : Measure (Base k b) :=
  ENNReal.ofReal (c * (j.factorial ^ h : ℕ)) • (law k b).restrict (event A b j)

instance incidence_finite (A : Equations k h) (b : ℕ) (c : ℝ) (j : ℕ) :
    IsFiniteMeasure (incidence A b c j) := by
  refine ⟨?_⟩
  rw [incidence, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem level_mass (A : Equations k h) {c : ℝ} (hc : 0 < c)
    {U : Set (Base k b)} (hu : IsOpen U)
    {i j : ℕ} (hi : ∀ x : Base k b, project i x = 1 → x ∈ U) (hij : i ≤ j) :
    c / (i.factorial ^ (2*k*b+k*k) : ℕ) ≤ (incidence A b c j).real U := by
  let L := equations A j.factorial
  let d := Nat.factorial_dvd_factorial hij
  refine mass_bound (law k b) (project j) (onto j) ?_ ?_ hu
    (point_configs b d L) ?_ (by positivity) (point_count b d L) hc
  · intro t
    exact (isOpen_discrete {t}).preimage (continuous_project j)
  · intro x y h z
    rw [map_mul,map_mul,h]
  · intro x hx
    obtain ⟨hv, he⟩ := (mem_point_configs _ d L).mp hx
    exact ⟨hi x ((x.prop i j hij).symm.trans he), hv⟩

/-- All identity neighborhoods retain a positive amount of mass after
normalizing by the full number of possible equation values. -/
theorem local_mass (A : Equations k h) {c : ℝ} (hc : 0 < c)
    (U : Set (Base k b)) (hu : IsOpen U) (h₀ : 1 ∈ U) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a ≤ (incidence A b c j).real U := by
  obtain ⟨i,hi⟩ := cylinder hu h₀
  have hp := Nat.factorial_pos i
  refine ⟨c / (i.factorial ^ (2*k*b+k*k) : ℕ), by positivity, ?_⟩
  exact (eventually_ge_atTop i).mono fun _ hij => level_mass A hc hu hi hij

end FiniteBorsuk.MatrixModel.Split
