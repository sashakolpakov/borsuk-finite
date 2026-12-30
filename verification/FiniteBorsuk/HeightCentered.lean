import FiniteBorsuk.HeightBoundary
import FiniteBorsuk.HeightCubes
import PointCount.PrefixTotals

/-!
The centered cubes in Section 7.1. Fix any location z in real space.
The integer vectors whose cubes contain z form a translated box with
exactly M choices per coordinate, even on a face of a cube.
-/
noncomputable section
open MeasureTheory Set Metric Configuration PointCount
open scoped Classical

namespace FiniteBorsuk.Height
def position (N : ℝ) (x : Vector9) : Space := WithLp.toLp 2 fun i => (x i : ℝ) / N

def centerCube (M : ℕ) (N : ℝ) (x : Vector9) : Set Space :=
  cube (fun i => (x i : ℝ) / N - M/N/2) (M/N)

def anchor (M : ℕ) (N : ℝ) (z : Space) : Vector9 :=
  fun i => ⌊z i * N - M/2⌋ + 1

theorem center_measurable (M : ℕ) (N : ℝ) (x : Vector9) : MeasurableSet (centerCube M N x) :=
  measurable_cube _ _

theorem center_volume (M : ℕ) {N : ℝ} (hN : 0 < N) (x : Vector9) :
    volume.real (centerCube M N x) = (M/N)^9 := cube_volume _ (by positivity)

private theorem floor_window (m : ℕ) (a : ℝ) (x : ℤ) :
    (⌊a⌋ + 1 ≤ x ∧ x < ⌊a⌋ + 1 + m) ↔ a < (x:ℝ) ∧ (x:ℝ) ≤ a + m := by
  have h : x ≤ ⌊a⌋ + (m:ℤ) ↔ (x:ℝ) ≤ a + m := by
    rw [← Int.floor_add_natCast,Int.le_floor]
  rw [← h,← Int.floor_lt]
  omega

theorem center_iff (M : ℕ) {N : ℝ} (hN : 0 < N) (z : Space) (x : Vector9) :
    z ∈ centerCube M N x ↔ x ∈ Prefix.box (anchor M N z) M := by
  rw [centerCube,cube_iff,Prefix.mem_box,Prefix.Inside]
  refine forall_congr' fun i => ?_
  rw [anchor,floor_window]
  have eq : (M:ℝ) / N / 2 = ((M:ℝ)/2) / N := div_right_comm _ _ _
  rw [eq,← sub_div,← add_div,div_le_iff₀ hN,lt_div_iff₀ hN]
  constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith

theorem center_distance (M : ℕ) {N : ℝ} (hN : 0 < N) {x : Vector9} {z : Space}
    (hz : z ∈ centerCube M N x) : dist z (position N x) ≤ 3*(M/N/2) := by
  apply distance_of_coord (by positivity)
  intro i
  change |z i - (x i : ℝ)/N| ≤ _
  rw [abs_le]
  have h := cube_iff.mp hz i
  constructor <;> linarith

theorem position_norm (N : ℝ) (x : Vector9) :
    ‖position N x‖ ^ 2 = (dot x x : ℝ) / N^2 := by
  rw [EuclideanSpace.norm_sq_eq,dot,← Fin.sum_univ_def,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(x i : ℝ) / N‖ ^ 2 = _
  rw [Real.norm_eq_abs,sq_abs,div_pow,Int.cast_mul,sq]

theorem position_shell {N : ℕ} (hN : 0 < N) {x : Vector9}
    (lo : (N:ℤ)^2 ≤ 4 * dot x x) (hi : dot x x ≤ (N:ℤ)^2) :
    position N x ∈ shell := by
  have h0 := norm_nonneg (position N x)
  have hp : (0:ℝ) < (N:ℝ)^2 := by positivity
  have l : (1/2:ℝ)^2 ≤ ‖position N x‖ ^ 2 := by
    have a : (N:ℝ)^2 ≤ 4 * (dot x x : ℝ) := by exact_mod_cast lo
    rw [position_norm, le_div_iff₀ hp]
    linarith only [a]
  have u : ‖position N x‖ ^ 2 ≤ (1:ℝ)^2 := by
    rw [position_norm,div_le_iff₀ hp,one_pow,one_mul]
    exact_mod_cast hi
  exact ⟨le_of_sq_le_sq l h0,le_of_sq_le_sq u zero_le_one⟩

def trimmed (M : ℕ) (N T : ℝ) (x : Vector9) : Prop :=
  ‖position N x‖ ∈ Icc (1/2 + 2*(M/N)*T) (1 - 2*(M/N)*T)

theorem center_subset (M : ℕ) {N : ℝ} (hN : 0 < N) {x : Vector9}
    {T : ℝ} (hT : 1 ≤ T) (trim : trimmed M N T x) : centerCube M N x ⊆ shell := by
  intro z hz
  have d := abs_le.mp ((abs_norm_sub_norm_le z (position N x)).trans (center_distance M hN hz))
  have nn : (0:ℝ) ≤ M/N := by positivity
  have large := mul_le_mul_of_nonneg_left hT nn
  constructor <;> linarith only [nn,large,trim.1,trim.2,d.1,d.2]

end FiniteBorsuk.Height
