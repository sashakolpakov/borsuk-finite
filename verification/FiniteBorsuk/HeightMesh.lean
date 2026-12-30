module

public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import FiniteBorsuk.HeightCubes

/-!
Grid partitions for the real conditional averages in Section 7.1.
The corner coordinates scale with the integer reciprocal width.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped Classical Function

namespace FiniteBorsuk.Height
abbrev Index := Fin 9 → ℤ

def index (n : ℕ) (x : Space) : Index := fun i => ⌊x i * n⌋
def corner (n : ℕ) (z : Index) : Corner := fun i => (z i : ℝ) / n
def box (n : ℕ) (z : Index) := cube (corner n z) (n : ℝ)⁻¹

theorem box_iff {n : ℕ} (hn : 0 < n) {x : Space} {z : Index} :
    x ∈ box n z ↔ index n x = z := by
  have hp : (0:ℝ) < n := by positivity
  rw [box,cube_iff,funext_iff]
  refine forall_congr' fun i => ?_
  rw [corner,index,Int.floor_eq_iff,div_le_iff₀ hp,← one_div,← add_div,lt_div_iff₀ hp]

theorem mem_own_box {n : ℕ} (hn : 0 < n) (x : Space) : x ∈ box n (index n x) :=
  (box_iff hn).mpr rfl

theorem box_disjoint {n : ℕ} (hn : 0 < n) : Pairwise (Disjoint on fun z => box n z) := by
  intro i j h
  exact disjoint_left.mpr fun _ hi hj => h (((box_iff hn).mp hi).symm.trans ((box_iff hn).mp hj))

theorem nested_index {n m : ℕ} (hm : 0 < m) (div : n ∣ m)
    {x y : Space} (h : index m x = index m y) : index n x = index n y := by
  obtain ⟨d,rfl⟩ := div
  have hd : 0 < d := Nat.pos_of_mul_pos_left hm
  have hd' : (0:ℝ) < d := by positivity
  ext i
  have compare (v : Space) (z : ℤ) :
      z ≤ index n v i ↔ z*d ≤ index (n*d) v i := by
    simp only [index, Int.le_floor, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [← mul_assoc, mul_le_mul_iff_left₀ hd']
  exact le_antisymm
    ((compare _ _).mpr (by rw [← h]; exact (compare _ _).mp le_rfl))
    ((compare _ _).mpr (by rw [h]; exact (compare _ _).mp le_rfl))

def indices (n : ℕ) : Finset Index :=
  Finset.Icc (fun _ => -(2 * n : ℤ)) (fun _ => (2 * n : ℤ))

theorem index_mem (n : ℕ) {x : Space} (hx : ‖x‖ ≤ 2) : index n x ∈ indices n := by
  apply Finset.mem_Icc.mpr
  have ha (i : Fin 9) := abs_le.mp (show |x i| ≤ 2 by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans hx)
  constructor
  · intro i
    apply Int.le_floor.mpr
    push_cast
    simpa only [neg_mul] using mul_le_mul_of_nonneg_right (ha i).1 (Nat.cast_nonneg n)
  · intro i
    change ⌊x i * n⌋ ≤ (2 * n : ℤ)
    have h := Int.floor_mono (mul_le_mul_of_nonneg_right (ha i).2 (Nat.cast_nonneg n))
    rwa [show (2:ℝ) * n = ((2 * n : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast] at h

end FiniteBorsuk.Height
