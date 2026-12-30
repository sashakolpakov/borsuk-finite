import PointCount.Scales
import FiniteBorsuk.HeightBoundary
import FiniteBorsuk.HeightMesh

/-!
Eligible centers and the total boundary loss in the real grid.
The active cells meet the 4r-neighborhood of the annulus. Their
diameter bound puts the entire union in its 7r-neighborhood.
-/

noncomputable section
open MeasureTheory Set Metric PointCount
open scoped Classical

namespace FiniteBorsuk.Height

theorem next_box {i : ℕ} {x y : Space}
    (hx : x ∈ box (Scales.invR (i+1)) (index (Scales.invR (i+1)) y)) :
    x ∈ box (Scales.invR i) (index (Scales.invR i) y) :=
  (box_iff (Scales.invR_pos _)).mpr (nested_index (Scales.invR_pos _) (Scales.grid_nested i) ((box_iff (Scales.invR_pos _)).mp hx))

def core (r : ℝ) : Set Space := {x | ‖x‖ ∈ Icc (1/2+4*r) (1-4*r)}
def eligible (a : Corner) (r s : ℝ) := core r ∩ inside a r s

theorem compact_eligible (a : Corner) (r s : ℝ) : IsCompact (eligible a r s) :=
  (compact_inside a r s).inter_left (isClosed_Icc.preimage continuous_norm)

theorem eligible_shell (a : Corner) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    eligible a r s ⊆ shell := by
  intro x hx
  have hx' : ‖x‖ ∈ Icc (1/2+4*r) (1-4*r) := hx.1
  exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩

theorem expansion {x y : Space} {h : ℝ} (hy : y ∈ shell) (hd : dist x y ≤ h) :
    x ∈ shell ∪ boundary h := by
  have near := abs_le.mp ((abs_norm_sub_norm_le x y).trans hd)
  obtain ⟨hl,hu⟩ : ‖y‖ ∈ Icc (1/2:ℝ) 1 := hy
  by_cases l : ‖x‖ < 1/2
  · exact Or.inr (Or.inl (band_iff.mpr ⟨by linarith,by linarith⟩))
  by_cases u : 1 < ‖x‖
  · exact Or.inr (Or.inr (band_iff.mpr ⟨by linarith,by linarith⟩))
  exact Or.inl ⟨le_of_not_gt l,le_of_not_gt u⟩

theorem expanded_or_core {x : Space} {r : ℝ} (_hr : 0 ≤ r)
    (hx : x ∈ shell ∪ boundary (7*r)) : x ∈ boundary (7*r) ∨ x ∈ core r := by
  rcases hx with hx | hx
  · obtain ⟨l,u⟩ : ‖x‖ ∈ Icc (1/2:ℝ) 1 := hx
    by_cases hl : ‖x‖ < 1/2+4*r
    · exact Or.inl (Or.inl (band_iff.mpr ⟨by linarith,by linarith⟩))
    by_cases hu : 1-4*r < ‖x‖
    · exact Or.inl (Or.inr (band_iff.mpr ⟨by linarith,by linarith⟩))
    exact Or.inr ⟨le_of_not_gt hl,le_of_not_gt hu⟩
  · exact Or.inl hx

def active (n : ℕ) : Finset Index := (indices n).filter fun z =>
  ∃ x ∈ box n z, ∃ y ∈ shell, dist x y ≤ 4 * (n:ℝ)⁻¹

def strips (n : ℕ) (s : ℝ) :=
  ⋃ z ∈ active n, box n z \ inside (corner n z) (n:ℝ)⁻¹ s

theorem active_cover {n : ℕ} {z : Index} (hz : z ∈ active n) :
    box n z ⊆ shell ∪ boundary (7 * (n:ℝ)⁻¹) := by
  intro x hx
  obtain ⟨_,w,hw,y,hy,hd⟩ := Finset.mem_filter.mp hz
  apply expansion hy
  have ht := cube_distance (by positivity : 0 ≤ (n:ℝ)⁻¹) hx hw
  exact (dist_triangle x w y).trans (by linarith only [ht,hd])

theorem active_volume {n : ℕ} (hn : 0 < n) (hr : 7 * (n:ℝ)⁻¹ ≤ 1/100) :
    (∑ z ∈ active n, volume.real (box n z)) ≤ V + 500*(7 * (n:ℝ)⁻¹) := by
  have h : (⋃ z ∈ active n, box n z) ⊆ shell ∪ boundary (7 * (n:ℝ)⁻¹) :=
    iUnion₂_subset fun _ hz => active_cover hz
  rw [← measureReal_biUnion_finset (f := box n) (s := active n)
    (fun _ _ _ _ h => box_disjoint hn h)
    (fun _ _ => measurable_cube _ _) (fun _ _ => cube_finite _ _)]
  exact (measureReal_mono h (compact_shell.union (compact_boundary _)).measure_ne_top).trans
    (expanded_volume ⟨by positivity,hr⟩)

theorem strips_volume {n : ℕ} (hn : 0 < n) (hr : 7 * (n:ℝ)⁻¹ ≤ 1/100)
    {s : ℝ} (hs : 0 < s) (h : 2*s ≤ (n:ℝ)⁻¹) :
    volume.real (strips n s) ≤ (18*s / (n:ℝ)⁻¹) * (V + 500*(7 * (n:ℝ)⁻¹)) := by
  have hr' : 0 < (n:ℝ)⁻¹ := by positivity
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (active_volume hn hr) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => (strip_bound _ hs h).trans_eq ?_
  rw [box,cube_volume _ hr'.le]
  field_simp

theorem missed_center {n : ℕ} {s : ℝ} {z : Index} (hz : z ∈ active n)
    {x : Space} (hx : x ∈ box n z) (he : x ∉ eligible (corner n z) (n:ℝ)⁻¹ s) :
    x ∈ boundary (7 * (n:ℝ)⁻¹) ∪ strips n s := by
  rcases expanded_or_core (by positivity) (active_cover hz hx) with h | h
  · exact Or.inl h
  exact Or.inr (mem_iUnion₂.mpr ⟨z,hz,hx,fun hi => he ⟨h,hi⟩⟩)

end FiniteBorsuk.Height
