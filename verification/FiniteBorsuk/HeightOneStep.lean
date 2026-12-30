import FiniteBorsuk.HeightError
import FiniteBorsuk.HeightRecovery
import FiniteBorsuk.HeightDraw

/-!
The real integral estimate for a single arithmetic prefix, before
averaging over prefixes. The spatial function may depend on the full
parameter. The only support condition is that each nonzero value is
within one fine cell diameter of the shell.
-/
noncomputable section
open MeasureTheory Set Filter PointCount PointCount.Scales Truncation Metric
open scoped Function Classical
namespace FiniteBorsuk.Height

def region (i : ℕ) := ⋃ z ∈ active (invR i), box (invR i) z
def usable (i : ℕ) (z : Index) := eligible (corner (invR i) z) (r i) (s i)
def allUsable (i : ℕ) := ⋃ z ∈ active (invR i), usable i z

theorem region_small (i : ℕ) : region i ⊆ shell ∪ boundary (7 * r i) :=
  iUnion₂_subset fun _ hz => active_cover hz

theorem region_finite (i : ℕ) : volume (region i) ≠ ⊤ :=
  measure_ne_top_of_subset (region_small _) (compact_shell.union (compact_boundary _)).measure_ne_top

theorem loss_finite (i : ℕ) : volume (lossRegion i) ≠ ⊤ := by
  have sub : lossRegion i ⊆ shell ∪ boundary (7 * r i) := by
    refine union_subset subset_union_right (iUnion₂_subset fun z hz => ?_)
    exact sdiff_subset.trans (active_cover hz)
  exact measure_ne_top_of_subset sub (compact_shell.union (compact_boundary _)).measure_ne_top

theorem usable_subset (i : ℕ) (z : Index) : usable i z ⊆ box (invR i) z :=
  inter_subset_right.trans (inside_cube _ _ (s_pos i))

theorem usable_disjoint (i : ℕ) : Pairwise (Disjoint on usable i) :=
  fun j k ne => (box_disjoint (invR_pos i) ne).mono (usable_subset i j) (usable_subset i k)

theorem usable_measurable (i : ℕ) (z : Index) : MeasurableSet (usable i z) :=
  (compact_eligible _ _ _).measurableSet

theorem all_sub (i : ℕ) : allUsable i ⊆ region i :=
  iUnion₂_mono fun z _ => usable_subset i z

theorem miss_sub (i : ℕ) : region i \ allUsable i ⊆ lossRegion i := by
  rintro x ⟨h,hx⟩
  obtain ⟨z,hz,hb⟩ := mem_iUnion₂.mp h
  exact missed_center hz hb (fun hu => hx (mem_iUnion₂.mpr ⟨z,hz,hu⟩))

theorem near_region (i : ℕ) {x y z : Space} (hy : y ∈ shell)
    (hz : z ∈ ball 0 (s i)) (h : dist (x+z) y ≤ 3*r (i+1)) : x ∈ region i := by
  have d : dist x y ≤ 4*r i := by
    have p : dist x (x+z) < s i := by simpa [dist_eq_norm] using hz
    exact (dist_triangle x (x+z) y).trans
      (by linarith only [p,h,s_small i,ratio (R := ℝ) i,r_pos i,r_pos (i+1)])
  have b : ‖x‖ ≤ 2 := by
    have hy' : ‖y‖ ≤ 1 := hy.2
    have upper := (abs_le.mp ((abs_norm_sub_norm_le x y).trans d)).2
    linarith only [upper,hy',r_bound i]
  have hw := mem_own_box (invR_pos i) x
  exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨index_mem _ b,x,hw,y,hy,d⟩,hw⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {z : Ω → Space} {f : Space → Ω → ℝ}

def pieces (ν : Measure Ω) (z : Ω → Space) (f : Space → Ω → ℝ) (i : ℕ) (u : Index) :=
  cell ν (usable i u) (box (invR i) u) z f i

def accepted (ν : Measure Ω) (z : Ω → Space) (f : Space → Ω → ℝ) (i : ℕ) :=
  ⋃ u ∈ active (invR i), goodSet ν (usable i u) z f

omit [IsProbabilityMeasure ν] in
theorem accepted_shell (i : ℕ) : accepted ν z f i ⊆ shell :=
  iUnion₂_subset fun _ _ => inter_subset_left.trans (eligible_shell _ (r_pos i).le _)

omit [IsProbabilityMeasure ν] in
theorem accepted_compact (i : ℕ) (hc : Continuous (rate ν z f)) :
    IsCompact (accepted ν z f i) :=
  (active (invR i)).isCompact_biUnion fun _ _ =>
    (compact_eligible _ _ _).inter_right (isClosed_le continuous_const hc)

theorem accepted_volume (i : ℕ) (hz : Measurable z) (hf : Measurable (Function.uncurry f)) :
    volume.real (accepted ν z f i) =
      ∑ u ∈ active (invR i), (pieces ν z f i u).good := by
  apply measureReal_biUnion_finset
  · exact fun _ _ _ _ ne => (usable_disjoint i ne).mono inter_subset_left inter_subset_left
  · exact fun _ _ => goodSet_measurable (usable_measurable _ _) hz hf
  · exact fun _ _ => measure_ne_top_of_subset inter_subset_left
      (compact_eligible _ _ _).measure_ne_top

theorem one_step {i : ℕ} (hi : i < 16)
    (hz : Measurable z) (hf : Measurable (Function.uncurry f))
    (h : ∀ x ω, f x ω ∈ Icc (0:ℝ) 1)
    (noise : ∀ᵐ ω ∂ν, z ω ∈ ball (0:Space) (s i))
    (support : ∀ x ω, f x ω ≠ 0 → ∃ y ∈ shell, dist x y ≤ 3 * r (i+1)) :
    (∫ ω, ∫ x, min (f x ω) (c (i+1)) ∂volume ∂ν) / V ≤
      (∑ u ∈ active (invR i), (pieces ν z f i u).old) / V +
      (c (i+1) - c i) * (volume.real (accepted ν z f i) / V) + Cells.missed i := by
  have hb : (0:ℝ) ≤ c (i+1) :=
    (by norm_num : (0:ℝ) ≤ 1/1000000).trans (floor_bound _)
  have sup : ∀ᵐ ω ∂ν, ∀ x, x ∉ region i → f (x + z ω) ω = 0 := by
    filter_upwards [noise] with ω hω
    intro x hx
    by_contra ne
    obtain ⟨y,hy,d⟩ := support _ _ ne
    exact hx (near_region i hy hω d)
  have mU : MeasurableSet (allUsable i) :=
    (active (invR i)).measurableSet_biUnion fun _ _ => usable_measurable _ _
  have cover := omit_centers (region_finite i) (all_sub i) mU (miss_sub i)
    (loss_finite i) hz hf h sup hb
  have bounds (u : Index) : Cells.Bounds i (pieces ν z f i u) := by
    refine cell_bounds (usable_measurable _ _) (usable_subset _ _) (cube_finite _ _) hz hf h ?_ hi
    filter_upwards [noise] with ω hω
    exact fun x hx => shift_inside hx.2 hω
  have inte (u : Index) : IntegrableOn (localAverage ν z f (c (i+1))) (usable i u) := by
    have : IsFiniteMeasure (volume.restrict (usable i u)) :=
      isFiniteMeasure_restrict.mpr (compact_eligible _ _ _).measure_ne_top
    exact (shifted_integrable (U := usable i u) (ν := ν) hz hf h hb).integral_prod_left
  rw [allUsable,integral_biUnion_finset _ (fun u _ => usable_measurable i u)
    (fun _ _ _ _ ne => usable_disjoint i ne) (fun u _ => inte u)] at cover
  have total := Finset.sum_le_sum (s := active (invR i)) (fun u _ =>
    Cells.local_step hi (bounds u))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← accepted_volume i hz hf] at total
  have full := cover.trans (add_le_add total le_rfl)
  refine (div_le_div_of_nonneg_right full V_pos.le).trans ?_
  rw [add_div,add_div,mul_div_assoc,mul_div_assoc]
  exact add_le_add le_rfl (omitted_volume i)

end FiniteBorsuk.Height
