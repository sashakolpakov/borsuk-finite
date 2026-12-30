import FiniteBorsuk.HeightLocal

/-!
Fine spatial cells that meet one of the small balls. The entire
patch lies in the enlarged ball. Every vector contributing to a
child field on this patch already belongs to the nearby list.
-/
noncomputable section
open Set Metric MeasureTheory PointCount Scales Configuration SieveData
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

theorem fine_step (i : ℕ) : r (i+1) = (1/10^15:ℝ) * s i ^ 2 := by
  rw [r,invR_succ,s,Selection.pow10,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,mul_inv,inv_pow,one_div]

theorem fine_small (i : ℕ) : r (i+1) ≤ (s i : ℝ)/10^10 := by
  have hs : (s i:ℝ) ≤ 1 := by linarith [r_bound i,s_small i]
  rw [fine_step]
  nlinarith [s_pos i]

def patchIds (i : ℕ) (x : Space) := (indices (invR (i+1))).filter fun u =>
  ∃ z ∈ ball x (s i), z ∈ sideBox (i+1) u

def finePatch (i : ℕ) (x : Space) := ⋃ u ∈ patchIds i x, sideBox (i+1) u

theorem patch_meas (i : ℕ) (x : Space) : MeasurableSet (finePatch i x) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => side_measurable _ _

variable {i : ℕ} {x z : Space}

theorem patch_iff : z ∈ finePatch i x ↔ addr (i+1) z ∈ patchIds i x := by
  simp only [finePatch,mem_iUnion,exists_prop,addr_iff]
  exact ⟨fun ⟨u,hu,e⟩ => e.symm ▸ hu,fun hz => ⟨_,hz,rfl⟩⟩

theorem in_patch (sub : ball x (s i) ⊆ shell) : ball x (s i) ⊆ finePatch i x := by
  intro z hz
  exact patch_iff.mpr (Finset.mem_filter.mpr
    ⟨index_mem _ ((sub hz).2.trans (by norm_num)),z,hz,addr_iff.mpr rfl⟩)

theorem patch_close (hz : z ∈ finePatch i x) :
    dist x z ≤ s i + 3 * (r (i+1):ℝ) := by
  obtain ⟨w,hw,hb⟩ := (Finset.mem_filter.mp (patch_iff.mp hz)).2
  refine (dist_triangle x w z).trans (add_le_add ?_ ?_)
  · rw [dist_comm]; exact (mem_ball.mp hw).le
  · exact cube_distance (r_pos (i+1)).le hb (mem_own_box (invR_pos _) z)

theorem patch_enlarged (i : ℕ) (x : Space) :
    finePatch i x ⊆ closedBall x (1.01 * s i) := by
  intro z hz
  rw [mem_closedBall,dist_comm]
  linarith only [patch_close hz,fine_small i,s_pos i]

theorem patch_finite (i : ℕ) (x : Space) : volume (finePatch i x) ≠ ⊤ :=
  measure_ne_top_of_subset (patch_enlarged i x) measure_closedBall_lt_top.ne

theorem patch_volume (i : ℕ) (x : Space) :
    volume.real (finePatch i x) ≤ 4 * (s i:ℝ)^9 :=
  (measureReal_mono (patch_enlarged i x) measure_closedBall_lt_top.ne).trans (local_volume i x)

variable {C : List Vector9} {t : Tags (J^i)} {b : Tags J} {a : Vector9}

theorem hit_in_list (h : C.Sublist Paper.A) (hi : i < 16)
    (hz : z ∈ finePatch i x)
    (ha : a ∈ (trimmedSet h).portion (i+1) (extend J i (t,b)))
    (hc : z ∈ centerCube M N₄₄ a) :
    a ∈ nearby C i t x := by
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
  have mem := (trimmedSet h).subset _ ha
  have ht := tag_spec (i := i+1) hi mem
  rw [he] at ht
  have hp := prefix_unique hi.le (tag_spec hi.le mem) (parent_prefix ht)
  obtain ⟨hm,hs⟩ := Finset.mem_filter.mp ha
  apply mem_nearby.mpr
  refine ⟨List.mem_toFinset.mp hm,hs,hp,(dist_triangle x z _).trans ?_⟩
  linarith only [patch_close hz,fine_small i,mesh_tiny hi,
    center_distance M real_height_pos hc,s_pos i]

end FiniteBorsuk.Height
