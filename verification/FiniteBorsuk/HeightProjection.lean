import FiniteBorsuk.HeightOneStep

/-!
Masses on the real partition. A field records unnormalized masses and
is constant on each half-open cell after division by the volume.
-/

noncomputable section
open MeasureTheory Set Filter PointCount PointCount.Scales Truncation
open scoped Classical

namespace FiniteBorsuk.Height

def sideBox (i : ℕ) := box (invR i)
def addr (i : ℕ) := index (invR i)

theorem side_measure (i : ℕ) (u : Index) :
    volume.real (sideBox i u) = r i ^ 9 := cube_volume _ (r_pos i).le

theorem side_measurable (i : ℕ) (u : Index) :
    MeasurableSet (sideBox i u) := measurable_cube _ _

theorem side_finite (i : ℕ) (u : Index) :
    volume (sideBox i u) ≠ ⊤ := cube_finite _ _

theorem addr_iff {i : ℕ} {u : Index} {x : Space} :
    x ∈ sideBox i u ↔ addr i x = u := box_iff (invR_pos i)

theorem addr_measurable (i : ℕ) : Measurable (addr i) := by
  intro s _
  have he : addr i ⁻¹' s = ⋃ u ∈ s, sideBox i u := by
    ext x
    simp only [mem_preimage,mem_iUnion,exists_prop,addr_iff]
    exact ⟨fun hx => ⟨_,hx,rfl⟩,fun ⟨u,hu,eq⟩ => eq.symm ▸ hu⟩
  rw [he]
  exact MeasurableSet.biUnion (Set.to_countable s) fun u _ => side_measurable i u

structure Mass (i : ℕ) where
  val : Index → ℝ
  bounds : ∀ u, val u ∈ Icc 0 (r i ^ 9)
  meets : ∀ u, val u ≠ 0 → ∃ y ∈ shell, y ∈ sideBox i u

namespace Mass
variable {i : ℕ} (p : Mass i)

def density (x : Space) := p.val (addr i x) / r i ^ 9

theorem measurable : Measurable p.density :=
  (measurable_of_countable (fun u => p.val u / r i ^ 9)).comp (addr_measurable i)

theorem range (x : Space) : p.density x ∈ Icc 0 1 := by
  have hr : (0:ℝ) < r i ^ 9 := pow_pos (r_pos i) _
  exact ⟨div_nonneg (p.bounds _).1 hr.le,(div_le_one hr).mpr (p.bounds _).2⟩

theorem near {x : Space} (hx : p.density x ≠ 0) :
    ∃ y ∈ shell, dist x y ≤ 3 * r i := by
  obtain ⟨y,hy,hb⟩ := p.meets (addr i x) (fun h => hx (by rw [density,h,zero_div]))
  exact ⟨y,hy,cube_distance (r_pos _).le (mem_own_box (invR_pos _) x) hb⟩

theorem region_mem {x : Space} (hx : p.density x ≠ 0) : x ∈ region i := by
  obtain ⟨y,hy,d⟩ := p.near hx
  have h2 : ‖x‖ ≤ 2 := by
    have hy' : ‖y‖ ≤ 1 := hy.2
    have upper := (abs_le.mp ((abs_norm_sub_norm_le x y).trans d)).2
    linarith only [upper,hy',r_bound i]
  have b := mem_own_box (invR_pos i) x
  have h4 : dist x y ≤ 4 * (r i : ℝ) := by linarith only [d,r_pos i]
  exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨index_mem _ h2,x,b,y,hy,h4⟩,b⟩

theorem integrable_on {D : Set Space} (fin : volume D ≠ ⊤) :
    IntegrableOn p.density D := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr fin
  exact Integrable.of_bound p.measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (p.range x).1]
      exact (p.range x).2)

theorem inside_eq {u : Index} {x : Space} (hx : x ∈ sideBox i u) :
    p.density x = p.val u / r i ^ 9 := by
  rw [density,addr_iff.mp hx]

theorem cell_integral (u : Index) : (∫ x in sideBox i u, p.density x) = p.val u := by
  rw [setIntegral_congr_fun (side_measurable i u) (fun _ hx => p.inside_eq hx),
    setIntegral_const,side_measure,smul_eq_mul,mul_div_cancel₀]
  exact (pow_pos (r_pos i) _).ne'

def trunc (p : Mass i) (b : ℝ) (x : Space) := min (p.density x) b

theorem trunc_integrable {D : Set Space} (fin : volume D ≠ ⊤) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (p.trunc b) D := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr fin
  apply Integrable.of_bound (p.measurable.min measurable_const).aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (p.range x).1 hb)]
    exact (min_le_left _ _).trans (p.range x).2

theorem cell_trunc (u : Index) (b : ℝ) :
    (∫ x in sideBox i u, p.trunc b x) = min (p.val u) (b * r i ^ 9) := by
  have he : EqOn (p.trunc b) (fun _ => min (p.val u / r i ^ 9) b) (sideBox i u) :=
    fun _ hx => congrArg (fun z => min z b) (p.inside_eq hx)
  have hr := pow_pos (r_pos i) 9
  rw [setIntegral_congr_fun (side_measurable i u) he,setIntegral_const,side_measure,
    smul_eq_mul,mul_comm,min_mul_of_nonneg _ _ hr.le,div_mul_cancel₀ _ hr.ne']

theorem trunc_total {b : ℝ} (hb : 0 ≤ b) :
    (∫ x, p.trunc b x) = ∑ u ∈ active (invR i), min (p.val u) (b * r i ^ 9) := by
  have zero : ∀ x, x ∉ region i → p.trunc b x = 0 := by
    intro x hx
    have he : p.density x = 0 := by
      by_contra h
      exact hx (p.region_mem h)
    rw [trunc,he,min_eq_left hb]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  change (∫ x in ⋃ u ∈ active (invR i), sideBox i u, p.trunc b x) = _
  rw [integral_biUnion_finset _ (fun u _ => side_measurable i u)
    (fun _ _ _ _ h => box_disjoint (invR_pos _) h) (fun u _ => p.trunc_integrable (side_finite i u) hb)]
  exact Finset.sum_congr rfl fun u _ => p.cell_trunc u b

end Mass
end FiniteBorsuk.Height
