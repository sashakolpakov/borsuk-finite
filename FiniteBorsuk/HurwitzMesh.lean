module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Translated mesh sums on a Jordan measurable region

At fixed congruence modulus the half-open cubes based at the admissible
vertices have side q/N. Rounding down in each coordinate lets us integrate
the step functions exactly and control their supports, including cells
which cross the boundary of the region. This generalizes the scalar
argument in RealMesh to arbitrary finite coordinate sets and any sequence
of positive radii tending to infinity.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped Classical

namespace FiniteBorsuk.Hurwitz.Mesh

structure Sequence where
  radius : ℕ → ℕ
  pos : ∀ r, 0 < radius r
  limit : Tendsto radius atTop atTop

abbrev radius (j : Sequence) := j.radius
def interval (j : Sequence) (r : ℕ) := Finset.Icc (-(radius j r : ℤ)) (radius j r : ℤ)

variable {I : Type*} [Fintype I]

local notation "Space" => (I → ℝ)
local notation "Index" => (I → ℤ)

private def vertex (N : ℕ) (z : Index) : Space := fun i => (z i : ℝ) / N

private def corner (N q : ℕ) (a : Index) (x : Space) : Index :=
  fun i => q * ⌊(x i * N - a i) / q⌋ + a i

private def cell (N q : ℕ) (z : Index) : Set Space :=
  univ.pi fun i => Ico (vertex N z i) (vertex N z i + (q : ℝ) / N)

omit [Fintype I] in
private theorem corner_dvd (N q : ℕ) (a : Index) (x : Space) (i : I) :
    (q : ℤ) ∣ corner N q a x i - a i := by
  simp [corner]

omit [Fintype I] in
private theorem cell_iff {N q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (a z : Index) (hz : ∀ i, (q : ℤ) ∣ z i - a i) (x : Space) :
    x ∈ cell N q z ↔ corner N q a x = z := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqZ : (q : ℤ) ≠ 0 := by positivity
  rw [cell, mem_univ_pi, funext_iff]
  refine forall_congr' fun i => ?_
  obtain ⟨k, hk⟩ := hz i
  rw [mem_Ico, vertex, corner, sub_eq_iff_eq_add.mp hk, add_left_inj,
    mul_right_inj' hqZ, Int.floor_eq_iff]
  push_cast
  rw [← add_div, div_le_iff₀ hN', lt_div_iff₀ hN', le_div_iff₀ hq', div_lt_iff₀ hq']
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

omit [Fintype I] in
private theorem corner_bounds {N q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (a : Index) (x : Space) (i : I) :
    vertex N (corner N q a x) i ≤ x i ∧
    x i < vertex N (corner N q a x) i + (q : ℝ) / N :=
  mem_univ_pi.mp ((cell_iff hN hq a _ (corner_dvd N q a x) x).mpr rfl) i

private theorem cell_measurable (N q : ℕ) (z : Index) : MeasurableSet (cell N q z) :=
  MeasurableSet.pi (countable_univ) fun _ _ => measurableSet_Ico

private theorem cell_finite (N q : ℕ) (z : Index) : volume (cell N q z) ≠ ⊤ := by
  rw [cell, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private theorem cell_volume (N q : ℕ) (z : Index) :
    volume.real (cell N q z) = ((q : ℝ) / N) ^ Fintype.card I := by
  have h : vertex N z ≤ fun i => vertex N z i + (q : ℝ) / N :=
    fun i => le_add_of_nonneg_right (by positivity)
  rw [Measure.real, cell, Real.volume_pi_Ico_toReal h]
  simp [div_pow]

omit [Fintype I] in
private theorem corner_tendsto (j : Sequence) {q : ℕ} (hq : 0 < q) (a : Index) (x : Space) :
    Tendsto (fun r => vertex (radius j r) (corner (radius j r) q a x)) atTop (𝓝 x) := by
  have hs : Tendsto (fun r => (q : ℝ) / radius j r) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (j.limit)).const_div_atTop _
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hl : Tendsto (fun r => x i - (q : ℝ) / radius j r) atTop (𝓝 (x i)) := by
    simpa using (tendsto_const_nhds (x := x i)).sub hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · exact fun r => (sub_lt_iff_lt_add.mpr (corner_bounds (j.pos r) hq a x i).2).le
  · exact fun r => (corner_bounds (j.pos r) hq a x i).1

private abbrev Grid (I : Type*) (j : Sequence) (r : ℕ) := I → ↥(interval j r)

private def raw {j : Sequence} {r : ℕ} (z : Grid I j r) : Index := fun i => (z i).val

private def indices (j : Sequence) (r q : ℕ) (a : Index) (D : Set Space) : Finset (Grid I j r) :=
  Finset.univ.filter fun z => vertex (radius j r) (raw z) ∈ D ∧
    ∀ i, (q : ℤ) ∣ raw z i - a i

omit [Fintype I] in
private theorem index_of_bound {j : Sequence} {r : ℕ} {z : Index}
    (hz : ∀ i, |vertex (radius j r) z i| ≤ 1) (i : I) :
    z i ∈ interval j r := by
  have hr : (0 : ℝ) < radius j r := by exact_mod_cast j.pos r
  have hi := hz i
  rw [vertex, abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul] at hi
  apply Finset.mem_Icc.mpr
  exact_mod_cast abs_le.mp hi

private def step (j : Sequence) (r q : ℕ) (a : Index) (D : Set Space) (g : Space → ℝ) (x : Space) : ℝ :=
  D.indicator g (vertex (radius j r) (corner (radius j r) q a x))

private theorem step_eq_sum (j : Sequence) (r : ℕ) {q : ℕ} (hq : 0 < q) (a : Index)
    (D : Set Space) (hbound : ∀ x ∈ D, ∀ i, |x i| ≤ 1) (g : Space → ℝ) :
    step j r q a D g = fun x =>
      ∑ z ∈ indices j r q a D, (cell (radius j r) q (raw z)).indicator
        (fun _ => g (vertex (radius j r) (raw z))) x := by
  funext x
  let N := radius j r
  let k := corner N q a x
  have key (z : Grid I j r) (hz : z ∈ indices j r q a D) :
      x ∈ cell N q (raw z) ↔ k = raw z :=
    cell_iff (j.pos r) hq a (raw z) (Finset.mem_filter.mp hz).2.2 x
  change D.indicator g (vertex N k) = _
  by_cases h : vertex N k ∈ D
  · let u : Grid I j r := fun i => ⟨k i, index_of_bound (j := j) (r := r)
        (z := k) (hbound _ h) i⟩
    have hu : u ∈ indices j r q a D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, corner_dvd N q a x⟩
    rw [indicator_of_mem h, Finset.sum_eq_single_of_mem u hu]
    · rw [indicator_of_mem ((key u hu).mpr rfl)]
      rfl
    · intro z hz hne
      refine indicator_of_notMem (fun hx => hne ?_) _
      exact funext fun i => Subtype.ext (congrFun ((key z hz).mp hx).symm i)
  · rw [indicator_of_notMem h]
    symm
    apply Finset.sum_eq_zero
    intro z hz
    refine indicator_of_notMem (fun hx => h ?_) _
    rw [(key z hz).mp hx]
    exact (Finset.mem_filter.mp hz).2.1

private theorem step_integral (j : Sequence) (r : ℕ) {q : ℕ} (hq : 0 < q) (a : Index)
    (D : Set Space) (hbound : ∀ x ∈ D, ∀ i, |x i| ≤ 1) (g : Space → ℝ) :
    Integrable (step j r q a D g) ∧
      (∫ x, step j r q a D g x) = ((q : ℝ) / radius j r) ^ Fintype.card I *
        ∑ z ∈ indices j r q a D, g (vertex (radius j r) (raw z)) := by
  let f := fun z : Grid I j r => (cell (radius j r) q (raw z)).indicator
    (fun _ => g (vertex (radius j r) (raw z)))
  have hi : ∀ z ∈ indices j r q a D, Integrable (f z) := by
    intro z _
    exact (integrable_indicator_iff (cell_measurable _ _ _)).mpr
      (integrableOn_const (cell_finite _ _ _))
  rw [step_eq_sum j r hq a D hbound g]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by
    dsimp [f]
    rw [integral_indicator (cell_measurable _ _ _), setIntegral_const, cell_volume, smul_eq_mul]

omit [Fintype I] in
private theorem step_tendsto (j : Sequence) {q : ℕ} (hq : 0 < q) (a : Index)
    (D : Set Space) (g : Space → ℝ) (hg : Continuous g) (x : Space)
    (hx : x ∉ frontier D) :
    Tendsto (fun r => step j r q a D g x) atTop (𝓝 (D.indicator g x)) := by
  have ht := corner_tendsto j hq a x
  have hx' : x ∈ (frontier D)ᶜ := hx
  rw [compl_frontier_eq_union_interior] at hx'
  rcases hx' with hi | ho
  · rw [indicator_of_mem (interior_subset hi)]
    refine ((hg.tendsto x).comp ht).congr' ?_
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hi)] with r hr
    exact (indicator_of_mem hr g).symm
  · rw [indicator_of_notMem (show x ∉ D from interior_subset ho)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp ho)] with r hr
    exact (indicator_of_notMem (show _ ∉ D from hr) g).symm

/-- Riemann sums restricted to one residue class, with exactly the finite
coordinate ranges used in a bounded lattice grid. -/
theorem mesh_limit (j : Sequence) (q : ℕ) (hq : 0 < q) (a : I → ℤ)
    (D : Set (I → ℝ)) (hD : MeasurableSet D)
    (hbound : ∀ x ∈ D, ∀ i, |x i| ≤ 1) (hnull : volume (frontier D) = 0)
    (g : (I → ℝ) → ℝ) (hg : Continuous g) :
    Tendsto (fun r => ((q : ℝ) / radius j r)^(Fintype.card I) *
      ∑ x ∈ (Finset.univ : Finset (I → ↥(interval j r))).filter
        (fun x => (fun i => ((x i : ℤ) : ℝ) / radius j r) ∈ D ∧
          ∀ i, (q : ℤ) ∣ (x i : ℤ) - a i), g (fun i => ((x i : ℤ) : ℝ) / radius j r))
      atTop (𝓝 (∫ x in D, g x)) := by
  let B : Set Space := Icc (fun _ => -1) (fun _ => 1 + (q : ℝ))
  have hB : IsCompact B := isCompact_Icc
  have hsub : D ⊆ B := fun x hx =>
    ⟨fun i => (abs_le.mp (hbound x hx i)).1,
      fun i => (abs_le.mp (hbound x hx i)).2.trans (le_add_of_nonneg_right (by positivity))⟩
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn hg.continuousOn
  let b := B.indicator (fun _ => |C|)
  have hb : Integrable b := (integrable_indicator_iff hB.measurableSet).mpr
    (integrableOn_const hB.measure_lt_top.ne)
  have hdom (r : ℕ) : ∀ᵐ x ∂volume, ‖step j r q a D g x‖ ≤ b x := by
    refine Eventually.of_forall fun x => ?_
    let v := vertex (radius j r) (corner (radius j r) q a x)
    change ‖D.indicator g v‖ ≤ B.indicator (fun _ => |C|) x
    by_cases hv : v ∈ D
    · have hw : (q : ℝ) / radius j r ≤ q :=
        div_le_self (by positivity) (by exact_mod_cast j.pos r)
      have hx : x ∈ B := by
        refine ⟨fun i => (hsub hv).1 i |>.trans (corner_bounds (j.pos r) hq a x i).1,
          fun i => (corner_bounds (j.pos r) hq a x i).2.le.trans ?_⟩
        exact add_le_add (abs_le.mp (hbound _ hv i)).2 hw
      rw [indicator_of_mem hv, indicator_of_mem hx]
      exact (hC _ (hsub hv)).trans (le_abs_self _)
    · rw [indicator_of_notMem hv, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun r => step j r q a D g) (f := D.indicator g) b
    (fun r => (step_integral j r hq a D hbound g).1.aestronglyMeasurable) hb hdom
    ((measure_eq_zero_iff_ae_notMem.mp hnull).mono fun x hx =>
      step_tendsto j hq a D g hg x hx)
  rw [integral_indicator hD] at hlim
  exact hlim.congr' (Eventually.of_forall fun r => (step_integral j r hq a D hbound g).2)

end FiniteBorsuk.Hurwitz.Mesh
