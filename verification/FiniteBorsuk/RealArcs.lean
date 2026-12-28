module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Rational arcs for the scalar counting identity

Use all real lifts of the rational centers. Simultaneous translation of
the real variable and the center by an integer preserves the dissection.
For a fixed center r = a/q the arc is unique throughout the interval
|θ - r| ≤ T/N² once q(T + 1) < N.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer.Arc

open Filter
open scoped Classical Topology

def arc (N : ℕ) (r : ℚ) : Set ℝ :=
  {θ | r.den ≤ N ∧ |θ - (r : ℝ)| * N * r.den ≤ 1}

theorem cover {N : ℕ} (hN : 0 < N) (θ : ℝ) : ∃ r : ℚ, θ ∈ arc N r := by
  obtain ⟨r, hr, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hN
  have hd' : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  rw [le_div_iff₀ (by positivity), ← mul_assoc] at hr
  refine ⟨r, hd, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)) hd'.le) hr

theorem reduced_cover {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    ∃ (z : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ N ∧ z.natAbs.Coprime q ∧
      |θ - (z : ℝ) / q| * N * q ≤ 1 := by
  obtain ⟨r, hd, hr⟩ := cover hN θ
  exact ⟨r.num, r.den, r.den_pos, hd, r.reduced, by rwa [← Rat.cast_def]⟩

theorem separation {r s : ℚ} (hrs : r ≠ s) :
    1 ≤ |(r : ℝ) - s| * r.den * s.den := by
  let d : ℤ := r.num * s.den - s.num * r.den
  have hr : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hs : (0 : ℝ) < s.den := by exact_mod_cast s.den_pos
  have hd : (d : ℝ) = ((r : ℝ) - s) * r.den * s.den := by
    rw [Rat.cast_def r, Rat.cast_def s]
    unfold d
    push_cast
    field_simp
  have hn : (d : ℝ) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hrs)) hr.ne') hs.ne'
  have h : 1 ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs (show d ≠ 0 by exact_mod_cast hn)
  rwa [hd, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hs] at h

/-- No other reduced fraction can cover any point of this entire interval. -/
theorem unique_of_near {r s : ℚ} {θ T : ℝ} {N : ℕ}
    (hθ : |θ - (r : ℝ)| * N * N ≤ T)
    (hsize : (r.den : ℝ) * (T + 1) < N) (hs : θ ∈ arc N s) : s = r := by
  by_contra h
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hd : 0 ≤ (r.den : ℝ) := Nat.cast_nonneg _
  have hq : 0 ≤ (s.den : ℝ) := Nat.cast_nonneg _
  have hq' : (s.den : ℝ) ≤ N := by exact_mod_cast hs.1
  have hnear : |(r : ℝ) - θ| * N * s.den ≤ T := by
    rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hq' (mul_nonneg (abs_nonneg _) hN)).trans hθ
  have hab : |(r : ℝ) - s| * N * s.den ≤ T + 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_sub_le (r : ℝ) θ s) hN) hq) ?_
    rw [add_mul, add_mul]
    exact add_le_add hnear hs.2
  apply hsize.not_ge
  calc
    _ ≤ |(r : ℝ) - s| * r.den * s.den * N :=
      le_mul_of_one_le_left hN (separation (Ne.symm h))
    _ = (r.den : ℝ) * (|(r : ℝ) - s| * N * s.den) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hab hd

def point (N : ℕ) (r : ℚ) (t : ℝ) : ℝ := (r : ℝ) + t / (N : ℝ)^2

theorem point_dist {N : ℕ} (hN : 0 < N) (r : ℚ) (t : ℝ) :
    |point N r t - (r : ℝ)| * N * N = |t| := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [point, add_sub_cancel_left, abs_div, abs_of_pos (sq_pos_of_pos hn)]
  field_simp

theorem unique_on_interval {N : ℕ} (hN : 0 < N) (r : ℚ) {T : ℝ}
    (hsize : (r.den : ℝ) * (T + 1) < N) {t : ℝ} (ht : |t| ≤ T) (s : ℚ) :
    point N r t ∈ arc N s ↔ s = r := by
  have ha (s : ℚ) := unique_of_near (s := s) ((point_dist hN r t).trans_le ht) hsize
  refine ⟨ha s, fun hs => ?_⟩
  obtain ⟨u, hu⟩ := cover hN (point N r t)
  rwa [show s = u from hs.trans (ha u hu).symm]

theorem eventually_unique (r : ℚ) (t : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℚ, point N r t ∈ arc N s ↔ s = r := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((r.den : ℝ) * (|t| + 1))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop M] with N hN hNM
  exact unique_on_interval hN r (hM.trans_le (Nat.cast_le.mpr hNM)) (le_refl _)

theorem arc_periodic (N : ℕ) (r : ℚ) (θ : ℝ) (k : ℤ) :
    θ + k ∈ arc N (r + k) ↔ θ ∈ arc N r := by
  simp only [arc, Set.mem_ofPred_eq, Rat.add_intCast_den, Rat.cast_add, Rat.cast_intCast,
    add_sub_add_right_eq_sub]

/-- Ranking relative to the integer part ensures translation-equivariance
even in the small cases where the two lifts of an arc overlap. -/
def rank (θ : ℝ) (r : ℚ) := Encodable.encode (r - (⌊θ⌋ : ℚ))

theorem rank_periodic (r : ℚ) (θ : ℝ) (k : ℤ) :
    rank (θ + k) (r + k) = rank θ r := by
  simp only [rank, Int.floor_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

def cell (N : ℕ) (r : ℚ) : Set ℝ :=
  {θ | θ ∈ arc N r ∧ ∀ s : ℚ, θ ∈ arc N s → rank θ r ≤ rank θ s}

theorem cell_subset (N : ℕ) (r : ℚ) : cell N r ⊆ arc N r := fun _ h => h.1

theorem cell_cover {N : ℕ} (hN : 0 < N) (θ : ℝ) : ∃ r : ℚ, θ ∈ cell N r := by
  obtain ⟨r, hr, hmin⟩ := (measure (rank θ)).wf.has_min {r | θ ∈ arc N r} (cover hN θ)
  exact ⟨r, hr, fun s hs => le_of_not_gt (hmin s hs)⟩

theorem cell_unique {N : ℕ} {r s : ℚ} {θ : ℝ}
    (hr : θ ∈ cell N r) (hs : θ ∈ cell N s) : r = s := by
  have h := le_antisymm (hr.2 s hs.1) (hs.2 r hr.1)
  exact sub_left_inj.mp (Encodable.encode_injective h)

theorem cell_disjoint (N : ℕ) : Set.univ.PairwiseDisjoint (cell N) := by
  rw [Set.pairwiseDisjoint_iff]
  rintro r _ s _ ⟨_, hr, hs⟩
  exact cell_unique hr hs

theorem partition {N : ℕ} (hN : 0 < N) : ⋃ r : ℚ, cell N r = Set.univ := by
  ext θ
  exact iff_of_true (Set.mem_iUnion.mpr (cell_cover hN θ)) (Set.mem_univ _)

theorem cell_periodic (N : ℕ) (r : ℚ) (θ : ℝ) (k : ℤ) :
    θ + k ∈ cell N (r + k) ↔ θ ∈ cell N r := by
  constructor
  · rintro ⟨h, hmin⟩
    refine ⟨(arc_periodic _ _ _ _).mp h, fun s hs => ?_⟩
    simpa only [rank_periodic] using hmin _ ((arc_periodic N s θ k).mpr hs)
  · rintro ⟨h, hmin⟩
    refine ⟨(arc_periodic _ _ _ _).mpr h, fun s hs => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u : ℚ, s = u + k := ⟨s - k, (sub_add_cancel _ _).symm⟩
    rw [rank_periodic, rank_periodic]
    exact hmin u ((arc_periodic _ _ _ _).mp hs)

theorem arc_measurable (N : ℕ) (r : ℚ) : MeasurableSet (arc N r) := by
  by_cases h : r.den ≤ N
  · simp only [arc, h, true_and]
    exact (isClosed_le (((continuous_id.sub continuous_const).abs.mul continuous_const).mul
      continuous_const) continuous_const).measurableSet
  · simp [arc, h]

theorem rank_measurable (r : ℚ) : Measurable (fun θ => rank θ r) := by
  exact (measurable_of_countable (fun k : ℤ => Encodable.encode (r - k))).comp
    Int.measurable_floor

theorem cell_measurable (N : ℕ) (r : ℚ) : MeasurableSet (cell N r) := by
  have he : cell N r = arc N r ∩
      ⋂ s : ℚ, (arc N s)ᶜ ∪ {θ | rank θ r ≤ rank θ s} := by
    ext θ
    simp only [cell, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
  rw [he]
  exact (arc_measurable N r).inter (MeasurableSet.iInter fun s =>
    (arc_measurable N s).compl.union (measurableSet_le (rank_measurable r) (rank_measurable s)))

/-- The mask in the scaled variable t = N²(θ - r). -/
def mask (N : ℕ) (r : ℚ) (t : ℝ) : ℝ := if point N r t ∈ cell N r then 1 else 0

theorem mask_measurable (N : ℕ) (r : ℚ) : Measurable (mask N r) := by
  have h : Continuous (point N r) := continuous_const.add (continuous_id.div_const _)
  exact Measurable.ite (h.measurable (cell_measurable N r)) measurable_const measurable_const

theorem mask_bounds (N : ℕ) (r : ℚ) (t : ℝ) : mask N r t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mask
  split <;> simp

theorem mask_periodic (N : ℕ) (r : ℚ) (t : ℝ) (k : ℤ) :
    mask N (r + k) t = mask N r t := by
  have he : point N (r + k) t = point N r t + k := by
    simp only [point, Rat.cast_add, Rat.cast_intCast]
    ring
  simp only [mask, he, cell_periodic]

theorem mask_support {N : ℕ} (hN : 0 < N) (r : ℚ) (t : ℝ) (h : mask N r t ≠ 0) :
    r.den ≤ N ∧ |t| * r.den ≤ N := by
  have hm : point N r t ∈ cell N r := by
    by_contra h'
    simp [mask, h'] at h
  obtain ⟨hd, ha⟩ := cell_subset _ _ hm
  refine ⟨hd, ?_⟩
  rw [← point_dist hN r t, mul_right_comm _ (N : ℝ)]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) ha

theorem mask_eventually_one (r : ℚ) (t : ℝ) :
    ∀ᶠ N : ℕ in atTop, mask N r t = 1 := by
  filter_upwards [eventually_unique r t] with N h
  have hm : point N r t ∈ cell N r := by
    refine ⟨(h r).mpr rfl, fun s hs => ?_⟩
    rw [(h s).mp hs]
  exact ite_eq_left hm

theorem mask_tendsto (r : ℚ) (t : ℝ) :
    Tendsto (fun N => mask N r t) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((mask_eventually_one r t).mono fun _ h => h.symm)

end FiniteBorsuk.RealTransfer.Arc
