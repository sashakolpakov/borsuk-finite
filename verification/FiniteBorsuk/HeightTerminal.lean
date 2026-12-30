import FiniteBorsuk.HeightRaster
import FiniteBorsuk.HeightTree

/-!
A terminal table built from a trimmed subset of the published sieve.
Grouping the centered cubes by their arithmetic prefixes and then
averaging on real cells preserves the total mass, including multiplicities.
-/

noncomputable section
open MeasureTheory Set PointCount PointCount.Scales Truncation Configuration
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

theorem shell_region (i : ℕ) : shell ⊆ region i := by
  intro x hx
  have norm : ‖x‖ ≤ 1 := hx.2
  have b := mem_own_box (invR_pos i) x
  have d : dist x x ≤ 4 * (r i : ℝ) := by rw [dist_self]; exact mul_nonneg (by norm_num) (r_pos i).le
  exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr
    ⟨index_mem _ (norm.trans (by norm_num)),x,b,x,hx,d⟩,b⟩

theorem integral_project (i : ℕ) (f : Space → ℝ) (mf : Measurable f)
    (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) (hs : ∀ x, f x ≠ 0 → x ∈ shell) :
    (∫ x, (Mass.fromField i f mf hf (fun x h => ⟨x,hs x h,rfl⟩)).density x) = ∫ x, f x := by
  let p := Mass.fromField i f mf hf (fun x h => ⟨x,hs x h,rfl⟩)
  have eq : region i = ⋃ u ∈ active (invR i), sideBox i u := rfl
  have ih (u : Index) : IntegrableOn f (sideBox i u) := by
    have : IsFiniteMeasure (volume.restrict (sideBox i u)) :=
      isFiniteMeasure_restrict.mpr (side_finite i u)
    apply Integrable.of_bound mf.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf x).1]
      exact (hf x).2
  have dp : ∀ x, x ∉ region i → p.density x = 0 :=
    fun _ hn => Classical.byContradiction fun h => hn (p.region_mem h)
  have df : ∀ x, x ∉ region i → f x = 0 :=
    fun x hn => Classical.byContradiction fun h => hn (shell_region _ (hs x h))
  change (∫ x, p.density x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero dp,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero df,eq]
  have dis : PairwiseDisjoint (↑(active (invR i)) : Set Index) (sideBox i) :=
    fun _ _ _ _ h => box_disjoint (invR_pos _) h
  rw [integral_biUnion_finset _ (fun u _ => side_measurable i u) dis
      (fun u _ => p.integrable_on (side_finite i u)),
    integral_biUnion_finset _ (fun u _ => side_measurable i u) dis (fun u _ => ih u)]
  exact Finset.sum_congr rfl fun u _ => p.cell_integral u

/-- The sum of the prefix cardinalities is the original size. -/
theorem split_card {R : ℕ} (S : Finset Vector9) (b : Vector9 → Tags R) :
    (∑ t, (S.filter fun x => b x = t).card) = S.card :=
  (Finset.card_eq_sum_card_fiberwise (f := b) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

theorem mean_field {R m q : ℕ} (h : R ∣ q) {N : ℝ} (hN : 0 < N)
    (S : Finset Vector9) (b : Vector9 → Tags R) :
    avg (fun t => ∫ z, field (S.filter fun x => b x = t) m N ((q/R)^7) z) =
      (S.card:ℝ) * ((m:ℝ)/N)^9 / (q:ℝ)^7 := by
  unfold avg
  simp_rw [field_mass _ _ hN]
  rw [← Finset.sum_div,← Finset.sum_mul,← Nat.cast_sum,split_card,tag_card,
    ← div_mul_eq_div_div,← Nat.cast_mul,← Nat.mul_pow,Nat.div_mul_cancel h,Nat.cast_pow]

open PointCount.SieveData

local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

def inClass (i : ℕ) (x : Vector9) (t : Tags (J^i)) :=
  Prefix.InPrefix M (J^i) Paper.prefixChart (Prefix.digits t) x

theorem has_class {i : ℕ} (hi : i ≤ 16) {x : Vector9} (hx : x ∈ Paper.A) :
    ∃ t, inClass i x t := by
  obtain ⟨_,b,hb,h,_⟩ := Paper.sieve_prefix hi (fun _ => 0) hx
  obtain ⟨t,_,eq⟩ := List.mem_map.mp hb
  have ht : Prefix.digits t = b := by simpa only [zero_add] using eq
  exact ⟨t,by rw [inClass,ht]; exact h⟩

def tagOf (i : ℕ) (x : Vector9) : Tags (J^i) :=
  if h : ∃ t, inClass i x t then h.choose else 0

theorem tag_spec {i : ℕ} (hi : i ≤ 16) {x : Vector9} (hx : x ∈ Paper.A) :
    inClass i x (tagOf i x) := by
  rw [tagOf,dite_eq_left (has_class hi hx)]
  exact (has_class hi hx).choose_spec

structure TrimmedSet (N T : ℝ) where
  points : Finset Vector9
  subset : ∀ x ∈ points, x ∈ Paper.A
  safe : ∀ x ∈ points, trimmed M N T x
  positive : 0 < N
  large : 1 ≤ T

namespace TrimmedSet
variable {N T : ℝ} (S : TrimmedSet N T)

def part (t : Tags (J^16)) := S.points.filter fun x => tagOf 16 x = t

def raw (t : Tags (J^16)) := field (S.part t) M N ((Paper.halfM / J^16)^7)

theorem range (t : Tags (J^16)) (z : Space) : S.raw t z ∈ Icc (0:ℝ) 1 := by
  apply prefix_range S.positive (by decide : 16 ≤ 16) (Prefix.digits t)
  intro x hx
  obtain ⟨hm,eq⟩ := Finset.mem_filter.mp hx
  exact eq ▸ tag_spec (by decide : 16 ≤ 16) (S.subset x hm)

theorem support (t : Tags (J^16)) (z : Space) (hz : S.raw t z ≠ 0) : z ∈ shell :=
  field_support S.positive S.large (fun x hx => S.safe x (Finset.mem_filter.mp hx).1) hz

def table : Table J 16 := fun t =>
  Mass.fromField 16 (S.raw t) (field_measurable _ _ _ _) (S.range t)
    (fun x h => ⟨x,S.support t x h,rfl⟩)

set_option maxRecDepth 4000 in
theorem final_mass :
    (layers S.table).F 16 = (S.points.card:ℝ) * ((M:ℝ)/N)^9 / (Paper.halfM:ℝ)^7 / V := by
  rw [terminal,← mean_field (Paper.scale_dvd_half (by decide : 16 ≤ 16)) S.positive
    S.points (tagOf 16)]
  apply congrArg (· / V)
  apply congrArg avg
  funext t
  change (∫ x, (S.table t).density x) = ∫ x, S.raw t x
  exact integral_project 16 (S.raw t) (field_measurable (S.part t) M N _) (S.range t) (S.support t)

end TrimmedSet
end FiniteBorsuk.Height
