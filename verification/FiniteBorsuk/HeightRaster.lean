import FiniteBorsuk.HeightCentered
import FiniteBorsuk.HeightDigits

/-! Exact mass and pointwise bounds for the fields of centered cubes.
All sums count genuine sieve vectors, allowing overlaps between different
residue classes within a prefix. -/

noncomputable section
open MeasureTheory Set PointCount Configuration
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

def hits (S : Finset Vector9) (m : ℕ) (N : ℝ) (z : Space) :=
  S.filter (fun x => z ∈ centerCube m N x)

def field (S : Finset Vector9) (m : ℕ) (N : ℝ) (d : ℕ) (z : Space) :=
  ((hits S m N z).card : ℝ) / d

theorem hits_count {S : Finset Vector9} {m : ℕ} {N : ℝ} (hN : 0 < N)
    {P : Vector9 → Prop} (hP : ∀ x ∈ S, P x) (z : Space) :
    (hits S m N z).card ≤ Prefix.count (anchor m N z) m P := by
  let T := Prefix.select (Prefix.box (anchor m N z) m) P
  have sub : hits S m N z ⊆ T.toFinset := by
    intro x hx
    obtain ⟨mem,hz⟩ := Finset.mem_filter.mp hx
    exact List.mem_toFinset.mpr (Prefix.mem_select.mpr
      ⟨(center_iff m hN z x).mp hz,hP x mem⟩)
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

theorem field_sum (S : Finset Vector9) (m : ℕ) (N : ℝ) (d : ℕ) :
    field S m N d = fun z => (∑ x ∈ S, (centerCube m N x).indicator (1 : Space → ℝ) z) / d := by
  funext z
  simp only [field,hits,Set.indicator,Pi.one_apply]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem field_measurable (S : Finset Vector9) (m : ℕ) (N : ℝ) (d : ℕ) :
    Measurable (field S m N d) := by
  rw [field_sum]
  exact (Finset.measurable_fun_sum _ (fun x _ =>
    measurable_const.indicator (center_measurable m N x))).div_const _

theorem field_mass (S : Finset Vector9) (m : ℕ) {N : ℝ} (hN : 0 < N) (d : ℕ) :
    (∫ z, field S m N d z) = S.card * ((m:ℝ)/N)^9 / d := by
  have hi (x : Vector9) : Integrable ((centerCube m N x).indicator (1 : Space → ℝ)) := by
    have : IsFiniteMeasure (volume.restrict (centerCube m N x)) :=
      isFiniteMeasure_restrict.mpr (cube_finite _ _)
    exact (integrable_indicator_iff (center_measurable _ _ _)).mpr (integrable_const 1)
  rw [field_sum,integral_div,integral_finsetSum _ (fun x _ => hi x)]
  simp_rw [integral_indicator_one (center_measurable _ _ _),center_volume _ hN,
    Finset.sum_const,nsmul_eq_mul]

theorem field_support {S : Finset Vector9} {m : ℕ} {N T : ℝ} (hN : 0 < N) (hT : 1 ≤ T)
    (trim : ∀ x ∈ S, trimmed m N T x) {d : ℕ} {z : Space} (hz : field S m N d z ≠ 0) :
    z ∈ shell := by
  have ne : (hits S m N z).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hz (by simp [field,h])
  obtain ⟨x,hx⟩ := ne
  obtain ⟨mem,inside⟩ := Finset.mem_filter.mp hx
  exact center_subset m hN hT (trim x mem) inside

open PointCount.SieveData

theorem prefix_range {S : Finset Vector9} {N : ℝ} (hN : 0 < N)
    {i : ℕ} (hi : i ≤ 16) (b : Prefix.Param)
    (h : ∀ x ∈ S, Prefix.InPrefix M (J^i) Paper.prefixChart b x) (z : Space) :
    field S M N ((Paper.halfM / J^i)^7) z ∈ Icc 0 1 := by
  have le := hits_count (m := M) hN h z
  rw [Paper.prefix_count hi] at le
  unfold field
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr le) (Nat.cast_nonneg _)⟩

end FiniteBorsuk.Height
