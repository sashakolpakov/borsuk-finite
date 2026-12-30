import FiniteBorsuk.HeightBands
import FiniteBorsuk.HeightRefinement

/-!
Reading an intermediate table directly from the vectors, without
the recursive spatial averages. Each prefix density averages the
indicators of the centered cubes with the multiplicities of the
completions of that prefix.
-/

noncomputable section
open Configuration PointCount SieveData Set MeasureTheory
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

private theorem denom {k m q : ℕ} (d : k*m ∣ q) :
    (q/(k*m))^7 * m^7 = (q/k)^7 := by
  rw [← mul_pow,← Nat.div_div_eq_div_mul]
  exact congrArg (· ^ 7) (Nat.div_mul_cancel (Nat.dvd_div_of_mul_dvd d))

set_option maxRecDepth 4096 in
theorem prefix_ratio {i : ℕ} (hi : i < 16) :
    (Paper.halfM/J^(i+1))^7 * J^7 = (Paper.halfM/J^i)^7 := by
  have d := Paper.scale_dvd_half (i := i+1) hi
  rw [pow_succ] at d ⊢
  exact @denom (J^i) J Paper.halfM d

namespace TrimmedSet
variable {N T : ℝ} (S : TrimmedSet N T)

def portion (i : ℕ) (t : Tags (J^i)) :=
  S.points.filter fun x => tagOf i x = t

def observed (i : ℕ) (t : Tags (J^i)) :=
  field (S.portion i t) M N ((Paper.halfM/J^i)^7)

theorem observed_range {i : ℕ} (hi : i ≤ 16) (t : Tags (J^i)) (z : Space) :
    S.observed i t z ∈ Icc (0:ℝ) 1 := by
  apply prefix_range S.positive hi (Prefix.digits t)
  intro x hx
  obtain ⟨hm,eq⟩ := Finset.mem_filter.mp hx
  exact eq ▸ tag_spec hi (S.subset x hm)

theorem observed_refine {i : ℕ} (hi : i < 16) (t : Tags (J^i)) (z : Space) :
    avg (fun v => S.observed (i+1) (extend J i (t,v)) z) = S.observed i t z := by
  unfold observed portion avg
  simp_rw [field_sum,Finset.sum_filter]
  rw [tag_card,← Finset.sum_div,← div_mul_eq_div_div,← Nat.cast_mul,prefix_ratio hi]
  apply congrArg (· / (((Paper.halfM/J^i)^7:ℕ):ℝ))
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x hx => child_hit hi (S.subset x hx) t _

theorem observed_integral (i : ℕ) (t : Tags (J^i)) : Integrable (S.observed i t) :=
  field_integrable _ _ _ _

theorem observed_avg {i : ℕ} (hi : i < 16) (t : Tags (J^i)) (U : Set Space) :
    avg (fun v => ∫ x in U, S.observed (i+1) (extend J i (t,v)) x) =
    ∫ x in U, S.observed i t x := by
  have eq : S.observed i t = fun z =>
      avg (fun v => S.observed (i+1) (extend J i (t,v)) z) :=
    funext fun z => (S.observed_refine hi t z).symm
  rw [eq]
  unfold avg
  rw [integral_div,integral_finsetSum _ (fun _ _ => (S.observed_integral _ _).integrableOn)]

set_option maxRecDepth 4000 in
theorem mass_formula (i : ℕ) (hi : i ≤ 16) (t : Tags (J^i)) (u : Index) :
    ((layers S.table).data i t).val u = ∫ z in sideBox i u, S.observed i t z := by
  by_cases hi' : i < 16
  · rw [(layers S.table).conserve i hi',← S.observed_avg hi']
    apply congrArg avg
    funext v
    apply parent_integral _ (Mass.integrable_on _ (side_finite i u))
      (S.observed_integral _ _).integrableOn
    intro w
    rw [Mass.cell_integral]
    exact mass_formula (i+1) hi' _ w
  · have e : i = 16 := by omega
    subst i
    have ht : (layers S.table).data 16 = S.table := descend_end S.table
    rw [ht]
    rfl
termination_by 16-i

theorem observed_density {i : ℕ} (hi : i ≤ 16) (t : Tags (J^i)) (z : Space) :
    ((layers S.table).data i t).density z =
    (∫ x in sideBox i (addr i z), S.observed i t x) / (Scales.r i:ℝ)^9 := by
  rw [Mass.density,S.mass_formula i hi]

end TrimmedSet
end FiniteBorsuk.Height
