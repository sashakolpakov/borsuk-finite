import FiniteBorsuk.HeightDigits
import FiniteBorsuk.HeightPrefix
import FiniteBorsuk.HeightProjection

/-!
The sixteen truncations on the actual index sets of prefixes. The
conservation law is local on one real cube. It suffices to check it
before truncation, with no good-center or cap estimates as inputs.
-/

noncomputable section
open MeasureTheory Set PointCount PointCount.Scales Truncation
open scoped Classical

namespace FiniteBorsuk.Height

structure Layers (J : ℕ) where
  data : ∀ i, Tags (J^i) → Mass i
  conserve : ∀ i < 16, ∀ t u, (data i t).val u =
    avg (fun v => ∫ x in sideBox i u, (data (i+1) (extend J i (t,v))).density x)

namespace Layers
variable {J : ℕ} (p : Layers J)

def childField (i : ℕ) (t : Tags (J^i)) (x : Space) (v : Tags J) :=
  (p.data (i+1) (extend J i (t,v))).density x

theorem childField_measurable (i : ℕ) (t : Tags (J^i)) :
    Measurable (Function.uncurry (p.childField i t)) :=
  measurable_from_prod_countable_left fun v => (p.data (i+1) (extend J i (t,v))).measurable

def good (i : ℕ) (t : Tags (J^i)) := goodCenters i (p.childField i t)
def G (i : ℕ) := avg (fun t => volume.real (p.good i t)) / V
def F (i : ℕ) := avg (fun t => ∫ x, (p.data i t).trunc (c i) x) / V

theorem old {i : ℕ} (hi : i < 16) (t : Tags (J^i)) :
    oldMean i (p.childField i t) = ∫ x, (p.data i t).trunc (c i) x := by
  rw [(p.data i t).trunc_total (b := c i) ((by norm_num : (0:ℝ) ≤ 1/1000000).trans (floor_bound _))]
  apply Finset.sum_congr rfl
  intro u _
  rw [p.conserve i hi t u]
  rfl

theorem refined (i : ℕ) :
    avg (fun t => refinedMean i (p.childField i t) / V) = p.F (i+1) := by
  rw [avg_div]
  exact congrArg (· / V) (avg_children (extend J i)
    (fun u => ∫ x, (p.data (i+1) u).trunc (c (i+1)) x))

variable [NeZero J]

theorem compact (i : ℕ) (t : Tags (J^i)) : IsCompact (p.good i t) :=
  compact_goodCenters i (p.childField_measurable _ _)

omit [NeZero J] in
theorem in_shell (i : ℕ) (t : Tags (J^i)) : p.good i t ⊆ shell :=
  accepted_shell _

theorem step (i : ℕ) (hi : i < 16) :
    p.F (i+1) ≤ p.F i + (c (i+1)-c i) * p.G i + Cells.missed i := by
  have h (t : Tags (J^i)) := prefix_step hi (p.childField_measurable i t)
    (fun x v => (p.data _ (extend J i (t,v))).range x)
    (fun _ v => (p.data _ (extend J i (t,v))).near)
  have summed := avg_le h
  rw [p.refined i,avg_add,avg_const,avg_add,avg_mul,avg_div,avg_div] at summed
  simp_rw [p.old hi] at summed
  exact summed

omit [NeZero J] in
theorem initial : p.F 0 ≤ c 0 * (1 + 35/3000) := by
  have hb : (0:ℝ) ≤ c 0 := (by norm_num : (0:ℝ) ≤ 1/1000000).trans (floor_bound _)
  have local_bound (t : Tags (J^0)) :
      (∫ x, (p.data 0 t).trunc (c 0) x) ≤ c 0 * (V + 500*(7 * r 0)) := by
    rw [(p.data 0 t).trunc_total hb]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (active_volume (invR_pos 0) (by change 7 * (r 0 : ℝ) ≤ _; rw [r_initial]; norm_num)) hb)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [box,cube_volume _ (show 0 ≤ (invR 0 : ℝ)⁻¹ from (r_pos 0).le)]
    exact min_le_right _ _
  have h := avg_le local_bound
  rw [avg_const,r_initial] at h
  rw [F,div_le_iff₀ V_pos]
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  linarith only [V_bounds.1]

theorem good_scale (hf : 1 / 45 - 2 / 10000000 ≤ p.F 16) :
    ∃ i < 16, alpha + 2 / 10000000 < p.G i := by
  have le : alpha ≤ 1 := sub_le_self _ (by positivity)
  exact Truncation.good_scale p.F p.G Cells.missed alpha le alpha_identity p.initial hf p.step
    (Scales.error_sum _ (fun i _ => Cells.missed_le i))

end Layers
end FiniteBorsuk.Height
