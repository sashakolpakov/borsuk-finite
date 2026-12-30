import PointCount.PrefixLinear
import PointCount.PrefixKernelData

/-!
The Section 7 kernel K is J on its support and zero elsewhere.
The mean is the rational number kernelNumerator/J⁷. Below the
denominators are cleared, so the formulas apply directly to counting
measure without any rounding, limit or real-number convention.
-/

set_option autoImplicit false
namespace PointCount.Prefix

noncomputable def indicator (m : Nat) (P : Prop) : Nat := by
  classical
  exact if P then m else 0

theorem sum_indicator {α : Type} (m : Nat) (l : List α) (P : α → Prop) :
    (l.map (fun x => indicator m (P x))).sum = m * (select l P).length := by
  classical
  unfold select
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases h : P x
    · simp [h,indicator,Nat.mul_add,Nat.add_comm]
    · simp [h,indicator]

theorem indicator_grid_sum {m t : Nat} (P : Param → Prop) (K : Param → Param → Nat)
    (f : ∀ x y, K x y = indicator m (P (diff x y)))
    (period : ∀ x y, Cong m x y → (P x ↔ P y))
    (hm : 0 < m) (ht : 0 < t) (o a : Param) :
    ((box o (m*t)).map (fun x => K x a)).sum =
      (m * count (fun _ => 0) m P) * t^7 := by
  rw [show (fun x => K x a) = (fun x => indicator m (P (diff x a))) from
    funext fun x => f x a, sum_indicator m _ (fun x => P (diff x a))]
  change m * count o (m*t) (fun x => P (diff x a)) = _
  rw [count_translate, count_repeat hm ht _ (fun _ => 0) period, ← Nat.mul_assoc]

theorem grid_means {m t n z : Nat} {K : Param → Param → Nat}
    (symm : ∀ x y, K x y = K y x) (size : n = m*t)
    (lower : m^7 ≤ 2*z) (o a : Param)
    (total : ((box o (m*t)).map (fun x => K x a)).sum = z*t^7) :
    let L := box o n
    (L.map (fun x => K x a)).sum * m^7 = z * L.length ∧
    (L.map (fun x => K a x)).sum * m^7 = z * L.length ∧
    m^7 ≤ 2*z := by
  dsimp only
  rw [show (fun x => K a x) = (fun x => K x a) from
    funext (symm a),size,total,box_length,Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm (t^7)]
  exact ⟨rfl,rfl,lower⟩

end PointCount.Prefix

namespace PointCount.Paper
open Configuration Prefix SieveData
variable {i t : Nat}

def kernelSupport (x y : Param) := kernelTest (diff x y)

noncomputable def prefixKernel (x y : Param) := indicator J (kernelSupport x y)

local notation "kernelNumerator" => (J * Prefix.count (fun _ => 0) J kernelTest)

theorem kernel_support_iff (x y : Param) :
    kernelSupport x y ↔
    NullPair.Hit J (diff (lift u v w detInverse x) (lift u v w detInverse y)) := by
  rw [kernelSupport,kernelTest,Test,lift_diff]

theorem kernel_periodic (x y : Param) (h : Cong J x y) : kernelTest x ↔ kernelTest y :=
  NullPair.Hit.congr (kernel_basis.same.mpr h)

theorem kernel_symm (x y : Param) : prefixKernel x y = prefixKernel y x := by
  unfold prefixKernel
  rw [kernel_support_iff,kernel_support_iff,NullPair.Hit,NullPair.Hit,q_diff_symm]

private theorem reassoc {a b c d : Nat} (h : a ≤ b*c*d) : a ≤ b*(c*d) := by
  rwa [← Nat.mul_assoc]

theorem kernel_numerator_lower : J^7 ≤ 2 * kernelNumerator :=
  reassoc (kernel_lower (fun _ => 0))

private theorem scale_factor (hi : i ≤ 16) :
    M / J^i = J * J^(31-i) := by
  rw [modulus,← Nat.pow_succ']
  have e : J^i * J^(31-i+1) = J^32 := by
    rw [← Nat.pow_add,show i+(31-i+1) = 32 by omega]
  rw [← e,Nat.mul_div_cancel_left _ (Nat.pow_pos J_pos)]

theorem kernel_grid_sum (ht : 0 < t) (o a : Param) :
    ((box o (J*t)).map (fun x => prefixKernel x a)).sum = kernelNumerator * t^7 :=
  indicator_grid_sum kernelTest prefixKernel (fun _ _ => rfl) kernel_periodic J_pos ht o a

/-- Both means in the two independent M/R grids are the same for
every i, with no conditions on the translates or the fixed endpoint. -/
theorem kernel_means (hi : i ≤ 16) (o a : Param) :
    let L := box o (M / J^i)
    (L.map (fun x => prefixKernel x a)).sum * J^7 = kernelNumerator * L.length ∧
    (L.map (fun x => prefixKernel a x)).sum * J^7 = kernelNumerator * L.length ∧
    J^7 ≤ 2 * kernelNumerator :=
  grid_means kernel_symm (scale_factor hi) kernel_numerator_lower o a
    (kernel_grid_sum (Nat.pow_pos J_pos) o a)

end PointCount.Paper
