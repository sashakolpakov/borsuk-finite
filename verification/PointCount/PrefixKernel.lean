import PointCount.PrefixMeans

/-!
Link between the kernel in the chart and the residue test on actual
points. For parameters in a common prefix R, the R²J divisibility test
is exactly the support of K. The identity also applies to arbitrary
lifts in a larger centered grid. No primitivity restrictions enter it.
-/

set_option autoImplicit false
namespace PointCount.Prefix
open Configuration

private theorem q_scaled_diff (b x y : Vector9) (r : Int) :
    dot (diff (plus b r x) (plus b r y)) (diff (plus b r x) (plus b r y)) =
      r^2 * dot (diff x y) (diff x y) := by
  unfold dot diff plus
  induction List.finRange 9 with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind

private theorem factor {j r a b : Int} (hr : r ≠ 0)
    (h : r^2*j ∣ a + 2 * (r^2 * b)) : r^2*j ∣ a ↔ j ∣ 2*b := by
  constructor
  · intro ha
    have e := Int.dvd_sub h ha
    rw [show a+2*(r^2*b)-a=r^2*(2*b) by grind] at e
    exact Int.dvd_of_mul_dvd_mul_left (by rw [show r^2 = r*r by grind]; exact Int.mul_ne_zero hr hr) e
  · intro hb
    have e := Int.dvd_sub h (Int.mul_dvd_mul_left (r^2) hb)
    rwa [show a+2*(r^2*b)-r^2*(2*b)=a by grind] at e

theorem Frame.prefix_test {q j r w g : Int} {u v a b : Vector9}
    (h : Frame q u v) (k : Basis q u v w g) (hr : r ≠ 0)
    (d : r^2*j ∣ 2*q) (o x y : Param)
    (ha : Cong (2*q) a (chart u v w g (plus o r x)))
    (hb : Cong (2*q) b (chart u v w g (plus o r y))) :
    (r^2*j ∣ dot a b) ↔ j ∣ 2*dot (lift u v w g (diff x y)) (lift u v w g (diff x y)) := by
  apply factor hr
  have e := h.pairing (k.orth (plus o r x)) (k.orth (plus o r y))
  have left := ha.left b
  have right := hb.left (chart u v w g (plus o r x))
  rw [dot_sym b,dot_sym (chart u v w g (plus o r y))] at right
  have total := Int.dvd_add (Int.dvd_add left right) e
  unfold chart at total
  rw [show ∀ a b c d : Int, a-b+(b-c)+(c+d)=a+d by intros; grind,
    lift_plus,lift_plus,q_scaled_diff] at total
  rw [lift_diff]
  exact Int.dvd_trans d total

theorem indicator_mul {P Q : Prop} (h : P ↔ Q) (r j : Nat) :
    indicator (r*j) P = r * indicator j Q := by
  classical
  rw [h]
  by_cases g : Q <;> simp [indicator,g]

end PointCount.Prefix

namespace PointCount.Paper
open Configuration Prefix SieveData
variable {i : Nat} {x y : Vector9}

/-- The relevant scale in each of the sixteen steps of the height sieve. -/
theorem kernel_dot (hi : i < 16) (o z t : Param)
    (hx : Cong M x (prefixChart (plus o (J^i) z)))
    (hy : Cong M y (prefixChart (plus o (J^i) t))) :
    (((J^i)^2 * J : Nat) : Int) ∣ dot x y ↔ kernelSupport z t := by
  have de : (J^i)^2 * J ∣ M := by
    rw [modulus]
    exact (Scales.prefix_nested J hi).2.2
  have d := Int.natCast_dvd_natCast.mpr de
  rw [Int.natCast_mul,Int.natCast_pow (J^i),← prefix_double_int] at d
  rw [← prefix_double_int] at hx hy
  rw [Int.natCast_mul,Int.natCast_pow (J^i)]
  have pos := Int.natCast_pos.mpr (Nat.pow_pos J_pos (n := i))
  exact prefix_frame.prefix_test prefix_half_basis (Int.ne_of_gt pos) d o z t hx hy

/-- Cleared-weight identity for the indicator from the complete
character sum in the R²J denominator group. -/
theorem kernel_weight (hi : i < 16) (o z t : Param)
    (hx : Cong M x (prefixChart (plus o (J^i) z)))
    (hy : Cong M y (prefixChart (plus o (J^i) t))) :
    indicator ((J^i)^2 * J) ((((J^i)^2 * J : Nat) : Int) ∣ dot x y) =
      (J^i)^2 * prefixKernel z t :=
  indicator_mul (kernel_dot hi o z t hx hy) _ _

end PointCount.Paper
