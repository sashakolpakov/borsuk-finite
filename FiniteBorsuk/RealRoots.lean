module

public import FiniteBorsuk.RealArcs
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Rational centers and roots of unity

The rational representatives in [0,1) parametrize the complex roots of
unity. The reduced denominator of a representative is the order of its root.
-/

@[expose] public section
noncomputable section

namespace FiniteBorsuk.RealTransfer.Arc

/-- The root of unity attached to a rational center in [0,1). -/
def angle (r : {r : ℚ // r ∈ Set.Ico 0 1}) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ))

theorem angle_ne_zero (r : {r : ℚ // r ∈ Set.Ico 0 1}) : angle r ≠ 0 :=
  Complex.exp_ne_zero _

theorem angle_pow (r : {r : ℚ // r ∈ Set.Ico 0 1}) (n : ℤ) :
    angle r ^ n = Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * n) := by
  rw [angle, ← Complex.exp_int_mul, mul_comm (n : ℂ)]

theorem angle_order (r : {r : ℚ // r ∈ Set.Ico 0 1}) : orderOf (angle r) = r.val.den :=
  (Complex.isPrimitiveRoot_exp_rat r.val).eq_orderOf.symm

theorem angle_injective : Function.Injective angle := by
  intro r s h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have he : (r.val : ℂ) = s.val + (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    rw [mul_add, mul_comm _ (k : ℂ)]
    exact hk
  have he' : r.val = s.val + (k : ℚ) := by exact_mod_cast he
  have hl : -1 < k := by
    exact_mod_cast (show (-1 : ℚ) < k by linarith only [r.property.1, s.property.2, he'])
  have hu : k < 1 := by
    exact_mod_cast (show (k : ℚ) < 1 by linarith only [r.property.2, s.property.1, he'])
  have hk0 : k = 0 := by omega
  exact Subtype.ext (by simpa only [hk0, Int.cast_zero, add_zero] using he')

theorem exists_angle (z : ℂ) (hz : 0 < orderOf z) :
    ∃ r : {r : ℚ // r ∈ Set.Ico 0 1}, angle r = z := by
  obtain ⟨a, ha, _, he⟩ :=
    (Complex.isPrimitiveRoot_iff z (orderOf z) hz.ne').mp (IsPrimitiveRoot.orderOf z)
  have hn : 0 < (orderOf z : ℚ) := by exact_mod_cast hz
  have hr : (a : ℚ) / orderOf z ∈ Set.Ico (0 : ℚ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
      (div_lt_one hn).mpr (by exact_mod_cast ha)⟩
  refine ⟨⟨_, hr⟩, ?_⟩
  simpa only [angle, Rat.cast_div, Rat.cast_natCast] using he

end FiniteBorsuk.RealTransfer.Arc
