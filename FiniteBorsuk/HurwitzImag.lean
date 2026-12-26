module

public import FiniteBorsuk.HurwitzLocal

/-!
# Integration over the imaginary coordinates in the quaternionic chart

For fixed complementary vectors, each row and each column has either
one solution or none. The condition for one solution is the scalar
equation 2 q(z-w) = 0, including over rings of even characteristic.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart

open FiniteBorsuk.RealTransfer (bit)
open scoped Quaternion Classical

/-- The three free coordinates of a quaternion with zero real part. -/
def Imag (R : Type*) [CommRing R] := {t : ℍ[R] // t.re = 0}

def Imag.equiv (R : Type*) [CommRing R] : Imag R ≃ R × R × R where
  toFun t := (t.1.imI, t.1.imJ, t.1.imK)
  invFun a := ⟨⟨0, a.1, a.2.1, a.2.2⟩, rfl⟩
  left_inv t := Subtype.ext (Quaternion.ext _ _ t.2.symm rfl rfl rfl)
  right_inv _ := rfl

instance Imag.fintype {R : Type*} [CommRing R] [Fintype R] : Fintype (Imag R) :=
  Fintype.ofEquiv _ (Imag.equiv R).symm

theorem Imag.card (R : Type*) [CommRing R] [Fintype R] :
    Fintype.card (Imag R) = Fintype.card R ^ 3 := by
  rw [Fintype.card_congr (Imag.equiv R), Fintype.card_prod, Fintype.card_prod]
  ring

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The imaginary term in the product formula. -/
def cross (z w : ι → ℍ[R]) : Imag R :=
  ⟨4 * (form z w).im, by
    rw [show (4 : ℍ[R]) = 1+1+1+1 by norm_num, add_mul, add_mul, add_mul, one_mul]
    simp⟩

def partner (z w : ι → ℍ[R]) (t : Imag R) : Imag R :=
  ⟨t.1 - (cross z w).1, by rw [Quaternion.re_sub, t.2, (cross z w).2, sub_zero]⟩

def partnerInv (z w : ι → ℍ[R]) (b : Imag R) : Imag R :=
  ⟨b.1 + (cross z w).1, by rw [Quaternion.re_add, b.2, (cross z w).2, add_zero]⟩

variable {u v z w : ι → ℍ[R]} {r s : ℍ[R]}

theorem Imag.ext_iff {x y : Imag R} : x = y ↔ x.1 = y.1 :=
  ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩

theorem partner_iff (z w : ι → ℍ[R]) (t b : Imag R) :
    b = partner z w t ↔ t = partnerInv z w b := by
  rw [Imag.ext_iff, Imag.ext_iff]
  change b.1 = t.1 - (cross z w).1 ↔ t.1 = b.1 + (cross z w).1
  rw [eq_sub_iff_add_eq, eq_comm]

/-- The unit factors have no effect on the equations at any precision. -/
theorem form_Y_imag_iff (h : Hyperbolic u v) (hz : Complement u v z) (hw : Complement u v w)
    (hr : IsUnit r) (hs : IsUnit s) (t b : Imag R) :
    form (Y u v z t.1 r) (Y u v w b.1 s) = 0 ↔
      2 * q (z-w) = 0 ∧ b = partner z w t := by
  rw [form_Y_zero_iff _ _ _ _ _ _ hr hs, form_X h hz hw t.2]
  change -(2 * ↑(q (z-w))) + b.1 - t.1 + (cross z w).1 = (0 : ℍ[R]) ↔ _
  have he : (2 : ℍ[R]) * ↑(q (z-w)) = ↑(2 * q (z-w)) := by
    rw [two_mul, two_mul, Quaternion.coe_add]
  rw [he]
  constructor
  · intro H
    have Hq := congrArg QuaternionAlgebra.re H
    simp only [Quaternion.re_add, Quaternion.re_sub, Quaternion.re_neg, Quaternion.re_coe,
      (cross z w).2, b.2, t.2, Quaternion.re_zero, add_zero, sub_zero, neg_eq_zero] at Hq
    refine ⟨Hq, Subtype.ext ?_⟩
    rw [Hq, Quaternion.coe_zero, neg_zero, zero_add] at H
    change b.1 = t.1 - (cross z w).1
    apply sub_eq_zero.mp
    convert H using 1
    abel
  · rintro ⟨Hq, rfl⟩
    rw [Hq, Quaternion.coe_zero, neg_zero, zero_add]
    change t.1 - (cross z w).1 - t.1 + (cross z w).1 = 0
    abel

/-- If the two middle coordinates agree modulo d, the only possible
imaginary coordinates for a zero pairing also agree modulo d. -/
theorem imag_congr (h : Hyperbolic u v) (hz : Complement u v z) (hw : Complement u v w)
    (hr : IsUnit r) (hs : IsUnit s) (t b : Imag R)
    (hy : form (Y u v z t.1 r) (Y u v w b.1 s) = 0)
    {d : R} {a : ι → ℍ[R]} (hd : z - w = d • a) :
    ∃ c : Imag R, b.1 - t.1 = d • c.1 := by
  have hwz : w + d • a = z := by rw [← hd]; abel
  have hf : form z z = form z w + d • form z a := by
    calc
      form z z = form z (w + d • a) := congrArg (form z) hwz.symm
      _ = _ := by rw [form_add_right, ← scale_scalar, form_scale_right, Quaternion.mul_coe_eq_smul]
  have hc : (cross z w).1 + d • (cross z a).1 = 0 := by
    change 4 * (form z w).im + d • (4 * (form z a).im) = 0
    rw [← mul_smul_comm, ← mul_add, ← Quaternion.im_smul, ← Quaternion.im_add,
      ← hf, form_self, Quaternion.im_coe, mul_zero]
  refine ⟨cross z a, ?_⟩
  rw [((form_Y_imag_iff h hz hw hr hs t b).mp hy).2]
  change t.1 - (cross z w).1 - t.1 = _
  rw [eq_neg_of_add_eq_zero_left hc]
  abel

variable [Fintype R]

theorem sum_imag_row (h : Hyperbolic u v) (hz : Complement u v z) (hw : Complement u v w)
    (hr : IsUnit r) (hs : IsUnit s) (t : Imag R) :
    (∑ b : Imag R, bit (form (Y u v z t.1 r) (Y u v w b.1 s) = 0)) =
      bit (2 * q (z-w) = 0) := by
  simp_rw [form_Y_imag_iff h hz hw hr hs]
  by_cases hq : 2 * q (z-w) = 0 <;> simp [bit,hq]

theorem sum_imag_col (h : Hyperbolic u v) (hz : Complement u v z) (hw : Complement u v w)
    (hr : IsUnit r) (hs : IsUnit s) (b : Imag R) :
    (∑ t : Imag R, bit (form (Y u v z t.1 r) (Y u v w b.1 s) = 0)) =
      bit (2 * q (z-w) = 0) := by
  simp_rw [form_Y_imag_iff h hz hw hr hs, partner_iff z w]
  by_cases hq : 2 * q (z-w) = 0 <;> simp [bit,hq]

namespace Local

variable [Fintype (middle u v)]

/-- The congruence on the middle coordinates is a condition on their
difference. Summing out the last three coordinates leaves one scalar
zero count, independent of the fixed row and of both units. -/
theorem sum_Y_row (h : Hyperbolic u v) (hr : IsUnit r) (hs : IsUnit s)
    (d : R) (z : middle u v) (t : Imag R) :
    (∑ w : middle u v, ∑ b : Imag R, bit ((∃ a : middle u v, z-w = d • a) ∧
      form (Y u v z.val t.1 r) (Y u v w.val b.1 s) = 0)) =
      ∑ x : middle u v, bit ((∃ a : middle u v, x = d • a) ∧ 2 * normForm x = 0) := by
  refine Fintype.sum_equiv (Equiv.subLeft z) _ _ ?_
  intro w
  change _ = bit ((∃ a : middle u v, z-w = d • a) ∧ 2 * q (z.val-w.val) = 0)
  by_cases hw : ∃ a : middle u v, z-w = d • a
  · simp only [hw, true_and]
    exact sum_imag_row h z.property w.property hr hs t
  · simp [bit, hw]

/-- The corresponding column sum has the same value as the row sum. -/
theorem sum_Y_col (h : Hyperbolic u v) (hr : IsUnit r) (hs : IsUnit s)
    (d : R) (w : middle u v) (b : Imag R) :
    (∑ z : middle u v, ∑ t : Imag R, bit ((∃ a : middle u v, z-w = d • a) ∧
      form (Y u v z.val t.1 r) (Y u v w.val b.1 s) = 0)) =
      ∑ x : middle u v, bit ((∃ a : middle u v, x = d • a) ∧ 2 * normForm x = 0) := by
  refine Fintype.sum_equiv (Equiv.subRight w) _ _ ?_
  intro z
  change _ = bit ((∃ a : middle u v, z-w = d • a) ∧ 2 * q (z.val-w.val) = 0)
  by_cases hz : ∃ a : middle u v, z-w = d • a
  · simp only [hz, true_and]
    exact sum_imag_col h z.property w.property hr hs b
  · simp [bit, hz]

end Local

end FiniteBorsuk.Hurwitz.Chart
