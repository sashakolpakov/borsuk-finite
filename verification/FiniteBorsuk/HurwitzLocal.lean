module

public import FiniteBorsuk.HurwitzFive
public import FiniteBorsuk.RealDiagonal

/-!
# Local perpendicularity counts on the quaternionic complement

The complement is a module over the scalar ring. At odd primes two
orthogonal null directions can be obtained from a single real vector by
placing it in two quaternionic coordinates. At two we use the explicit
mixed vector of the rank-five construction and translate in a direction
dual for the real bilinear form.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart

open FiniteBorsuk.RealTransfer (bit sum_translate sum_zero two_ne)
open scoped Quaternion Classical

variable {R ι : Type*} [CommRing R] [Fintype ι]

omit [Fintype ι] in
theorem scale_scalar (x : ι → ℍ[R]) (t : R) : scale x ↑t = t • x := by
  funext i
  exact Quaternion.mul_coe_eq_smul _ _

def middle (u v : ι → ℍ[R]) : Submodule R (ι → ℍ[R]) where
  carrier := {z | Complement u v z}
  zero_mem' := by constructor <;> simp [form]
  add_mem' := by
    intro x y hx hy
    change Complement u v x at hx
    change Complement u v y at hy
    constructor <;> simp [form_add_right, hx.uz, hx.vz, hy.uz, hy.vz]
  smul_mem' := by
    intro t z hz
    change Complement u v z at hz
    rw [← scale_scalar]
    constructor <;> simp [form_scale_right, hz.uz, hz.vz]

namespace Local

variable {u v : ι → ℍ[R]} {p : ℕ}

def normForm (x : middle u v) : R := q x.val
def pairing (x y : middle u v) : R := (form x.val y.val).re

theorem pairing_comm (x y : middle u v) : pairing x y = pairing y x := by
  simp only [pairing, ← form_symm x.val y.val, Quaternion.re_star]

theorem pairing_self (x : middle u v) : pairing x x = normForm x := by
  rw [pairing, form_self, Quaternion.re_coe, normForm]

@[simp] theorem pairing_add (x y z : middle u v) :
    pairing (x+y) z = pairing x z + pairing y z := by
  simp [pairing, form_add_left]

@[simp] theorem pairing_smul (x z : middle u v) (t : R) :
    pairing (t • x) z = t * pairing x z := by
  simp only [pairing, Submodule.coe_smul_of_tower, ← scale_scalar, form_scale_left,
    Quaternion.star_coe, Quaternion.coe_mul_eq_smul]
  simp

theorem norm_add (z x : middle u v) (t : R) :
    normForm (z + t • x) = normForm z + 2 * (pairing z x) * t + normForm x * t^2 := by
  simp only [normForm, Submodule.coe_add, Submodule.coe_smul_of_tower, ← scale_scalar,
    norm_polynomial, pairing]
  ring

theorem norm_smul (x : middle u v) (t : R) :
    normForm (t • x) = t * (t * normForm x) := by
  rw [← pairing_self, pairing_smul, pairing_comm, pairing_smul, pairing_self]

structure Odd (u v : ι → ℍ[R]) where
  x : middle u v
  y : middle u v
  a : middle u v
  b : middle u v
  xx : normForm x = 0
  yy : normForm y = 0
  xy : pairing x y = 0
  ax : pairing a x = 1
  ay : pairing a y = 0
  bx : pairing b x = 0
  by' : pairing b y = 1

structure Dyadic (u v : ι → ℍ[R]) where
  z : middle u v
  e : middle u v
  zz : normForm z = 0
  ze : pairing z e = 1

variable [Fintype R] [Fintype (middle u v)]

theorem count_line (x : middle u v) (hx : normForm x = 0) (E : middle u v → Prop)
    (hE : ∀ z (t : R), E (z + t • x) ↔ E z)
    (hu : ∀ z, E z → IsUnit (2 * (pairing z x))) :
    Fintype.card R * (∑ z, bit (E z ∧ normForm z = 0)) = ∑ z, bit (E z) := by
  rw [← sum_translate (fun z => bit (E z ∧ normForm z = 0)) (fun t : R => t • x)]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : E z
  · simp only [hE, h, true_and, bit, ite_true]
    apply sum_zero (fun t : R => normForm (z + t • x))
    intro t s hts
    simp only [norm_add, hx, zero_mul, add_zero] at hts
    exact (hu z h).mul_left_cancel (add_left_cancel hts)
  · simp [hE, h, bit]

namespace Odd

variable [Fact p.Prime] (A : Odd u v) (π : R →+* ZMod p)

def residues (z : middle u v) : ZMod p × ZMod p :=
  (π (pairing z A.x), π (pairing z A.y))

omit [Fintype R] in
theorem count_bad :
    (p^2) * (∑ z, bit (A.residues π z = 0)) = Fintype.card (middle u v) := by
  choose lift hlift using ZMod.ringHom_surjective π
  let shift (t : ZMod p × ZMod p) := lift t.1 • A.a + lift t.2 • A.b
  have hs (z : middle u v) (t : ZMod p × ZMod p) :
      A.residues π (z + shift t) = A.residues π z + t := by
    ext <;> simp [residues, shift, ← add_assoc, A.ax, A.ay, A.bx, A.by', hlift]
  have hc : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  rw [← hc, ← sum_translate (fun z => bit (A.residues π z = 0)) shift]
  have he (z : middle u v) : (∑ t, bit (A.residues π (z + shift t) = 0)) = 1 := by
    simp only [hs]
    exact sum_zero (fun t => A.residues π z + t) (add_right_injective _)
  simp only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

theorem count_good (hu : ∀ a, π a ≠ 0 → IsUnit a) (hp : p ≠ 2) :
    Fintype.card (middle u v) ≤ Fintype.card R * (∑ z : middle u v, bit (normForm z = 0)) +
      ∑ z, bit (A.residues π z = 0) := by
  let E (z : middle u v) := π (pairing z A.x) ≠ 0
  let F (z : middle u v) := ¬ E z ∧ π (pairing z A.y) ≠ 0
  have htwo : IsUnit (2 : R) := hu 2 (by rw [map_ofNat]; exact two_ne hp)
  have he := count_line A.x A.xx E
    (by intros; simp [E, pairing_self, A.xx]) (fun _ hz => htwo.mul (hu _ hz))
  have hf := count_line A.y A.yy F
    (by intros; simp [F, E, pairing_self, A.yy, pairing_comm A.y A.x, A.xy])
    (fun _ hz => htwo.mul (hu _ hz.2))
  have partition (z : middle u v) : 1 = bit (E z) + bit (F z) + bit (A.residues π z = 0) := by
    by_cases h : π (pairing z A.x) = 0 <;>
      by_cases h' : π (pairing z A.y) = 0 <;> simp [bit, E, F, h, h', residues, Prod.ext_iff]
  have hpart : Fintype.card (middle u v) =
      (∑ z, bit (E z)) + (∑ z, bit (F z)) + ∑ z, bit (A.residues π z = 0) := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      using Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => partition z)
  rw [hpart, ← he, ← hf, ← Nat.left_distrib, ← Finset.sum_add_distrib]
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)) _
  intro z _
  by_cases h : E z <;> by_cases hq : normForm z = 0 <;> simp [bit, F, h, hq]
  split <;> decide

include A in
theorem count_zeros (hu : ∀ a, π a ≠ 0 → IsUnit a) (hp : p ≠ 2) :
    (p^2 - 1) * Fintype.card (middle u v) ≤ p^2 * (Fintype.card R * ∑ z : middle u v, bit (normForm z = 0)) := by
  have h := Nat.mul_le_mul_left (p^2) (A.count_good π hu hp)
  rw [Nat.left_distrib, A.count_bad π] at h
  rw [Nat.sub_mul, Nat.one_mul]
  exact Nat.sub_le_iff_le_add.mpr h

end Odd

namespace Dyadic

variable (A : Dyadic u v)

def corr (w : middle u v) := pairing A.z w + 2 * normForm w

omit [Fintype R] [Fintype (middle u v)] in
theorem diff (w : middle u v) (s t : R) :
    A.corr (w + s • A.e) - A.corr (w + t • A.e) =
    (1 + 2 * (2 * (pairing w A.e) + normForm A.e * (s + t))) * (s - t) := by
  rw [corr, corr, norm_add, norm_add, pairing_comm A.z, pairing_comm A.z]
  simp only [pairing_add, pairing_smul, pairing_comm A.e A.z, A.ze]
  ring

theorem count_corr (hu : ∀ t : R, IsUnit (1 + 2 * t)) :
    Fintype.card R * (∑ w, bit (A.corr w = 0)) = Fintype.card (middle u v) := by
  rw [← sum_translate (fun w => bit (A.corr w = 0)) (fun t : R => t • A.e)]
  have he (w : middle u v) : ∑ t : R, bit (A.corr (w + t • A.e) = 0) = 1 := by
    apply sum_zero (fun t : R => A.corr (w + t • A.e))
    intro s t h
    change A.corr (w + s • A.e) = A.corr (w + t • A.e) at h
    have he := A.diff w s t
    rw [h, sub_self] at he
    apply sub_eq_zero.mp
    exact (hu _).mul_left_cancel (he.symm.trans (mul_zero _).symm)
  simp only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

omit [Fintype R] [Fintype (middle u v)] in
theorem Q_corr (w : middle u v) : normForm (A.z + (4 : R) • w) = 8 * A.corr w := by
  rw [norm_add, show normForm A.z = 0 from A.zz]
  unfold corr
  ring

end Dyadic

end Local
end FiniteBorsuk.Hurwitz.Chart
