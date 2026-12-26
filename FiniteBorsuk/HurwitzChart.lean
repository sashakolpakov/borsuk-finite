module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The enlarged quaternionic null chart

These identities hold over any commutative coefficient ring, in particular
over local rings and their finite quotients, including residue characteristic 2.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Chart
open scoped Quaternion

variable {R ι : Type*} [CommRing R] [Fintype ι]

def form (x y : ι → ℍ[R]) : ℍ[R] := ∑ i, star (x i) * y i

def q (x : ι → ℍ[R]) : R := ∑ i, Quaternion.normSq (x i)

def scale (x : ι → ℍ[R]) (r : ℍ[R]) : ι → ℍ[R] := fun i => x i * r

lemma form_self (x : ι → ℍ[R]) : form x x = ↑(q x) := by
  simp only [form, q, Quaternion.star_mul_self]
  exact (map_sum (algebraMap R ℍ[R]) (fun i => Quaternion.normSq (x i)) Finset.univ).symm

lemma form_symm (x y : ι → ℍ[R]) : star (form x y) = form y x := by
  simp [form, star_sum, star_mul]

lemma form_add_left (x y z : ι → ℍ[R]) : form (x+y) z = form x z + form y z := by
  simp [form, add_mul, Finset.sum_add_distrib]

lemma form_add_right (x y z : ι → ℍ[R]) : form x (y+z) = form x y + form x z := by
  simp [form, mul_add, Finset.sum_add_distrib]

lemma form_sub (x y : ι → ℍ[R]) :
    form (x-y) (x-y) = form x x - form x y - form y x + form y y := by
  simp only [form, Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  abel

lemma form_scale_left (x y : ι → ℍ[R]) (r : ℍ[R]) :
    form (scale x r) y = star r * form x y := by
  simp only [form, scale, star_mul, Finset.mul_sum, mul_assoc]

lemma form_scale_right (x y : ι → ℍ[R]) (r : ℍ[R]) :
    form x (scale y r) = form x y * r := by
  simp only [form, scale, Finset.sum_mul, mul_assoc]

structure Hyperbolic (u v : ι → ℍ[R]) : Prop where
  uu : form u u = 0
  uv : form u v = 1
  vv : form v v = 0

structure Complement (u v z : ι → ℍ[R]) : Prop where
  uz : form u z = 0
  vz : form v z = 0

/-- The parameter t has zero real part in the nullity and product identities. -/
def X (u v z : ι → ℍ[R]) (t : ℍ[R]) : ι → ℍ[R] :=
  u + scale z 2 + scale v (t - 2 * form z z)

def Y (u v z : ι → ℍ[R]) (t r : ℍ[R]) : ι → ℍ[R] :=
  scale (X u v z t) r

variable {u v z w : ι → ℍ[R]}

lemma Hyperbolic.vu (h : Hyperbolic u v) : form v u = 1 := by
  rw [← form_symm, h.uv, star_one]

lemma Complement.zu (h : Complement u v z) : form z u = 0 := by
  rw [← form_symm, h.uz, star_zero]

lemma Complement.zv (h : Complement u v z) : form z v = 0 := by
  rw [← form_symm, h.vz, star_zero]

lemma recover_unit (h : Hyperbolic u v) (hz : Complement u v z) (t r : ℍ[R]) :
    form v (Y u v z t r) = r := by
  simp only [Y, X, form_add_right, form_scale_right, h.vu, hz.vz, h.vv,
    zero_mul, add_zero, one_mul]

lemma recover_coefficient (h : Hyperbolic u v) (hz : Complement u v z) (t : ℍ[R]) :
    form u (X u v z t) = t - 2 * form z z := by
  simp only [X, form_add_right, form_scale_right, h.uu, hz.uz, h.uv,
    zero_mul, zero_add, one_mul]

private lemma imag_star {t : ℍ[R]} (ht : t.re = 0) : star t = -t := by
  ext <;> simp [ht]

private lemma sub_star (x : ℍ[R]) : x - star x = 2 * x.im := by
  rw [two_mul]
  ext <;> simp [sub_eq_add_neg]

/-- The mixed product formula of §3. No division by two is used. -/
theorem form_X (h : Hyperbolic u v) (hz : Complement u v z) (hw : Complement u v w)
    {t : ℍ[R]} (ht : t.re = 0) (b : ℍ[R]) :
    form (X u v z t) (X u v w b) =
      -(2 * ↑(q (z-w))) + b - t + 4 * (form z w).im := by
  rw [← form_self, form_sub, ← form_symm z w]
  have hi := sub_star (form z w)
  simp only [X, form_add_left, form_add_right, form_scale_left, form_scale_right,
    h.uu, h.uv, h.vu, h.vv, hz.zu, hz.zv, hw.uz, hw.vz,
    star_sub, star_mul, star_ofNat, form_symm z z, imag_star ht,
    mul_zero, add_zero, zero_add, mul_one, one_mul]
  rw [show (4 : ℍ[R]) * (form z w).im = 2 * (form z w - star (form z w)) by
    rw [hi]; noncomm_ring]
  noncomm_ring

theorem null_X (h : Hyperbolic u v) (hz : Complement u v z)
    {t : ℍ[R]} (ht : t.re = 0) : form (X u v z t) (X u v z t) = 0 := by
  rw [form_X h hz hz ht, form_self, sub_self]
  simp [q]

theorem form_Y (u v z w : ι → ℍ[R]) (t r b s : ℍ[R]) :
    form (Y u v z t r) (Y u v w b s) =
      star r * form (X u v z t) (X u v w b) * s := by
  rw [Y, Y, form_scale_right, form_scale_left]

theorem null_Y (h : Hyperbolic u v) (hz : Complement u v z)
    {t : ℍ[R]} (ht : t.re = 0) (r : ℍ[R]) : q (Y u v z t r) = 0 := by
  apply Quaternion.coe_injective
  rw [← form_self, form_Y, null_X h hz ht, mul_zero, zero_mul, Quaternion.coe_zero]

theorem form_Y_zero_iff (u v z w : ι → ℍ[R]) (t b : ℍ[R])
    {r s : ℍ[R]} (hr : IsUnit r) (hs : IsUnit s) :
    form (Y u v z t r) (Y u v w b s) = 0 ↔ form (X u v z t) (X u v w b) = 0 := by
  rw [form_Y, hs.mul_left_eq_zero, hr.star.mul_right_eq_zero]

/-- Testing the derivative along Bᵢ = vᵢ b detects every nonzero A
whenever the left factor h(v,x) is invertible. -/
theorem exists_nonzero_test {A g : ℍ[R]} (ha : A ≠ 0) (hg : IsUnit g) :
    ∃ b : ℍ[R], (A * star g * b).re ≠ 0 := by
  by_contra! he
  apply ha
  apply hg.star.mul_left_eq_zero.mp
  generalize A * star g = D at he ⊢
  exact Quaternion.ext _ _ (by simpa using he 1)
    (by simpa using he ⟨0,1,0,0⟩) (by simpa using he ⟨0,0,1,0⟩)
    (by simpa using he ⟨0,0,0,1⟩)

lemma re_comm (a b : ℍ[R]) : (a*b).re = (b*a).re := by
  rw [Quaternion.re_mul, Quaternion.re_mul]
  ring

/-- In the odd-prime mask, a primitive four-tuple gives a nonzero
coefficient modulo p. This proves the derivative test even for a quaternion
algebra with zero divisors. -/
theorem mask_derivative {A : ℍ[R]} (ha : A ≠ 0) (h₂ : IsUnit (2 : R))
    {x : ι → ℍ[R]} (hg : IsUnit (form v x)) :
    ∃ b : ℍ[R], 2 * (form x (scale (scale v b) A)).re ≠ 0 := by
  obtain ⟨b,hb⟩ := exists_nonzero_test ha hg
  refine ⟨b, ?_⟩
  rw [form_scale_right, form_scale_right, re_comm, ← mul_assoc, ← form_symm v x]
  exact fun h => hb (h₂.mul_right_eq_zero.mp h)

/-- The norm polynomial before division by the scalar p^h. -/
theorem norm_polynomial (x y : ι → ℍ[R]) (s : R) :
    q (x + scale y ↑s) = q x + 2*s*(form x y).re + s^2*q y := by
  have he := congrArg QuaternionAlgebra.re
    (form_self (x + scale y (s : ℍ[R]))).symm
  rw [form_add_left, form_add_right, form_add_right,
    form_scale_left, form_scale_right, form_scale_right, form_scale_left,
    form_self x, form_self y, ← form_symm x y, Quaternion.star_coe] at he
  simp at he
  rw [he]
  ring

end FiniteBorsuk.Hurwitz.Chart
