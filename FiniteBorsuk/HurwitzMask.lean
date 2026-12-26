module

public import FiniteBorsuk.HurwitzChart

/-!
# The full odd-prime mask

Over any commutative coefficient ring in which 2 is invertible the enlarged
chart parametrizes the null vectors with invertible v-coefficient exactly once.
No inversion of a general nonzero quaternion is allowed in the proof.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Chart
open scoped Quaternion

variable {R ι : Type*} [CommRing R] [Fintype ι]
variable {u v z w : ι → ℍ[R]}

lemma form_sub_right (x y z : ι → ℍ[R]) : form x (y-z) = form x y - form x z := by
  simp [form, mul_sub, Finset.sum_sub_distrib]

lemma form_X_self (h : Hyperbolic u v) (hz : Complement u v z) (t : ℍ[R]) :
    form (X u v z t) (X u v z t) = t + star t := by
  simp only [X, form_add_left, form_add_right, form_scale_left, form_scale_right,
    h.uu, h.uv, h.vu, h.vv, hz.zu, hz.zv, hz.uz, hz.vz,
    star_sub, star_mul, star_ofNat, form_symm z z, mul_zero, add_zero,
    zero_add, mul_one, one_mul]
  noncomm_ring

omit [Fintype ι] in
lemma scale_comp (x : ι → ℍ[R]) (a b : ℍ[R]) : scale (scale x a) b = scale x (a*b) := by
  funext i
  exact mul_assoc _ _ _

omit [Fintype ι] in
lemma scale_one (x : ι → ℍ[R]) : scale x 1 = x := by
  funext i
  exact mul_one _

private lemma two_unit (h₂ : IsUnit (2 : R)) : IsUnit (2 : ℍ[R]) := by
  simpa only [map_ofNat] using h₂.map (algebraMap R ℍ[R])

/-- Decomposition into the scalar hyperbolic plane and its complement,
normalized by the v-coefficient. -/
theorem normalize_X (h : Hyperbolic u v) (h₂ : IsUnit (2 : R))
    {x : ι → ℍ[R]} (hn : form x x = 0) (hv : form v x = 1) :
    ∃ z : ι → ℍ[R], Complement u v z ∧ ∃ t : ℍ[R], t.re = 0 ∧ X u v z t = x := by
  let c := form u x
  let y := x - u - scale v c
  let d := (two_unit h₂).unit
  let z := scale y ↑d⁻¹
  let t := c + 2 * form z z
  have hu : form u y = 0 := by
    simp only [y, form_sub_right, form_scale_right, h.uu, h.uv, sub_zero, one_mul, c, sub_self]
  have hv' : form v y = 0 := by
    simp only [y, form_sub_right, form_scale_right, hv, h.vu, h.vv, zero_mul, sub_self]
  have hz : Complement u v z := by
    constructor <;> simp only [z, form_scale_right, hu, hv', zero_mul]
  have he : X u v z t = x := by
    have he' : scale z 2 = y := by
      change scale (scale y ↑d⁻¹) ↑d = y
      rw [scale_comp, Units.inv_mul, scale_one]
    rw [X, he', show t - 2 * form z z = c by unfold t; abel]
    unfold y
    abel
  refine ⟨z,hz,t,?_,he⟩
  have hzero : t + star t = 0 := by rw [← form_X_self h hz t, he, hn]
  rw [Quaternion.self_add_star', ← Quaternion.coe_zero, Quaternion.coe_inj] at hzero
  exact h₂.mul_right_eq_zero.mp hzero

theorem mask_iff (h : Hyperbolic u v) (h₂ : IsUnit (2 : R)) (x : ι → ℍ[R]) :
    q x = 0 ∧ IsUnit (form v x) ↔
      ∃ z : ι → ℍ[R], Complement u v z ∧ ∃ t r : ℍ[R],
        t.re = 0 ∧ IsUnit r ∧ Y u v z t r = x := by
  constructor
  · rintro ⟨hn,hr⟩
    let r := hr.unit
    let y := scale x ↑r⁻¹
    have hn' : form y y = 0 := by
      unfold y
      rw [form_scale_right, form_scale_left, form_self,
        hn, Quaternion.coe_zero, mul_zero, zero_mul]
    have hv : form v y = 1 := by
      change form v (scale x ↑r⁻¹) = 1
      rw [form_scale_right]
      exact r.mul_inv
    obtain ⟨z,hz,t,ht,he⟩ := normalize_X h h₂ hn' hv
    refine ⟨z,hz,t,r,ht,r.isUnit,?_⟩
    rw [Y,he]
    change scale (scale x ↑r⁻¹) ↑r = x
    rw [scale_comp, Units.inv_mul, scale_one]
  · rintro ⟨z,hz,t,r,ht,hr,rfl⟩
    exact ⟨null_Y h hz ht r, by rw [recover_unit h hz]; exact hr⟩

/-- The recovered doubled parameter and the full coefficient are valid
even when the coefficient ring has characteristic two. -/
theorem recover_parameters (h : Hyperbolic u v)
    (hz : Complement u v z) (hw : Complement u v w) {t r b s : ℍ[R]}
    (hr : IsUnit r) (he : Y u v z t r = Y u v w b s) :
    r = s ∧ scale z 2 = scale w 2 ∧ t - 2 * form z z = b - 2 * form w w := by
  have hrs : r = s := by
    rw [← recover_unit h hz t r, he, recover_unit h hw]
  subst s
  have hX : X u v z t = X u v w b := by
    funext i
    exact hr.mul_right_cancel (congrFun he i)
  have hc : t - 2 * form z z = b - 2 * form w w := by
    rw [← recover_coefficient h hz t, hX, recover_coefficient h hw]
  rw [X,X,hc] at hX
  exact ⟨rfl,add_left_cancel (add_right_cancel hX),hc⟩

theorem mask_injective (h : Hyperbolic u v) (h₂ : IsUnit (2 : R))
    (hz : Complement u v z) (hw : Complement u v w) {t r b s : ℍ[R]}
    (hr : IsUnit r) (he : Y u v z t r = Y u v w b s) :
    z = w ∧ t = b ∧ r = s := by
  obtain ⟨hrs,hd,hc⟩ := recover_parameters h hz hw hr he
  have hzw : z = w := by
    funext i
    exact (two_unit h₂).mul_right_cancel (congrFun hd i)
  subst w
  exact ⟨rfl,sub_left_injective hc, hrs⟩

end FiniteBorsuk.Hurwitz.Chart
