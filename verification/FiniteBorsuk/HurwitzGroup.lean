module

public import FiniteBorsuk.HurwitzImagUnits
public import Mathlib.Tactic.Abel

/-!
# Parameter group for the quaternionic congruence kernel

The imaginary coordinates form the central factor of a Heisenberg
group. The chart also has a right unit factor. The vanishing equation
on two chart values only sees their group difference.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart.Local
open scoped Quaternion Classical

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]

@[ext] structure Heis (u v : ι → ℍ[R]) where
  r : ℍ[R]ˣ
  z : middle u v
  t : ℍ[R]
  pure : t.re = 0

namespace Heis

variable {u v : ι → ℍ[R]}

def equiv : Heis u v ≃ Params u v where
  toFun g := (g.r,g.z,⟨g.t,g.pure⟩)
  invFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def c (a b : middle u v) : ℍ[R] := (cross a.val b.val).val

theorem c_add_left (a b x : middle u v) : c (a+b) x = c a x + c b x := by
  simp [c, cross, form_add_left, mul_add]

theorem c_add_right (a b x : middle u v) : c x (a+b) = c x a + c x b := by
  simp [c, cross, form_add_right, mul_add]

@[simp] theorem c_zero_left (x : middle u v) : c 0 x = 0 := by simp [c, cross, form]
@[simp] theorem c_zero_right (x : middle u v) : c x 0 = 0 := by simp [c, cross, form]
@[simp] theorem c_self (x : middle u v) : c x x = 0 := by simp [c, cross, form_self]

theorem c_neg_left (a b : middle u v) : c (-a) b = - c a b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← c_add_left, neg_add_cancel, c_zero_left]

theorem c_neg_right (a b : middle u v) : c a (-b) = - c a b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← c_add_right, neg_add_cancel, c_zero_right]

instance : Mul (Heis u v) where
  mul x y := ⟨x.r*y.r,x.z + y.z, x.t + y.t + c x.z y.z, by
    rw [Quaternion.re_add, Quaternion.re_add, x.pure,y.pure, c, (cross _ _).2, zero_add, zero_add]⟩
instance : One (Heis u v) where
  one := ⟨1,0,0,Quaternion.re_zero⟩
instance : Inv (Heis u v) where
  inv x := ⟨x.r⁻¹,-x.z,-x.t,by rw [Quaternion.re_neg, x.pure, neg_zero]⟩

@[simp] theorem mul_r (x y : Heis u v) : (x*y).r = x.r*y.r := rfl
@[simp] theorem mul_z (x y : Heis u v) : (x*y).z = x.z+y.z := rfl
@[simp] theorem mul_t (x y : Heis u v) : (x*y).t = x.t+y.t+c x.z y.z := rfl
@[simp] theorem one_r : (1 : Heis u v).r = 1 := rfl
@[simp] theorem one_z : (1 : Heis u v).z = 0 := rfl
@[simp] theorem one_t : (1 : Heis u v).t = 0 := rfl
@[simp] theorem inv_r (x : Heis u v) : x⁻¹.r = x.r⁻¹ := rfl
@[simp] theorem inv_z (x : Heis u v) : x⁻¹.z = -x.z := rfl
@[simp] theorem inv_t (x : Heis u v) : x⁻¹.t = -x.t := rfl

instance : Group (Heis u v) where
  mul_assoc x y z := by
    apply Heis.ext
    · simp [mul_assoc]
    · simp [add_assoc]
    · simp only [mul_t, mul_z, c_add_left, c_add_right]
      abel
  one_mul x := by apply Heis.ext <;> simp
  mul_one x := by apply Heis.ext <;> simp
  inv_mul_cancel x := by apply Heis.ext <;> simp [c_neg_left]

def incidence (x : Heis u v) : Prop := 2 * normForm x.z = 0 ∧ x.t = 0

theorem point_orthogonal_iff (h : Hyperbolic u v) (x y : Heis u v) :
    form (point (equiv x)) (point (equiv y)) = 0 ↔ incidence (x*y⁻¹) := by
  have hw := form_Y_imag_iff h x.z.property y.z.property x.r.isUnit y.r.isUnit
    ⟨x.t,x.pure⟩ ⟨y.t,y.pure⟩
  refine hw.trans ?_
  simp only [incidence, mul_z, inv_z, mul_t, inv_t, c_neg_right]
  rw [← sub_eq_add_neg, normForm, Submodule.coe_sub]
  refine and_congr_right fun _ => Imag.ext_iff.trans ?_
  change y.t = x.t - c x.z y.z ↔ x.t + -y.t + -c x.z y.z = 0
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero]
  rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm y.t, eq_comm]

theorem near_iff (h : Hyperbolic u v) (f : R →+* S) (d : R) (x y : Heis u v) :
    Near f d (equiv x) (equiv y) ↔
      quatMap f (x*y⁻¹).r.val = 1 ∧
      (∃ a : middle u v, (x*y⁻¹).z = d • a) ∧ incidence (x*y⁻¹) := by
  unfold Near
  rw [point_orthogonal_iff h, mul_r, inv_r, mul_z, inv_z, ← sub_eq_add_neg,
    Units.val_mul, map_mul]
  have he : quatMap f x.r.val * quatMap f y.r⁻¹.val = 1 ↔
      quatMap f x.r.val = quatMap f y.r.val := by
    constructor
    · intro h
      apply (y.r⁻¹.isUnit.map (quatMap f)).mul_right_cancel
      rw [h, ← map_mul, Units.mul_inv, map_one]
    · intro h
      rw [h, ← map_mul, Units.mul_inv, map_one]
  rw [he]
  rfl

/-- Applying a ring homomorphism to all parameters preserves the group law. -/
def reduce (f : R →+* S) :
    Heis u v →* Heis (quatMap f ∘ u) (quatMap f ∘ v) where
  toFun x :=
    { r := Units.map (quatMap f).toMonoidHom x.r
      z := ⟨quatMap f ∘ x.z.val, by
        have hx : Complement u v x.z.val := x.z.property
        constructor <;> rw [← quatMap_form] <;> simp [hx.uz, hx.vz]⟩
      t := quatMap f x.t
      pure := by simp [quatMap, x.pure] }
  map_one' := by
    apply Heis.ext
    · simp
    · exact Subtype.ext (funext fun _ => map_zero _)
    · simp
  map_mul' x y := by
    apply Heis.ext
    · simp
    · exact Subtype.ext (funext fun _ => map_add _ _ _)
    · simp only [mul_t, map_add]
      have hm (a : ℍ[R]) : quatMap f a.im = (quatMap f a).im := by ext <;> simp [quatMap]
      simp [c, cross, hm, quatMap_form, map_ofNat]


variable {f : R →+* S} {u' v' : ι → ℍ[S]}

/-- Use prescribed representatives for the two reduced vectors. -/
def reduceTo (f : R →+* S) (hu : quatMap f ∘ u = u') (hv : quatMap f ∘ v = v') :
    Heis u v →* Heis u' v' := by
  subst u' v'
  exact reduce f

theorem reduceTo_r (hu : quatMap f ∘ u = u') (hv : quatMap f ∘ v = v') (x : Heis u v) :
    (reduceTo f hu hv x).r.val = quatMap f x.r.val := by subst u' v'; rfl
theorem reduceTo_z (hu : quatMap f ∘ u = u') (hv : quatMap f ∘ v = v') (x : Heis u v) :
    (reduceTo f hu hv x).z.val = quatMap f ∘ x.z.val := by subst u' v'; rfl
theorem reduceTo_t (hu : quatMap f ∘ u = u') (hv : quatMap f ∘ v = v') (x : Heis u v) :
    (reduceTo f hu hv x).t = quatMap f x.t := by subst u' v'; rfl

/-- The near-pair restriction forces equal parameters at the smaller
modulus. This also works at two, where chart equality alone could lose a bit. -/
theorem reduceTo_eq (hu : quatMap f ∘ u = u') (hv : quatMap f ∘ v = v') (x y : Heis u v)
    (h : Hyperbolic u v) {d : R} (hd : f d = 0) (hne : Near f d (equiv x) (equiv y)) :
    reduceTo f hu hv x = reduceTo f hu hv y := by
  apply Heis.ext
  · apply Units.ext
    rw [reduceTo_r, reduceTo_r]
    exact hne.1
  · apply Subtype.ext
    rw [reduceTo_z, reduceTo_z]
    obtain ⟨a,ha⟩ := hne.2.1
    have ha' : x.z.val - y.z.val = d • a.val := congrArg Subtype.val ha
    exact funext fun i => quatMap_congr f hd (a := a.val i) (congrFun ha' i)
  · rw [reduceTo_t, reduceTo_t]
    exact (hne.imag h hd).symm

private theorem qsurj (hf : Function.Surjective f) :
    Function.Surjective (quatMap f) := by
  intro y
  obtain ⟨a,ha⟩ := hf y.re
  obtain ⟨b,hb⟩ := hf y.imI
  obtain ⟨c,hc⟩ := hf y.imJ
  obtain ⟨d,hd⟩ := hf y.imK
  exact ⟨⟨a,b,c,d⟩, Quaternion.ext _ _ ha hb hc hd⟩

/-- Lift freely and then remove the two hyperbolic components. -/
theorem reduceTo_surjective (hu : quatMap f ∘ u = u') (hv : quatMap f ∘ v = v')
    (h : Hyperbolic u v) (hf : Function.Surjective f)
    (hr : ∀ r : ℍ[S]ˣ, ∃ s : ℍ[R]ˣ, quatMap f s.val = r.val) :
    Function.Surjective (reduceTo f hu hv) := by
  intro y
  obtain ⟨r,hr⟩ := hr y.r
  obtain ⟨t,ht⟩ := qsurj hf y.t
  let t' : ℍ[R] := ⟨0,t.imI,t.imJ,t.imK⟩
  have ht' : quatMap f t' = y.t := by
    apply Quaternion.ext
    · change f 0 = y.t.re
      rw [map_zero, y.pure]
    · have hcomp := congrArg QuaternionAlgebra.imI ht
      exact hcomp
    · have hcomp := congrArg QuaternionAlgebra.imJ ht
      exact hcomp
    · have hcomp := congrArg QuaternionAlgebra.imK ht
      exact hcomp
  choose a ha using fun i => qsurj hf (y.z.val i)
  have ha' : quatMap f ∘ a = y.z.val := funext ha
  let x := a + scale u (-(form v a)) + scale v (-(form u a))
  have hx : Complement u v x := by
    constructor <;> simp [x, form_add_right, form_scale_right, h.uu, h.uv, h.vu, h.vv]
  have hm : quatMap f ∘ x = y.z.val := by
    have hy : Complement u' v' y.z.val := y.z.property
    have h₁ : quatMap f (form u a) = 0 := by rw [quatMap_form, hu, ha', hy.uz]
    have h₂ : quatMap f (form v a) = 0 := by rw [quatMap_form, hv, ha', hy.vz]
    funext i
    simp [x, scale, h₁, h₂, ha]
  refine ⟨⟨r, ⟨x,hx⟩, t', rfl⟩, ?_⟩
  apply Heis.ext
  · apply Units.ext
    rw [reduceTo_r]
    exact hr
  · apply Subtype.ext
    rw [reduceTo_z]
    exact hm
  · rw [reduceTo_t]
    exact ht'

end Heis
end FiniteBorsuk.Hurwitz.Chart.Local
