module

public import FiniteBorsuk.HurwitzOrder
public import FiniteBorsuk.HurwitzImagUnits

/-!
# A scalar Bézout witness for a primitive quaternion

The real part of a right product is the dot product with the last
three signs reversed. A single integral right multiplier therefore
witnesses scalar primitivity at every prime and every precision.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz
open scoped Quaternion

theorem primitive_lift {A : ℍ} (ha : A ∈ L) (hp : Primitive A) :
    ∃ X E : ℍ[ℤ], Chart.quatMap (Int.castRingHom ℝ) X = A ∧ (X * E).re = 1 := by
  obtain ⟨a,b,c,d,rfl⟩ := ha
  let u : ℤ := Int.gcd a b
  let v : ℤ := Int.gcd c d
  let m := Int.gcd u v
  have hdiv (n : ℕ) (hn : n ∣ m) : n ≤ 1 := by
    have h : (n : ℤ) ∣ (Int.gcd u v : ℤ) := Int.natCast_dvd_natCast.mpr hn
    have hu := h.trans (Int.gcd_dvd_left u v)
    have hv := h.trans (Int.gcd_dvd_right u v)
    obtain ⟨w,hw⟩ := hu.trans (Int.gcd_dvd_left a b)
    obtain ⟨x,hx⟩ := hu.trans (Int.gcd_dvd_right a b)
    obtain ⟨y,hy⟩ := hv.trans (Int.gcd_dvd_left c d)
    obtain ⟨z,hz⟩ := hv.trans (Int.gcd_dvd_right c d)
    refine hp n ⟨w,x,y,z⟩ ⟨w,x,y,z,rfl⟩ ?_
    rw [← Quaternion.coe_natCast, Quaternion.coe_mul_eq_smul]
    ext <;> simp [hw,hx,hy,hz]
  have hm : m = 1 := by
    have h := hdiv m (dvd_refl _)
    have hne : m ≠ 0 := fun he => by
      have := hdiv 2 (by rw [he]; exact dvd_zero _)
      omega
    omega
  refine ⟨⟨a,b,c,d⟩,⟨Int.gcdA a b * Int.gcdA u v,-(Int.gcdB a b * Int.gcdA u v),
    -(Int.gcdA c d * Int.gcdB u v),-(Int.gcdB c d * Int.gcdB u v)⟩,rfl,?_⟩
  have hu : u = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab _ _
  have hv : v = c * Int.gcdA c d + d * Int.gcdB c d := Int.gcd_eq_gcd_ab _ _
  have he : 1 = u * Int.gcdA u v + v * Int.gcdB u v := by
    rw [← Int.gcd_eq_gcd_ab, show Int.gcd u v = 1 from hm, Nat.cast_one]
  rw [Quaternion.re_mul,he]
  conv_rhs =>
    lhs; lhs; rw [hu]
  conv_rhs =>
    rhs; lhs; rw [hv]
  simp only
  ring

end FiniteBorsuk.Hurwitz
