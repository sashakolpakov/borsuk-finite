module

public import FiniteBorsuk.HurwitzChart
public import FiniteBorsuk.RealPadic

/-!
# Rank-five local input

We construct the scalar hyperbolic pair and a primitive quaternionic null
vector in its complement at every prime. The odd-prime complement vector
has scalar coordinates (0,-b,a,1,0). At two it uses two real columns.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Chart
open scoped Quaternion

theorem dyadic_root : ∃ t : ℤ_[2], 1+t+2*t^2 = 0 := by
  let F : Polynomial ℤ := 1 + Polynomial.X + 2 * Polynomial.X^2
  have h₁ : F.aeval (-1 : ℤ_[2]) = 2 := by simp [F, map_ofNat]
  have h₂ : F.derivative.aeval (-1 : ℤ_[2]) = -3 := by
    simp [F, map_ofNat, Polynomial.derivative_mul, Polynomial.derivative_pow]
    ring
  have h : ‖F.aeval (-1 : ℤ_[2])‖ < ‖F.derivative.aeval (-1 : ℤ_[2])‖^2 := by
    rw [h₁, h₂, norm_neg, show ‖(3 : ℤ_[2])‖ = 1 from
      by simpa using (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by decide),
      one_pow]
    simpa using (PadicInt.norm_natCast_lt_one_iff (p := 2) (n := 2)).mpr (by decide)
  obtain ⟨t,ht,_⟩ := hensels_lemma h
  exact ⟨t,by simpa [F, map_ofNat] using ht⟩

lemma dyadic_inverse (t : ℤ_[2]) : ∃ c : ℤ_[2], (1+4*t+2)*c = 1 := by
  let x := 1+4*t+2
  refine ⟨x.inv,PadicInt.mul_inv ?_⟩
  by_contra he
  have hx : ‖x‖ < 1 := PadicInt.not_isUnit_iff.mp (fun hu => he (PadicInt.isUnit_iff.mp hu))
  have h₂ : ‖(2 : ℤ_[2])‖ < 1 := by
    simpa using (PadicInt.norm_natCast_lt_one_iff (p := 2) (n := 2)).mpr (by decide)
  have h₁ := PadicInt.norm_lt_one_add hx (PadicInt.norm_lt_one_mul
    (z1 := -1-2*t) h₂)
  rw [show x + (-1-2*t)*2 = 1 by unfold x; ring, norm_one] at h₁
  exact lt_irrefl _ h₁

section Explicit

variable {R : Type*} [CommRing R]

def scalar (f : Fin 5 → R) : Fin 5 → ℍ[R] := fun i => f i

private lemma scalar_form (f g : Fin 5 → R) :
    form (scalar f) (scalar g) = ↑(∑ i, f i * g i) := by
  simp only [form, scalar, Quaternion.star_coe, ← Quaternion.coe_mul]
  exact (map_sum (algebraMap R ℍ[R]) (fun i => f i * g i) Finset.univ).symm

def U₂ (b : R) := scalar ![b,1,1,1,2]

def V₂ (b c : R) := scalar ![c-b*c^2, -c^2, -c^2, -c^2, c-2*c^2]

def Z₂ (t : R) : Fin 5 → ℍ[R] :=
  ![0, ⟨1+2*t,1,0,0⟩, ⟨-1,-1,0,0⟩, ⟨-2*t,0,0,0⟩, 0]

lemma dyadic_pair {b c : R} (hb : b^2 + 7 = 0) (hc : (b+2)*c = 1) :
    Hyperbolic (U₂ b) (V₂ b c) := by
  unfold U₂ V₂
  constructor
  · rw [scalar_form, ← Quaternion.coe_zero, Quaternion.coe_inj]
    simp [Fin.sum_univ_succ]
    linear_combination hb
  · rw [scalar_form, ← Quaternion.coe_one, Quaternion.coe_inj]
    simp [Fin.sum_univ_succ]
    linear_combination hc - c^2 * hb
  · rw [scalar_form, ← Quaternion.coe_zero, Quaternion.coe_inj]
    simp [Fin.sum_univ_succ]
    linear_combination c^4 * hb - 2*c^2 * hc

lemma dyadic_complement (b c t : R) :
    Complement (U₂ b) (V₂ b c) (Z₂ t) := by
  constructor <;> ext <;> simp [form, U₂, V₂, Z₂, scalar, Fin.sum_univ_succ] <;> ring

lemma dyadic_null {t : R} (ht : 1+t+2*t^2 = 0) : q (Z₂ t) = 0 := by
  simp [q, Z₂, Quaternion.normSq_def', Fin.sum_univ_succ]
  linear_combination 4 * ht

def Uodd (a b : R) := scalar ![1,a,b,0,0]

def Vodd (a b c : R) := scalar ![1-c,-c*a,-c*b,0,0]

def Zodd (a b : R) := scalar ![0,-b,a,1,0]

lemma odd_pair {a b c : R} (hab : a^2+b^2 = -1) (hc : 2*c = 1) :
    Hyperbolic (Uodd a b) (Vodd a b c) := by
  unfold Uodd Vodd
  constructor
  · rw [scalar_form, ← Quaternion.coe_zero, Quaternion.coe_inj]
    simp [Fin.sum_univ_succ]
    linear_combination hab
  · rw [scalar_form, ← Quaternion.coe_one, Quaternion.coe_inj]
    simp [Fin.sum_univ_succ]
    linear_combination -c * hab
  · rw [scalar_form, ← Quaternion.coe_zero, Quaternion.coe_inj]
    simp [Fin.sum_univ_succ]
    linear_combination c^2 * hab - hc

lemma odd_complement (a b c : R) :
    Complement (Uodd a b) (Vodd a b c) (Zodd a b) := by
  unfold Uodd Vodd Zodd
  constructor <;> rw [scalar_form, ← Quaternion.coe_zero, Quaternion.coe_inj] <;>
    simp [Fin.sum_univ_succ] <;> ring

lemma odd_null {a b : R} (hab : a^2+b^2 = -1) : q (Zodd a b) = 0 := by
  simp [q, Zodd, scalar, Quaternion.normSq_coe, Fin.sum_univ_succ]
  linear_combination hab

end Explicit

/-- Scalar hyperbolic pair and primitive complementary zero at rank five,
with an explicit coordinate equal to one to certify primitivity. -/
theorem local_input (p : ℕ) [Fact p.Prime] :
    ∃ u v z : Fin 5 → ℍ[ℤ_[p]], (∀ i, (u i).im = 0 ∧ (v i).im = 0) ∧
      Hyperbolic u v ∧ Complement u v z ∧ q z = 0 ∧
      (∃ i, (z i).re = 1 ∨ (z i).imI = 1) := by
  by_cases hp₂ : p = 2
  · subst p
    obtain ⟨t,ht⟩ := dyadic_root
    obtain ⟨c,hc⟩ := dyadic_inverse t
    have hb : (1+4*t)^2 + 7 = 0 := by linear_combination 8 * ht
    exact ⟨U₂ (1+4*t),V₂ (1+4*t) c,Z₂ t,by simp [U₂,V₂,scalar],
      dyadic_pair hb hc,dyadic_complement _ _ _,dyadic_null ht,1,Or.inr rfl⟩
  · obtain ⟨a,b,hab⟩ := RealTransfer.odd_squares hp₂
    obtain ⟨c,hc⟩ := isUnit_iff_dvd_one.mp (RealTransfer.two_unit hp₂)
    have hc := hc.symm
    exact ⟨Uodd a b,Vodd a b c,Zodd a b,by simp [Uodd,Vodd,scalar],
      odd_pair hab hc,odd_complement _ _ _,odd_null hab,3,Or.inl rfl⟩


private def pad {R : Type*} [CommRing R] (k : ℕ) (x : Fin 5 → ℍ[R]) : Fin (5+k) → ℍ[R] :=
  Fin.append x 0

private lemma pad_form {R : Type*} [CommRing R] (k : ℕ) (x y : Fin 5 → ℍ[R]) :
    form (pad k x) (pad k y) = form x y := by
  simp [form, Fin.sum_univ_add, pad, Fin.append_left, Fin.append_right]

/-- The same local input extends to every n ≥ 5 by zero padding. -/
theorem local_input_ge_five (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 5 ≤ n) :
    ∃ u v z : Fin n → ℍ[ℤ_[p]], (∀ i, (u i).im = 0 ∧ (v i).im = 0) ∧
      Hyperbolic u v ∧ Complement u v z ∧ q z = 0 ∧
      (∃ i, (z i).re = 1 ∨ (z i).imI = 1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,v,z,hs,h,hz,hq,i,hi⟩ := local_input p
  refine ⟨pad k u,pad k v,pad k z,?_,?_,?_,?_,Fin.castAdd k i,?_⟩
  · intro j
    induction j using Fin.addCases with
    | left i => simpa [pad, Fin.append_left] using hs i
    | right i => simp [pad, Fin.append_right]
  · exact ⟨(pad_form k u u).trans h.uu, (pad_form k u v).trans h.uv,
      (pad_form k v v).trans h.vv⟩
  · exact ⟨(pad_form k u z).trans hz.uz, (pad_form k v z).trans hz.vz⟩
  · apply Quaternion.coe_injective
    rw [← form_self, pad_form, form_self, hq]
  · simpa [pad, Fin.append_left] using hi

end FiniteBorsuk.Hurwitz.Chart
