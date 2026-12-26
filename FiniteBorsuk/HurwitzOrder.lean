module

public import FiniteBorsuk.Hurwitz
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# Additive orders and the two-primary part

The torus is the additive quotient by the Lipschitz order. A Hurwitz
denominator a clears the additive order after multiplication by 2 N(a).
Content controls the power of two in this integer.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz
open scoped Quaternion
open Quaternion (normSq)

def order (α : ℍ) := addOrderOf (QuotientAddGroup.mk' L.toAddSubgroup α)

lemma order_dvd_iff (α : ℍ) (n : ℕ) : order α ∣ n ↔ (n : ℍ) * α ∈ L := by
  rw [order, addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, nsmul_eq_mul]
  exact QuotientAddGroup.eq_zero_iff _

lemma order_dvd {a b : ℍ} (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    {n : ℕ} (hn : normSq a = n) : order (a⁻¹*b) ∣ 2*n := by
  rw [order_dvd_iff, Nat.cast_mul, Nat.cast_ofNat, ← Quaternion.coe_natCast,
    ← hn, ← Quaternion.star_mul_self, mul_assoc, mul_assoc, mul_inv_cancel_left₀ ha₀]
  exact double_mem_L (O.mul_mem (star_mem ha) hb)

theorem order_bound {a b : ℍ} (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0) :
    0 < order (a⁻¹*b) ∧ (order (a⁻¹*b) : ℝ) ≤ 2 * ‖a‖^2 := by
  obtain ⟨n,hn⟩ := normSq_nat ha
  have hn₀ : n ≠ 0 := fun he => (Quaternion.normSq_ne_zero.mpr ha₀) (by simp [hn,he])
  have hd := order_dvd ha hb ha₀ hn
  have hp : 0 < 2*n := by omega
  refine ⟨Nat.pos_of_dvd_of_pos hd hp,?_⟩
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, hn]
  exact_mod_cast Nat.le_of_dvd hp hd

/-- A primitive integral quaternion has no common integer factor > 1. -/
def Primitive (x : ℍ) : Prop := ∀ d : ℕ, ∀ y ∈ L, x = d * y → d ≤ 1

theorem exists_content {a : ℍ} (ha : a ∈ O) (ha₀ : a ≠ 0) :
    ∃ c : ℕ, c ≠ 0 ∧ ∃ A ∈ L, 2*a = c*A ∧ Primitive A := by
  classical
  let P (n : ℕ) := ∃ c : ℕ, ∃ A ∈ L, 2*a = c*A ∧ normSq A = n
  have hex : ∃ n, P n := by
    obtain ⟨n,hn⟩ := normSq_nat (L_le_O (double_mem_L ha))
    exact ⟨n,1,2*a,double_mem_L ha,by simp,hn⟩
  obtain ⟨c,A,hA,he,hn⟩ := Nat.find_spec hex
  have h₂ : (2 : ℍ) ≠ 0 := by
    intro h
    rw [← one_add_one_eq_two] at h
    have h' := congrArg QuaternionAlgebra.re h
    rw [Quaternion.re_add, Quaternion.re_one, Quaternion.re_zero] at h'
    norm_num at h'
  have hnz := mul_ne_zero h₂ ha₀
  have hc : c ≠ 0 := fun h => hnz (by simpa [h] using he)
  refine ⟨c,hc,A,hA,he,?_⟩
  intro d y hy hd
  by_contra! h
  have hy₀ : y ≠ 0 := fun hz => hnz (by simp [he,hd,hz])
  obtain ⟨m,hm⟩ := normSq_nat (L_le_O hy)
  have hmin : Nat.find hex ≤ m :=
    Nat.find_min' hex ⟨c*d,y,hy,by rw [Nat.cast_mul, mul_assoc, ← hd, ← he],hm⟩
  have hm₀ : m ≠ 0 := fun hz => (Quaternion.normSq_ne_zero.mpr hy₀) (by simp [hm,hz])
  rw [hd, map_mul, Quaternion.normSq_natCast, hm] at hn
  have he' : d^2 * m = Nat.find hex := by exact_mod_cast hn
  have hd' : 1 < d^2 := by nlinarith
  have hl := Nat.mul_lt_mul_of_pos_right hd' (Nat.pos_of_ne_zero hm₀)
  rw [one_mul, he'] at hl
  exact hl.not_ge hmin

private lemma residue_sq (x : ℤ) :
    x^2 % 8 = 1 ∨ (2 ∣ x ∧ (x^2 % 8 = 0 ∨ x^2 % 8 = 4)) := by
  rw [sq, Int.mul_emod]
  have h₁ : 0 ≤ x % 8 := Int.emod_nonneg x (by decide)
  have h₂ : x % 8 < 8 := Int.emod_lt_of_pos x (by decide)
  interval_cases h : x % 8 <;> norm_num <;> omega

private lemma four_squares {a b c d : ℤ} (h : 8 ∣ a^2+b^2+c^2+d^2) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d := by
  have ha := residue_sq a
  have hb := residue_sq b
  have hc := residue_sq c
  have hd := residue_sq d
  omega

lemma primitive_norm {A : ℍ} (hA : A ∈ L) (hp : Primitive A)
    {m : ℕ} (hm : normSq A = m) : ¬8 ∣ m := by
  intro hd
  rcases hA with ⟨a,b,c,d,rfl⟩
  rw [Quaternion.normSq_def'] at hm
  change (a : ℝ)^2+(b : ℝ)^2+(c : ℝ)^2+(d : ℝ)^2 = (m : ℝ) at hm
  have he : a^2+b^2+c^2+d^2 = (m : ℤ) := by exact_mod_cast hm
  have hs : (8 : ℤ) ∣ a^2+b^2+c^2+d^2 := by rw [he]; exact_mod_cast hd
  obtain ⟨⟨w,rfl⟩,⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ := four_squares hs
  have h := hp 2 ⟨w,x,y,z⟩ ⟨w,x,y,z,rfl⟩ (by
    conv_rhs => rw [Nat.cast_ofNat,two_mul]
    ext <;> simp <;> ring)
  omega

private lemma v₂_bound {n m q c : ℕ} (hn : n ≠ 0) (hc : c ≠ 0) (hm : ¬8 ∣ m)
    (hd : q ∣ 2*n) (he : 4*n = c^2*m) :
    q.factorization 2 ≤ 1 + 2 * c.factorization 2 := by
  have hm₀ : m ≠ 0 := fun h => hm (by simp [h])
  have hq : q ≠ 0 := (Nat.pos_of_dvd_of_pos hd (by omega)).ne'
  have hf := (Nat.factorization_le_iff_dvd hq (by omega : 2*n ≠ 0)).mpr hd 2
  have hfm : m.factorization 2 < 3 := by
    by_contra! h
    exact hm ((Nat.prime_two.pow_dvd_iff_le_factorization hm₀).mpr h)
  have h₁ : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  have h₂ : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2*2 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply,h₁]
  have he' := congrArg (fun n : ℕ => n.factorization 2) he
  simp only [Nat.factorization_mul (by decide : (4 : ℕ) ≠ 0) hn,
    Nat.factorization_mul (pow_ne_zero 2 hc) hm₀, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,h₂] at he'
  rw [Nat.factorization_mul (by decide) hn,Finsupp.add_apply,h₁] at hf
  omega

/-- The two-part of the additive order is at most twice the square of
the two-part of the content c of the doubled denominator. -/
theorem two_part_bound {a b A : ℍ} (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    {c : ℕ} (hc : c ≠ 0) (hA : A ∈ L) (he : 2*a = c*A) (hp : Primitive A) :
    2^((order (a⁻¹*b)).factorization 2) ≤ 2 * (2^(c.factorization 2))^2 := by
  obtain ⟨n,hn⟩ := normSq_nat ha
  obtain ⟨m,hm⟩ := normSq_nat (L_le_O hA)
  have hn₀ : n ≠ 0 := fun hz => (Quaternion.normSq_ne_zero.mpr ha₀) (by simp [hn,hz])
  have hnorm := congrArg normSq he
  rw [map_mul, map_mul, ← Nat.cast_ofNat (n := 2) (R := ℍ), Quaternion.normSq_natCast,
    Quaternion.normSq_natCast, hn, hm] at hnorm
  have hf : 4*n = c^2*m := by
    norm_num at hnorm
    exact_mod_cast hnorm
  have hval := v₂_bound hn₀ hc (primitive_norm hA hp hm) (order_dvd ha hb ha₀ hn) hf
  calc
    _ ≤ 2^(1+2*c.factorization 2) := Nat.pow_le_pow_right (by decide) hval
    _ = _ := by rw [pow_add, pow_one, mul_comm 2 (c.factorization 2), pow_mul]

end FiniteBorsuk.Hurwitz
