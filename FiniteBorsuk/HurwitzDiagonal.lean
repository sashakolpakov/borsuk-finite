module

public import FiniteBorsuk.HurwitzLocal
public import FiniteBorsuk.RealEuler

/-!
# Quantitative local bounds in quaternionic order five

Forcing the difference to be a multiple of p^k can cost a fixed
factor at a restricted prime. At all unrestricted odd primes the
loss is at most 1/p², uniformly in the precision.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart.Local

open FiniteBorsuk.RealTransfer (bit residue unit_of_residue loss factor)
open scoped Quaternion Classical

variable {n j p : ℕ}

theorem count_affine {R : Type*} [CommRing R] [Fintype R] [IsAddCyclic R]
    {u v : Fin n → ℍ[R]} [Fintype (middle u v)] (a : middle u v) {d : ℕ} (hd : 0 < d)
    (E F : middle u v → Prop) (hf : ∀ x, E x → F (a + (d : R) • x)) :
    (∑ x, bit (E x)) ≤ d^(n*4) * ∑ x, bit (F x) := by
  let f : middle u v → middle u v := fun x => a + (d : R) • x
  let S := Finset.univ.filter E
  let K := (nsmulAddMonoidHom (α := R) d).ker
  have hK : Nat.card (Fin n × Fin 4 → K) ≤ d^(n*4) := by
    rw [Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_fin, IsAddCyclic.card_nsmulAddMonoidHom_ker]
    exact Nat.pow_le_pow_left (Nat.gcd_le_right _ hd) (n*4)
  have hfiber (b : middle u v) (hb : b ∈ S.image f) : (S.filter (fun x => f x = b)).card ≤ d^(n*4) := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
    let T := S.filter (fun y => f y = f x)
    have ht (y : T) : (d : R) • (y.val - x) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.mpr (add_left_cancel (Finset.mem_filter.mp y.prop).2)
    let e : ℍ[R] ≃+ (Fin 4 → R) := QuaternionAlgebra.addEquivTuple (-1) 0 (-1)
    let g (y : T) (i : Fin n × Fin 4) : K := ⟨e (y.val.val i.1 - x.val i.1) i.2, by
      change d • (e (y.val.val i.1 - x.val i.1) i.2) = 0
      have he : d • (y.val.val i.1 - x.val i.1) = 0 := by
        rw [← Nat.cast_smul_eq_nsmul R]
        exact congrFun (congrArg Subtype.val (ht y)) i.1
      have ho := congrArg e he
      rw [map_nsmul, map_zero] at ho
      exact congrFun ho i.2⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have hx : e (a.val.val i - x.val i) = e (b.val.val i - x.val i) :=
        funext fun j => congrArg Subtype.val (congrFun hab (i,j))
      exact sub_left_inj.mp (e.injective hx)
    have h := (Nat.card_le_card_of_injective g hg).trans hK
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
    exact h
  have hs : S.image f ⊆ Finset.univ.filter F := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf x (Finset.mem_filter.mp hx).2⟩
  simp only [bit, Finset.sum_boole, Nat.cast_id]
  exact (S.card_le_mul_card_image _ hfiber).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hs))


section Frames

variable {R : Type*} [CommRing R]

/-- The imaginary translate of the real null vector and the fourth
coordinate provide all four pairings without a choice of basis. -/
def oddFrame (a b c : R) (hab : a^2+b^2 = -1) :
    Odd (Uodd a b) (Vodd a b c) := by
  let I : ℍ[R] := ⟨0,1,0,0⟩
  let z := Zodd a b
  let e : Fin 5 → ℍ[R] := ![0,0,0,1,0]
  have hz : Complement (Uodd a b) (Vodd a b c) z := odd_complement _ _ _
  have he : Complement (Uodd a b) (Vodd a b c) e := by
    constructor <;> simp [e, form, Uodd, Vodd, scalar, Fin.sum_univ_succ]
  have hx : form z z = 0 := by rw [form_self, odd_null hab, Quaternion.coe_zero]
  have ha : form e z = 1 := by simp [e,z,Zodd,scalar,form,Fin.sum_univ_succ]
  refine ⟨⟨z,hz⟩, ⟨scale z I,?_⟩, ⟨e,he⟩, ⟨scale e I,?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> rw [form_scale_right] <;> simp [hz.uz, hz.vz]
  · constructor <;> rw [form_scale_right] <;> simp [he.uz, he.vz]
  · exact odd_null hab
  · change q (scale z I) = 0
    apply Quaternion.coe_injective
    rw [← form_self, form_scale_left, form_scale_right, hx, zero_mul, mul_zero,
      Quaternion.coe_zero]
  · change (form z (scale z I)).re = 0
    rw [form_scale_right, hx, zero_mul, Quaternion.re_zero]
  · change (form e z).re = 1
    rw [ha, Quaternion.re_one]
  · change (form e (scale z I)).re = 0
    rw [form_scale_right, ha, one_mul]
  · change (form (scale e I) z).re = 0
    rw [form_scale_left, ha, mul_one, Quaternion.re_star]
  · change (form (scale e I) (scale z I)).re = 1
    rw [form_scale_left, form_scale_right, ha, one_mul]
    simp [I]

def dyadicFrame (b c t : R) (ht : 1+t+2*t^2 = 0) :
    Dyadic (U₂ b) (V₂ b c) := by
  let I : ℍ[R] := ⟨0,1,0,0⟩
  let e : Fin 5 → ℍ[R] := ![0,I,0,-I,0]
  have he : Complement (U₂ b) (V₂ b c) e := by
    constructor <;> ext <;> simp [form, U₂, V₂, scalar, Fin.sum_univ_succ, e, I]
  refine ⟨⟨Z₂ t, dyadic_complement _ _ _⟩, ⟨e, he⟩, dyadic_null ht, ?_⟩
  change (form (Z₂ t) e).re = 1
  simp [form, Z₂, e, I, Fin.sum_univ_succ]

end Frames


section Count

variable [hp : Fact p.Prime] {u v : Fin n → ℍ[ZMod (p^j)]} [Fintype (middle u v)]

def localCount (u v : Fin n → ℍ[ZMod (p^j)]) [Fintype (middle u v)] (k : ℕ) : ℕ :=
  ∑ z : middle u v, bit ((∃ w : middle u v, z = ((p^k : ℕ) : ZMod (p^j)) • w) ∧
    2 * normForm z = 0)

theorem odd_count (A : Odd u v) (hj : 0 < j) (k : ℕ) (ho : p ≠ 2) :
    (p^2 - 1) * Fintype.card (middle u v) ≤
      p^2 * (p^j * ((p^k)^(n*4) * localCount u v k)) := by
  have hc := A.count_zeros (residue hj) (unit_of_residue hj) ho
  rw [ZMod.card] at hc
  refine hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
  unfold localCount
  apply count_affine (0 : middle u v) (pow_pos hp.out.pos k)
  intro z hz
  rw [zero_add]
  exact ⟨⟨z, rfl⟩, by rw [norm_smul, hz]; simp⟩

theorem even_count (A : Dyadic u v) (hj : 0 < j) (k : ℕ) (he : p = 2) :
    Fintype.card (middle u v) ≤ p^j * ((p^k * 4)^(n*4) * localCount u v k) := by
  have hu (t : ZMod (p^j)) : IsUnit (1 + 2 * t) := by
    apply unit_of_residue hj
    have h2 : (2 : ZMod p) = 0 := by
      change ((2 : ℕ) : ZMod p) = 0
      rw [CharP.cast_eq_zero_iff]
      exact dvd_of_eq he
    rw [map_add, map_one, map_mul, map_ofNat, h2, zero_mul, add_zero]
    exact one_ne_zero
  have hc := A.count_corr hu
  rw [ZMod.card] at hc
  rw [← hc]
  apply Nat.mul_le_mul_left
  let r := ((p^k : ℕ) : ZMod (p^j))
  unfold localCount
  apply count_affine (r • A.z) (Nat.mul_pos (pow_pos hp.out.pos k) (by decide))
  intro w hw
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_smul, ← smul_add]
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [norm_smul, A.Q_corr, hw]
  simp

def localWeight (u v : Fin n → ℍ[ZMod (p^j)]) [Fintype (middle u v)] (k : ℕ) : ℝ :=
  ((p^j : ℕ) : ℝ) * localCount u v k / Fintype.card (middle u v)

theorem weight_lower (hj : 0 < j) (k : ℕ)
    (ho : p ≠ 2 → Nonempty (Odd u v)) (he : p = 2 → Nonempty (Dyadic u v)) :
    factor p ≤ (loss (n*4) p k : ℝ) * localWeight u v k := by
  have hp' := hp.out.pos
  have h : (p^2 - 1) * Fintype.card (middle u v) ≤
      p^2 * (p^j * (loss (n*4) p k * localCount u v k)) := by
    by_cases h : p = 2
    · apply (Nat.mul_le_mul_left (p^2 - 1) (even_count (he h).some hj k h)).trans
      simp only [loss, ite_eq_left h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · simpa only [loss, ite_eq_right h, mul_one] using odd_count (ho h).some hj k h
  have hc : 0 < (Fintype.card (middle u v) : ℝ) := by positivity
  have ht : 1 ≤ p^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp'.ne')
  have h' : ((p : ℝ)^2 - 1) * Fintype.card (middle u v) ≤
      (p : ℝ)^2 * ((p^j : ℕ) * ((loss (n*4) p k : ℝ) * localCount u v k)) := by
    exact_mod_cast h
  rw [localWeight, ← mul_div_assoc, factor, div_le_div_iff₀ (by positivity) hc]
  refine h'.trans_eq ?_
  ring

end Count

end FiniteBorsuk.Hurwitz.Chart.Local
