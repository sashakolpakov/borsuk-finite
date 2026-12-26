module

public import FiniteBorsuk.HurwitzOrder
public import Mathlib.Analysis.PSeries

/-!
# The weighted height count in §7.3

A representative a⁻¹ b of norm at most 2 has ‖b‖ ≤ 2‖a‖. A single
representative per frequency gives injectivity of (a,b). The estimate
works for any common integer factor c of 2a, including its full content.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz
open scoped Quaternion Classical

/-- The analytic bound uses one denominator and numerator per frequency. -/
structure Family (ι : Type*) where
  a : ι → ℍ
  b : ι → ℍ
  c : ι → ℕ
  A : ι → ℍ
  integral_a : ∀ i, a i ∈ O
  integral_b : ∀ i, b i ∈ O
  nonzero : ∀ i, a i ≠ 0
  bounded : ∀ i, ‖b i‖ ≤ 2 * ‖a i‖
  integral_A : ∀ i, A i ∈ L
  factor : ∀ i, 2 * a i = c i * A i
  injective : Function.Injective fun i => (a i,b i)

/-- A four-dimensional box with a uniform cardinality bound for its
Lipschitz lattice points. -/
theorem lattice_box {r : ℝ} (hr : 1 ≤ r) :
    ∃ B : Finset ℍ, (B.card : ℝ) ≤ (3*r)^4 ∧ ∀ x ∈ L, ‖x‖ ≤ r → x ∈ B := by
  let I := Finset.Icc (-⌊r⌋) ⌊r⌋
  let f (v : Fin 4 → ↥I) : ℍ := ⟨(v 0).val,(v 1).val,(v 2).val,(v 3).val⟩
  refine ⟨Finset.univ.image f,?_,?_⟩
  · have hp : 0 ≤ ⌊r⌋ := Int.le_floor.mpr (by simp; linarith)
    have hI : (I.card : ℝ) ≤ 3*r := by
      have h : (I.card : ℤ) = ⌊r⌋+1-(-⌊r⌋) :=
        Int.card_Icc_of_le _ _ (by omega)
      have h' := congrArg (fun n : ℤ => (n : ℝ)) h
      push_cast at h'
      linarith [Int.floor_le r]
    have h : (Finset.univ.image f).card ≤ I.card^4 := by
      apply Finset.card_image_le.trans
      simp
    exact (show ((Finset.univ.image f).card : ℝ) ≤ (I.card : ℝ)^4 by
      exact_mod_cast h).trans (pow_le_pow_left₀ (by positivity) hI 4)
  · rintro _ ⟨a,b,c,d,rfl⟩ hx
    have he := (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ r)).mpr hx
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def'] at he
    change (a : ℝ)^2 + (b : ℝ)^2 + (c : ℝ)^2 + (d : ℝ)^2 ≤ r^2 at he
    have h (x : ℤ) (hh : (x : ℝ)^2 ≤ r^2) : x ∈ I := by
      rw [Finset.mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg]
      constructor <;> nlinarith
    have ha := h a (by nlinarith)
    have hb := h b (by nlinarith)
    have hc := h c (by nlinarith)
    have hd := h d (by nlinarith)
    exact Finset.mem_image.mpr ⟨![⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩],
      Finset.mem_univ _,rfl⟩

private lemma norm_two : ‖(2 : ℍ)‖ = 2 := by
  rw [← Nat.cast_ofNat (n := 2) (R := ℍ), ← Quaternion.coe_natCast,Quaternion.norm_coe]
  norm_num

namespace Family
variable {ι : Type*} (F : Family ι)

lemma height_ge_one (i : ι) : 1 ≤ ‖F.a i‖ :=
  norm_ge_one (F.integral_a i) (F.nonzero i)

lemma factor_norm (i : ι) : 2*‖F.a i‖ = F.c i * ‖F.A i‖ := by
  have h := congrArg norm (F.factor i)
  rw [norm_mul,norm_mul,norm_two,← Quaternion.coe_natCast,Quaternion.norm_coe,
    Real.norm_natCast] at h
  exact h

lemma content_pos (i : ι) : 0 < F.c i := by
  by_contra! he
  have h := F.factor_norm i
  rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero,zero_mul] at h
  linarith [F.height_ge_one i]

lemma content_le (i : ι) : (F.c i : ℝ) ≤ 2*‖F.a i‖ := by
  have hn : F.A i ≠ 0 := by
    intro h
    have hf := F.factor_norm i
    rw [h,norm_zero,mul_zero] at hf
    linarith [F.height_ge_one i]
  rw [F.factor_norm]
  exact le_mul_of_one_le_right (by positivity) (norm_ge_one (L_le_O (F.integral_A i)) hn)

/-- Inject each content fiber into the product of boxes for A and 2b. -/
theorem count_content (S : Finset ι) {r : ℝ} (hr : 1 ≤ r)
    (hs : ∀ i ∈ S, ‖F.a i‖ < 2*r) (m : ℕ) :
    ((S.filter (fun i => F.c i = m)).card : ℝ) ≤ (12*r/m)^4 * (24*r)^4 := by
  let T := S.filter (fun i => F.c i = m)
  by_cases ht : T.Nonempty
  · obtain ⟨i,hi⟩ := ht
    obtain ⟨his,him⟩ := Finset.mem_filter.mp hi
    have hm : (0 : ℝ) < m := by rw [← him]; exact_mod_cast F.content_pos i
    have hm' : 1 ≤ 4*r/m := by
      rw [le_div_iff₀ hm, ← him]
      linarith [F.content_le i, hs i his]
    obtain ⟨U,hU,hU'⟩ := lattice_box hm'
    obtain ⟨V,hV,hV'⟩ := lattice_box (show 1 ≤ 8*r by linarith)
    have hcount : T.card ≤ (U ×ˢ V).card := by
      apply Finset.card_le_card_of_injOn (fun x => (F.A x,2*F.b x))
      · intro x hx
        obtain ⟨hxs,hxm⟩ := Finset.mem_filter.mp hx
        apply Finset.mem_product.mpr
        constructor
        · apply hU' _ (F.integral_A x)
          rw [le_div_iff₀ hm, ← hxm, mul_comm, ← F.factor_norm]
          linarith [hs x hxs]
        · apply hV' _ (double_mem_L (F.integral_b x))
          rw [norm_mul,norm_two]
          linarith [hs x hxs, F.bounded x]
      · intro x hx y hy he
        have hxy : F.c x = F.c y :=
          (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
        have hn : (2 : ℍ) ≠ 0 := by
          intro h
          have h' := norm_two
          rw [h,norm_zero] at h'
          norm_num at h'
        apply F.injective
        apply Prod.ext
        · apply mul_left_cancel₀ hn
          change 2*F.a x = 2*F.a y
          rw [F.factor,F.factor,hxy,show F.A x = F.A y from congrArg Prod.fst he]
        · exact mul_left_cancel₀ hn (congrArg Prod.snd he)
    rw [Finset.card_product] at hcount
    have hcast : (T.card : ℝ) ≤ (U.card : ℝ)*V.card := by exact_mod_cast hcount
    apply hcast.trans
    convert mul_le_mul hU hV (by positivity) (by positivity) using 1
    ring
  · change (T.card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    simp only [Finset.card_empty,Nat.cast_zero]
    positivity

/-- The sum over all contents costs only a convergent p-series. -/
theorem count_weighted (S : Finset ι) {r : ℝ} (hr : 1 ≤ r)
    (hs : ∀ i ∈ S, ‖F.a i‖ < 2*r) :
    ∑ i ∈ S, (F.c i : ℝ) ≤ (12^4 * 24^4 * ∑' m : ℕ, ((m : ℝ)^3)⁻¹) * r^8 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image F.c)
    (fun i hi => Finset.mem_image_of_mem F.c hi)]
  calc
    _ ≤ ∑ m ∈ S.image F.c, (12^4*24^4*r^8) * ((m : ℝ)^3)⁻¹ := by
      apply Finset.sum_le_sum
      intro m hm
      have hp : (0 : ℝ) < m := by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
        exact_mod_cast F.content_pos i
      have he : ∑ i ∈ S with F.c i = m, (F.c i : ℝ) =
          ((S.filter (fun i => F.c i = m)).card : ℝ) * m := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [he]
      apply (mul_le_mul_of_nonneg_right (F.count_content S hr hs m) hp.le).trans_eq
      field_simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hh := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)).sum_le_tsum
        (S.image F.c) (by intros; positivity)
      apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ 12^4*24^4*r^8 by positivity)).trans_eq
      ring

end Family
end FiniteBorsuk.Hurwitz
