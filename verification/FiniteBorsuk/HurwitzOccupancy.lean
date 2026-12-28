module

public import FiniteBorsuk.HurwitzApprox
public import FiniteBorsuk.HurwitzHeight

/-!
# Occupancy for quaternionic minor arcs

Lift each rational frequency by exactly the lattice translate used for the
perturbed frequency. The lifted values have separation at least 1/H.
On a single fiber the perturbed difference is exactly (x−y)β.
This gives the two simultaneous packing estimates without counting wraps.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz
open scoped Quaternion Classical

private lemma packing {ι : Type*} (T : Finset ι) (f : ι → ℍ)
    {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (hdiam : ∀ i ∈ T, ∀ j ∈ T, ‖f i - f j‖ ≤ B * d)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → d ≤ ‖f i - f j‖) :
    (T.card : ℝ) ≤ (6 * (2 * B + 1))^4 := by
  by_cases ht : T.Nonempty
  · obtain ⟨i₀, hi₀⟩ := ht
    let g (i : ι) := (2/d) • (f i - f i₀)
    choose r hr near using fun i => exists_near (g i)
    obtain ⟨s,hs,hs'⟩ := lattice_box (show 1 ≤ 2 * (2 * B + 1) by linarith)
    have card : T.card ≤ s.card := by
      refine Finset.card_le_card_of_injOn (fun i => 2 * r i) ?_ ?_
      · intro i hi
        apply hs' _ (double_mem_L (hr i))
        have hg : ‖g i‖ ≤ 2 * B := by
          rw [show g i = (2/d) • (f i - f i₀) from rfl,
            norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
          have h := mul_le_mul_of_nonneg_left (hdiam i hi i₀ hi₀)
            (show 0 ≤ 2/d by positivity)
          convert h using 1
          field_simp
        rw [two_mul]
        have hh := norm_sub_le (g i) (g i - r i)
        rw [sub_sub_cancel] at hh
        linarith only [hh, near i, hg, norm_add_le (r i) (r i)]
      · intro i hi j hj he
        have h2 : (2 : ℍ) ≠ 0 := by
          rw [← Nat.cast_ofNat (n := 2) (R := ℍ), ← Quaternion.coe_natCast,
            ← Quaternion.coe_zero, Ne, Quaternion.coe_inj]
          norm_num
        have hr' := mul_left_cancel₀ h2 he
        by_contra hne
        have hg : 2 ≤ ‖g i - g j‖ := by
          simp only [g, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,Real.norm_eq_abs,
            abs_of_pos (show 0 < 2/d by positivity)]
          convert mul_le_mul_of_nonneg_left (hsep i hi j hj hne)
            (show 0 ≤ 2/d by positivity) using 1
          field_simp
        have h := norm_sub_le (g i - r i) (g j - r j)
        rw [hr',sub_sub_sub_cancel_right] at h
        have h' := near i
        rw [hr'] at h'
        linarith only [hg,h,h',near j]
    rw [show 6 * (2 * B + 1) = 3 * (2 * (2 * B + 1)) by ring]
    exact le_trans (by exact_mod_cast card : (T.card : ℝ) ≤ s.card) hs
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Coordinate order used by the Lipschitz lattice. -/
def entries (x : ℍ) : Fin 4 → ℝ := ![x.re,x.imI,x.imJ,x.imK]

lemma entries_sub (x y : ℍ) (i : Fin 4) :
    entries (x-y) i = entries x i - entries y i := by fin_cases i <;> rfl

lemma norm_bound {x : ℍ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |entries x i| ≤ r) : ‖x‖ ≤ 2*r := by
  have hs (i) : (entries x i)^2 ≤ r^2 := sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2
  have he : ‖x‖^2 = (entries x 0)^2 + (entries x 1)^2 + (entries x 2)^2 + (entries x 3)^2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    rfl
  nlinarith only [he, hs 0, hs 1, hs 2, hs 3, hr, norm_nonneg x]

def integerPart (x : ℍ) : ℍ :=
  ⟨(⌊x.re⌋:ℤ),(⌊x.imI⌋:ℤ),(⌊x.imJ⌋:ℤ),(⌊x.imK⌋:ℤ)⟩

lemma integerPart_mem (x : ℍ) : integerPart x ∈ L :=
  ⟨⌊x.re⌋,⌊x.imI⌋,⌊x.imJ⌋,⌊x.imK⌋,rfl⟩

def torusRep (x : ℍ) : ℍ := x - integerPart x

lemma entries_torusRep (x : ℍ) (i : Fin 4) :
    entries (torusRep x) i = Int.fract (entries x i) := by fin_cases i <;> rfl

/-- Bounded-height parameter of a minor arc. -/
def scaleHeight (N : ℕ) (a β : ℍ) := ‖a‖ * (1 + (N : ℝ)^2 * ‖β‖)

lemma scaleHeight_pos {a : ℍ} (hnz : a ≠ 0) (N : ℕ) (β : ℍ) :
    0 < scaleHeight N a β := by
  have := norm_pos_iff.mpr hnz
  unfold scaleHeight
  positivity

lemma scaleHeight_le {N : ℕ} {a β : ℍ} (hsize : ‖a‖ ≤ 2*N)
    (herr : ‖β‖ * N * ‖a‖ ≤ 2) : scaleHeight N a β ≤ 4*N := by
  unfold scaleHeight
  linarith only [hsize, mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α := ℝ) N)]

/-- Number of lattice inputs whose perturbed products fall in a given grid cube.
The cardinality counts the original indices, including coincident frequencies. -/
theorem cell_count {ι : Type*} {N : ℕ} {a b β : ℍ}
    (hN : 0 < N) (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    (hr : Reduced a b) (hsize : ‖a‖ ≤ 2*N) (herr : ‖β‖ * N * ‖a‖ ≤ 2)
    (T : Finset ι) (x : ι → ℍ) (hinj : Function.Injective x)
    (hL : ∀ i ∈ T, x i ∈ L) (hbox : ∀ i ∈ T, ‖x i‖ ≤ 2*N)
    (hcell : ∀ i ∈ T, ∀ j ∈ T,
      ‖torusRep (x i * (a⁻¹*b+β)) - torusRep (x j * (a⁻¹*b+β))‖ * N ≤ 2) :
    (T.card : ℝ) ≤ (14400 * N / scaleHeight N a β)^4 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hA := norm_pos_iff.mpr ha₀
  have hH := scaleHeight_pos ha₀ N β
  let w (i : ι) := integerPart (x i * (a⁻¹*b+β))
  let k (i : ι) := x i * (a⁻¹*b) - w i
  let z (i : ι) := torusRep (x i * (a⁻¹*b+β))
  have hk (i j) : k i - k j = (x i-x j)*(a⁻¹*b) - (w i-w j) := by
    unfold k
    rw [sub_mul]
    abel
  have hz (i j) : z i-z j = k i-k j + (x i-x j)*β := by
    unfold z torusRep k w
    rw [mul_add,mul_add,sub_mul]
    abel
  have hx (i) (hi : i ∈ T) (j) (hj : j ∈ T) : ‖x i-x j‖ ≤ 4*N := by
    linarith only [norm_sub_le (x i) (x j),hbox i hi,hbox j hj]
  have hw (i j) : w i - w j ∈ L := L.sub_mem (integerPart_mem _) (integerPart_mem _)
  have hkeys : ((T.image k).card : ℝ) ≤ 150^4 := by
    rw [show (150:ℝ) = 6 * (2*12+1) by norm_num]
    apply packing _ id (d := 1 / ‖a‖) (by positivity) (by positivity)
    · intro p hp q hq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
      change ‖k i-k j‖ ≤ 12 * (1 / ‖a‖)
      rw [show k i-k j = (z i-z j) - (x i-x j)*β by rw [hz,add_sub_cancel_right]]
      apply (norm_sub_le _ _).trans
      rw [norm_mul, ← mul_div_assoc, le_div_iff₀ hA]
      have h1 : ‖z i-z j‖ * ‖a‖ ≤ 4 := by
        have hc : ‖z i-z j‖ * N ≤ 2 := hcell i hi j hj
        linarith only [hc, mul_le_mul_of_nonneg_left hsize (norm_nonneg (z i-z j))]
      have h2 := mul_le_mul_of_nonneg_right (hx i hi j hj)
        (mul_nonneg (norm_nonneg β) hA.le)
      linarith only [h1,h2,herr]
    · intro p hp q hq he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
      change 1 / ‖a‖ ≤ ‖k i-k j‖
      rw [hk]
      apply residual_spacing ha hb ha₀ (L_le_O (L.sub_mem (hL i hi) (hL j hj)))
        (L_le_O (hw i j))
      intro e
      exact he (sub_eq_zero.mp (by rw [hk,e,sub_self]))
  let R := 6 * (N : ℝ) / scaleHeight N a β
  have hR : 0 ≤ R := by unfold R; positivity
  have hf (w₀ : ℍ) : ((T.filter fun i => k i = w₀).card : ℝ) ≤ (6 * (2*R+1))^4 := by
    apply packing _ x hA hR
    · intro i hi j hj
      obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      have hc : ‖z i-z j‖ * N ≤ 2 := hcell i hi j hj
      rw [hz,hi',hj',sub_self,zero_add,norm_mul] at hc
      unfold R
      rw [div_mul_eq_mul_div,le_div_iff₀ hH]
      have h := mul_le_mul_of_nonneg_right hc hn.le
      have h' : ‖x i - x j‖ * (1+(N:ℝ)^2*‖β‖) ≤ 6*N := by
        linarith only [hx i hi j hj,h]
      rw [scaleHeight, mul_comm ‖a‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h' hA.le
    · intro i hi j hj he
      obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      apply K_spacing ha hb ha₀ hr _ (hinj.ne he)
      refine ⟨L.sub_mem (hL i hi) (hL j hj),?_⟩
      have heq : (x i-x j)*(a⁻¹*b) = w i-w j := by
        apply sub_eq_zero.mp
        rw [← hk,hi',hj',sub_self]
      rw [heq]
      exact hw i j
  have hc := Finset.card_le_mul_card_image (f := k) T ⌊(6 * (2*R+1))^4⌋₊
    (fun t _ => Nat.le_floor (hf t))
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_mul] at hc'
  apply hc'.trans
  apply le_trans (mul_le_mul (Nat.floor_le (show 0 ≤ (6 * (2*R+1))^4 by positivity))
    hkeys (by positivity) (by positivity))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold R
  field_simp
  linarith only [scaleHeight_le hsize herr]

end FiniteBorsuk.Hurwitz
