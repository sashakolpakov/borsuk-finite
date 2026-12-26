module

public import Mathlib.Analysis.Quaternion

/-!
# Hurwitz denominators in the quaternionic transfer

The two orders below have concrete bases in the real quaternions. The Euclidean
algorithm uses a common *left* divisor, with coefficients on the right.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz
open scoped Quaternion RealInnerProductSpace
open Quaternion (normSq)

/-- The Lipschitz lattice used for the input variables. -/
def L : Subring ℍ where
  carrier := {x | ∃ a b c d : ℤ, x = ⟨a,b,c,d⟩}
  zero_mem' := ⟨0,0,0,0,by ext <;> simp⟩
  one_mem' := ⟨1,0,0,0,by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
    exact ⟨a+e,b+f,c+g,d+h,by ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a,b,c,d,rfl⟩
    exact ⟨-a,-b,-c,-d,by ext <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
    exact ⟨a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f,
      a*h+b*g-c*f+d*e, by ext <;> simp <;> ring⟩

/-- Coordinates on the basis 1, i, j, (1+i+j+k)/2. -/
def orderElt (a b c d : ℤ) : ℍ :=
  ⟨a + (d : ℝ)/2,b + (d : ℝ)/2,c + (d : ℝ)/2,(d : ℝ)/2⟩

/-- The Hurwitz order used for approximation. -/
def O : Subring ℍ where
  carrier := {x | ∃ a b c d, x = orderElt a b c d}
  zero_mem' := ⟨0,0,0,0,by ext <;> simp [orderElt]⟩
  one_mem' := ⟨1,0,0,0,by ext <;> simp [orderElt]⟩
  add_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
    exact ⟨a+e,b+f,c+g,d+h,by ext <;> simp [orderElt] <;> ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,c,d,rfl⟩
    exact ⟨-a,-b,-c,-d,by ext <;> simp [orderElt] <;> ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
    exact ⟨a*e-b*f-c*g-b*g+c*f-b*h-d*g-d*h, a*f+b*e-b*g+c*f+d*f+c*h-d*g,
      a*g+c*e-b*g+c*f-b*h+c*h+d*f, 2*b*g-2*c*f+a*h+b*h+d*g-c*h-d*f+d*e+d*h,
      by ext <;> simp [orderElt] <;> ring⟩

lemma L_le_O : L ≤ O := by
  rintro _ ⟨a,b,c,d,rfl⟩
  exact ⟨a-d,b-d,c-d,2*d,by ext <;> simp [orderElt]⟩

lemma double_mem_L {x : ℍ} (hx : x ∈ O) : 2 * x ∈ L := by
  rcases hx with ⟨a,b,c,d,rfl⟩
  rw [two_mul]
  exact ⟨2*a+d,2*b+d,2*c+d,d,by ext <;> simp [orderElt] <;> ring⟩

lemma star_mem {x : ℍ} (hx : x ∈ O) : star x ∈ O := by
  rcases hx with ⟨a,b,c,d,rfl⟩
  exact ⟨a+d,-b,-c,-d,by ext <;> simp [orderElt] <;> ring⟩

lemma trace_int {x : ℍ} (hx : x ∈ O) : ∃ k : ℤ, 2 * x.re = k := by
  rcases hx with ⟨a,b,c,d,rfl⟩
  exact ⟨2*a+d,by simp [orderElt]; ring⟩

lemma normSq_int {x : ℍ} (hx : x ∈ O) : ∃ k : ℤ, normSq x = k := by
  rcases hx with ⟨a,b,c,d,rfl⟩
  exact ⟨a^2+b^2+c^2+d^2+(a+b+c)*d, by simp [orderElt, Quaternion.normSq_def']; ring⟩

lemma normSq_nat {x : ℍ} (hx : x ∈ O) : ∃ k : ℕ, normSq x = k := by
  obtain ⟨k,h⟩ := normSq_int hx
  have hk : (0 : ℝ) ≤ k := h ▸ Quaternion.normSq_nonneg (a := x)
  exact ⟨k.toNat,by rw [h, ← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast hk)]⟩

lemma norm_ge_one {x : ℍ} (hx : x ∈ O) (hx0 : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨k,h⟩ := normSq_nat hx
  have hk : k ≠ 0 := by
    intro hk
    exact (Quaternion.normSq_ne_zero.mpr hx0) (by simp [h, hk])
  have hs : 1 ≤ normSq x := by rw [h]; exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
  rw [Quaternion.normSq_eq_norm_mul_self] at hs
  nlinarith [norm_nonneg x]

private lemma round_bound (x : ℝ) :
    ∃ a : ℤ, (x-a)^2 ≤ 1/4 ∧ ((x-a)^2 = 1/4 → x = (a : ℝ) - 1/2) := by
  let a := ⌊x+1/2⌋
  have h₁ : -1/2 ≤ x-a := by unfold a; linarith [Int.floor_le (x+1/2)]
  have h₂ : x-a < 1/2 := by unfold a; linarith [Int.lt_floor_add_one (x+1/2)]
  refine ⟨a, ?_, fun h => ?_⟩
  · nlinarith
  · by_contra h'
    have h₃ : -1/2 < x-a := lt_of_le_of_ne h₁ (by intro he; apply h'; linarith)
    nlinarith

/-- Rounding gives distance at most 1. In the corner case the point itself
is in the other coset of the Hurwitz order. -/
theorem exists_near (x : ℍ) : ∃ y ∈ O, ‖x-y‖ < 1 := by
  obtain ⟨a, ha, ha'⟩ := round_bound x.re
  obtain ⟨b, hb, hb'⟩ := round_bound x.imI
  obtain ⟨c, hc, hc'⟩ := round_bound x.imJ
  obtain ⟨d, hd, hd'⟩ := round_bound x.imK
  let y : ℍ := ⟨a,b,c,d⟩
  by_cases h : ‖x-y‖ < 1
  · exact ⟨y, L_le_O ⟨a,b,c,d,rfl⟩, h⟩
  have hs : 1 ≤ normSq (x-y) := by
    rw [Quaternion.normSq_eq_norm_mul_self]
    nlinarith
  simp only [y, Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub] at hs
  have he : x = orderElt (a-d) (b-d) (c-d) (2*d-1) := by
    ext <;> simp [orderElt, ha' (by linarith), hb' (by linarith),
      hc' (by linarith), hd' (by linarith)] <;> ring
  exact ⟨x, ⟨_,_,_,_,he⟩, by simp⟩

theorem exists_remainder (x : ℍ) {d : ℍ} (hd : d ≠ 0) :
    ∃ c ∈ O, ‖x - d*c‖ < ‖d‖ := by
  obtain ⟨c,hc,he⟩ := exists_near (d⁻¹*x)
  have h := mul_lt_mul_of_pos_left he (norm_pos_iff.mpr hd)
  rw [← norm_mul, mul_sub, mul_inv_cancel_left₀ hd, mul_one] at h
  exact ⟨c,hc,h⟩

/-- A right Bézout relation, in the ambient division ring. -/
def Reduced (a b : ℍ) : Prop := ∃ u ∈ O, ∃ v ∈ O, a*u+b*v = 1

/-- Euclidean reduction of a pair by a common left factor. -/
theorem reduce_pair {a b : ℍ} (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0) :
    ∃ d ∈ O, d ≠ 0 ∧ ∃ A ∈ O, ∃ B ∈ O, A ≠ 0 ∧
      a = d*A ∧ b = d*B ∧ Reduced A B := by
  classical
  let P (n : ℕ) := ∃ u ∈ O, ∃ v ∈ O, a*u+b*v ≠ 0 ∧ normSq (a*u+b*v) = n
  have hex : ∃ n, P n := by
    obtain ⟨n,hn⟩ := normSq_nat ha
    exact ⟨n,1,O.one_mem,0,O.zero_mem,by simpa using ha₀,by simpa using hn⟩
  obtain ⟨u,hu,v,hv,hd₀,he⟩ := Nat.find_spec hex
  let d := a*u+b*v
  have hd : d ∈ O := O.add_mem (O.mul_mem ha hu) (O.mul_mem hb hv)
  have dvd (w z : ℍ) (hw : w ∈ O) (hz : z ∈ O) :
      ∃ c ∈ O, a*w+b*z = d*c := by
    obtain ⟨c,hc,hlt⟩ := exists_remainder (a*w+b*z) hd₀
    refine ⟨c,hc,?_⟩
    have hr : a*w+b*z-d*c = a*(w-u*c)+b*(z-v*c) := by
      simp only [d, mul_sub, add_mul, mul_assoc]
      abel
    by_contra hne
    have hm : a*w+b*z-d*c ∈ O :=
      O.sub_mem (O.add_mem (O.mul_mem ha hw) (O.mul_mem hb hz)) (O.mul_mem hd hc)
    obtain ⟨n,hn⟩ := normSq_nat hm
    have hp : P n := ⟨w-u*c,O.sub_mem hw (O.mul_mem hu hc),z-v*c,
      O.sub_mem hz (O.mul_mem hv hc),hr ▸ sub_ne_zero.mpr hne,hr ▸ hn⟩
    have hmin : (Nat.find hex : ℝ) ≤ n := by exact_mod_cast Nat.find_min' hex hp
    rw [← he, ← hn, Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_eq_norm_mul_self] at hmin
    change ‖d‖ * ‖d‖ ≤ ‖a*w+b*z-d*c‖ * ‖a*w+b*z-d*c‖ at hmin
    exact (mul_self_lt_mul_self (norm_nonneg _) hlt).not_ge hmin
  obtain ⟨A,hA,ha'⟩ := dvd 1 0 O.one_mem O.zero_mem
  obtain ⟨B,hB,hb'⟩ := dvd 0 1 O.zero_mem O.one_mem
  simp only [mul_one, mul_zero, zero_add, add_zero] at ha' hb'
  refine ⟨d,hd,hd₀,A,hA,B,hB,?_,ha',hb',u,hu,v,hv,?_⟩
  · intro h
    exact ha₀ (by simp [ha', h])
  · apply mul_left_cancel₀ hd₀
    rw [mul_add, ← mul_assoc, ← mul_assoc d B, ← ha', ← hb', mul_one]

/-- Characterize all integral left denominators of the given fraction.
The direction of multiplication in the conclusion matters. -/
theorem denominator_iff {a b x : ℍ} (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    (h : Reduced a b) :
    x ∈ O ∧ x * (a⁻¹*b) ∈ O ↔ ∃ d ∈ O, x = d*a := by
  constructor
  · rintro ⟨hx,hx'⟩
    obtain ⟨u,hu,v,hv,he⟩ := h
    refine ⟨x*a⁻¹,?_,(inv_mul_cancel_right₀ ha₀ x).symm⟩
    have eq : x*a⁻¹ = x*u + x*(a⁻¹*b)*v := by
      calc
        _ = x*a⁻¹*(a*u+b*v) := by rw [he,mul_one]
        _ = _ := by rw [mul_add, ← mul_assoc, inv_mul_cancel_right₀ ha₀]; simp [mul_assoc]
    rw [eq]
    exact O.add_mem (O.mul_mem hx hu) (O.mul_mem hx' hv)
  · rintro ⟨d,hd,rfl⟩
    rw [mul_assoc, mul_inv_cancel_left₀ ha₀]
    exact ⟨O.mul_mem hd ha, O.mul_mem hd hb⟩

theorem denominator_min {a b x : ℍ} (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    (h : Reduced a b) (hx : x ∈ O) (hx₀ : x ≠ 0) (hy : x * (a⁻¹*b) ∈ O) :
    ‖a‖ ≤ ‖x‖ := by
  obtain ⟨d,hd,rfl⟩ := (denominator_iff ha hb ha₀ h).mp ⟨hx,hy⟩
  have hd₀ : d ≠ 0 := fun h0 => hx₀ (by simp [h0])
  rw [norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (norm_ge_one hd hd₀)

theorem denominator_translate {x y : ℍ} (hx : x ∈ O) (hy : y ∈ L) (α : ℍ) :
    x * (α-y) ∈ O ↔ x * α ∈ O := by
  rw [mul_sub]
  have hm := O.mul_mem hx (L_le_O hy)
  exact ⟨fun h => by simpa using O.add_mem h hm, fun h => O.sub_mem h hm⟩

/-- The period lattice for the rows of the Lipschitz residue kernel. -/
def K (α : ℍ) : AddSubgroup ℍ where
  carrier := {x | x ∈ L ∧ x * α ∈ L}
  zero_mem' := ⟨L.zero_mem, by rw [zero_mul]; exact L.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨L.add_mem hx hy, by rw [add_mul]; exact L.add_mem hx' hy'⟩
  neg_mem' := by
    rintro x ⟨hx,hx'⟩
    exact ⟨L.neg_mem hx, by rw [neg_mul]; exact L.neg_mem hx'⟩

lemma K_lower {a b x : ℍ} (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    (hx : x ∈ L) : 2*x*a ∈ K (a⁻¹*b) := by
  rw [mul_assoc]
  refine ⟨double_mem_L (O.mul_mem (L_le_O hx) ha), ?_⟩
  rw [mul_assoc, mul_assoc, mul_inv_cancel_left₀ ha₀]
  exact double_mem_L (O.mul_mem (L_le_O hx) hb)

lemma K_upper {a b x : ℍ} (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    (h : Reduced a b) (hx : x ∈ K (a⁻¹*b)) :
    ∃ d ∈ O, x = d*a :=
  (denominator_iff ha hb ha₀ h).mp ⟨L_le_O hx.1, L_le_O hx.2⟩

lemma K_spacing {a b x y : ℍ} (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    (h : Reduced a b) (hx : x-y ∈ K (a⁻¹*b)) (hne : x ≠ y) :
    ‖a‖ ≤ ‖x-y‖ :=
  denominator_min ha hb ha₀ h (L_le_O hx.1) (sub_ne_zero.mpr hne) (L_le_O hx.2)

/-- Reorder only the conjugated factors in the phase. -/
lemma phase (θ x y : ℍ) : ⟪θ, star x * y⟫ = ⟪x * θ, y⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, star_star, ← mul_assoc,
    mul_assoc x]
  simp only [Quaternion.re_mul]
  ring

/-- Exact norm expansion that underlies separation in frequency space. -/
theorem residual_identity {a : ℍ} (ha₀ : a ≠ 0) (b x y : ℍ) :
    normSq a * normSq (x * (a⁻¹*b) - y) =
      normSq x * normSq b + normSq a * normSq y -
        2 * (x * (star a * b) * star y).re := by
  have h : normSq a ≠ 0 := Quaternion.normSq_ne_zero.mpr ha₀
  have hcross : normSq a * (x * (a⁻¹*b) * star y).re =
      (x * (star a * b) * star y).re := by
    rw [Quaternion.inv_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      Quaternion.re_smul, smul_eq_mul, mul_inv_cancel_left₀ h]
  rw [sub_eq_add_neg, Quaternion.normSq_add, Quaternion.normSq_neg, star_neg,
    mul_neg, Quaternion.re_neg, map_mul, map_mul, Quaternion.normSq_inv,
    ← hcross]
  field_simp
  ring

lemma residual_integral {a b x y : ℍ} (ha : a ∈ O) (hb : b ∈ O)
    (ha₀ : a ≠ 0) (hx : x ∈ O) (hy : y ∈ O) :
    ∃ k : ℤ, normSq a * normSq (x * (a⁻¹*b) - y) = k := by
  obtain ⟨A,hA⟩ := normSq_int ha
  obtain ⟨B,hB⟩ := normSq_int hb
  obtain ⟨X,hX⟩ := normSq_int hx
  obtain ⟨Y,hY⟩ := normSq_int hy
  obtain ⟨Z,hZ⟩ := trace_int (O.mul_mem (O.mul_mem hx (O.mul_mem (star_mem ha) hb))
    (star_mem hy))
  refine ⟨X*B+A*Y-Z, ?_⟩
  rw [residual_identity ha₀, hA, hB, hX, hY, hZ]
  push_cast
  rfl

/-- Nonzero error after arbitrary lattice translation is at least 1/H.
Reduction of the fraction is unnecessary for this direction. -/
theorem residual_spacing {a b x y : ℍ} (ha : a ∈ O) (hb : b ∈ O)
    (ha₀ : a ≠ 0) (hx : x ∈ O) (hy : y ∈ O) (hne : x * (a⁻¹*b) ≠ y) :
    1 / ‖a‖ ≤ ‖x * (a⁻¹*b) - y‖ := by
  obtain ⟨k,hk⟩ := residual_integral ha hb ha₀ hx hy
  have h₁ := norm_pos_iff.mpr ha₀
  have h₂ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self] at hk
  have hp : (0 : ℝ) < k := by rw [← hk]; positivity
  have hp' : (0 : ℤ) < k := by exact_mod_cast hp
  have hg : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  rw [← hk] at hg
  rw [div_le_iff₀ h₁]
  have he : 1 ≤ (‖x * (a⁻¹*b) - y‖ * ‖a‖)^2 := by
    convert hg using 1
    ring
  nlinarith [mul_pos h₂ h₁]

end FiniteBorsuk.Hurwitz
