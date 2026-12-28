module

public import FiniteBorsuk.HurwitzMask
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A translation proof of the odd-prime quotient density estimate

Condition on the invertible value g = h(v,x). Translation along v b A
keeps this value unchanged and the norm becomes an affine polynomial
of the translation parameter. This also works when h = 0.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart
open scoped Quaternion Classical

variable {R ι : Type*} [CommRing R] [Fintype ι]

def Primitive (A : ℍ[R]) : Prop :=
  IsUnit A.re ∨ IsUnit A.imI ∨ IsUnit A.imJ ∨ IsUnit A.imK

lemma unit_test {A g : ℍ[R]} (ha : Primitive A) (hg : IsUnit g) (h₂ : IsUnit (2 : R)) :
    ∃ b : ℍ[R], IsUnit (2 * (A * star g * b).re) := by
  have hex : ∃ e : ℍ[R], IsUnit (A * e).re := by
    rcases ha with hr|hi|hj|hk
    · exact ⟨1,by simpa using hr⟩
    · exact ⟨⟨0,-1,0,0⟩,by simpa using hi⟩
    · exact ⟨⟨0,0,-1,0⟩,by simpa using hj⟩
    · exact ⟨⟨0,0,0,-1⟩,by simpa using hk⟩
  obtain ⟨e,he⟩ := hex
  obtain ⟨w,hw⟩ := hg.star
  refine ⟨↑w⁻¹ * e, h₂.mul ?_⟩
  rw [← hw, mul_assoc, ← mul_assoc (↑w : ℍ[R]), Units.mul_inv, one_mul]
  exact he

variable {v x : ι → ℍ[R]}

/-- The scalar t may already contain the p^h factor. -/
def shift (v : ι → ℍ[R]) (b A : ℍ[R]) (t : R) : ι → ℍ[R] :=
  scale (scale (scale v b) A) ↑t

lemma shift_invariant (hv : form v v = 0)
    (x : ι → ℍ[R]) (b A : ℍ[R]) (t : R) :
    form v (x + shift v b A t) = form v x := by
  simp only [shift, form_add_right, form_scale_right, hv, zero_mul, add_zero]

lemma shift_norm (hv : form v v = 0)
    (x : ι → ℍ[R]) (b A : ℍ[R]) (t : R) :
    q (x + shift v b A t) =
      q x + t * (2 * (A * star (form v x) * b).re) := by
  have hn : q (scale (scale v b) A) = 0 := by
    apply Quaternion.coe_injective
    rw [← form_self]
    simp only [form_scale_left, form_scale_right, hv, mul_zero, zero_mul, Quaternion.coe_zero]
  rw [shift, norm_polynomial, hn, form_scale_right, form_scale_right,
    re_comm, ← mul_assoc A, ← form_symm v x]
  ring

private lemma count_by_shifts {α : Type*} (S : Finset α) (m : ℕ) (f : ℕ → α → α)
    (P : α → Prop) [DecidablePred P]
    (hf : ∀ t, Function.Injective (f t)) (hs : ∀ t, ∀ x ∈ S, f t x ∈ S)
    (hone : ∀ x ∈ S, ∀ i < m, ∀ j < m, P (f i x) → P (f j x) → i = j) :
    m * (S.filter P).card ≤ S.card := by
  have ht (t : ℕ) : S.image (f t) = S := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr (hs t)
    · exact (Finset.card_image_of_injective S (hf t)).symm.le
  have he (t : ℕ) : (S.filter P).card = ∑ x ∈ S, if P (f t x) then 1 else 0 := by
    rw [Finset.card_filter, ← ht t, Finset.sum_image (hf t).injOn]
    rw [ht]
  calc
    m * (S.filter P).card =
        ∑ t ∈ Finset.range m, ∑ x ∈ S, if P (f t x) then 1 else 0 := by
      simp_rw [← he]
      simp
    _ ≤ ∑ _x ∈ S, 1 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x hx
      rw [← Finset.card_filter (fun t => P (f t x)), Finset.card_le_one]
      intro i hi j hj
      obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      exact hone x hx i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hi' hj'
    _ = _ := by simp

def unitMask (v x : ι → ℍ[R]) : Prop := q x = 0 ∧ IsUnit (form v x)

/-- Bound on a full coset, with the unit condition incorporated.
The stability assumption is automatic for any coset of the image of
B ↦ s B A. The translation can depend on g because g stays fixed. -/
theorem mask_count (hv : form v v = 0) {A : ℍ[R]} (ha : Primitive A)
    (h₂ : IsUnit (2 : R)) (S : Finset (ι → ℍ[R])) (s : R) (m : ℕ)
    (hs : ∀ x ∈ S, ∀ b : ℍ[R], ∀ t : R, x + shift v b A (s*t) ∈ S)
    (hinj : ∀ i < m, ∀ j < m, s*(i : ℕ) = s*(j : ℕ) → i = j) :
    m * (S.filter (unitMask v)).card ≤ S.card := by
  have hex (g : ℍ[R]) : ∃ b : ℍ[R], IsUnit g → IsUnit (2 * (A * star g * b).re) := by
    by_cases hg : IsUnit g
    · obtain ⟨b,hb⟩ := unit_test ha hg h₂
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun h => (hg h).elim⟩
  choose b hb using hex
  let f (t : ℕ) (x : ι → ℍ[R]) := x + shift v (b (form v x)) A (s*t)
  refine count_by_shifts S m f (unitMask v) ?_ (fun _ x hx => hs x hx _ _) ?_
  · intro t x y he
    have hh := congrArg (form v) he
    simp only [f, shift_invariant hv] at hh
    unfold f at he
    rw [hh] at he
    exact add_right_cancel he
  · intro x _ i hi j hj h₁ h₂'
    simp only [unitMask, f, shift_norm hv, shift_invariant hv] at h₁ h₂'
    exact hinj i hi j hj ((hb _ h₁.2).mul_right_cancel
      (add_left_cancel (h₁.1.trans h₂'.1.symm)))

/-- The exact factor p^(j-h), valid also at h = 0. -/
theorem mask_count_zmod {p j h : ℕ} (hp : 0 < p) (hj : h ≤ j)
    (h₂ : IsUnit (2 : ZMod (p^j))) {v : ι → ℍ[ZMod (p^j)]} (hv : form v v = 0)
    {A : ℍ[ZMod (p^j)]} (ha : Primitive A) (S : Finset (ι → ℍ[ZMod (p^j)]))
    (hs : ∀ x ∈ S, ∀ b : ℍ[ZMod (p^j)], ∀ t : ZMod (p^j),
      x + shift v b A ((p^h : ℕ)*t) ∈ S) :
    p^(j-h) * (S.filter (unitMask v)).card ≤ S.card := by
  refine mask_count hv ha h₂ S _ (p^(j-h)) hs ?_
  intro i hi k hk he
  have he' : p^h * p^(j-h) = p^j := by rw [← pow_add, Nat.add_sub_of_le hj]
  have hpos : 0 < p^h := pow_pos hp _
  have hi' := (Nat.mul_lt_mul_of_pos_left hi hpos).trans_eq he'
  have hk' := (Nat.mul_lt_mul_of_pos_left hk hpos).trans_eq he'
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hk'] at he
  exact Nat.eq_of_mul_eq_mul_left hpos he

/-- Full coset x₀ + s ℍ[R]^ι A, with duplicates removed. -/
def coset [Fintype R] (x₀ : ι → ℍ[R]) (s : R) (A : ℍ[R]) : Finset (ι → ℍ[R]) := by
  letI : Fintype ℍ[R] := Fintype.ofEquiv _ (Quaternion.equivTuple R).symm
  exact Finset.univ.image (fun B => x₀ + scale (scale B A) ↑s)

lemma coset_shift [Fintype R] (x₀ : ι → ℍ[R]) (s : R) (A : ℍ[R])
    {x : ι → ℍ[R]} (hx : x ∈ coset x₀ s A) (v : ι → ℍ[R]) (b : ℍ[R]) (t : R) :
    x + shift v b A (s*t) ∈ coset x₀ s A := by
  let : Fintype ℍ[R] := Fintype.ofEquiv _ (Quaternion.equivTuple R).symm
  unfold coset at hx ⊢
  obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨B + scale (scale v b) ↑t, Finset.mem_univ _, ?_⟩
  funext i
  simp only [Pi.add_apply, scale, shift, add_mul, add_assoc]
  rw [show s*t = t*s by ring, Quaternion.coe_mul, ← mul_assoc,
    mul_assoc _ (t : ℍ[R]) A, Quaternion.coe_commutes t A]
  simp only [mul_assoc]

/-- Every odd-prime coset in the row-side projection satisfies the desired
mask estimate with constant one, including when p does not divide c. -/
theorem coset_mask_count {p j h : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2) (hj : h ≤ j)
    {v : ι → ℍ[ZMod (p^j)]} (hv : form v v = 0)
    {A : ℍ[ZMod (p^j)]} (ha : Primitive A) (x₀ : ι → ℍ[ZMod (p^j)]) :
    let S := coset x₀ ((p^h : ℕ) : ZMod (p^j)) A
    p^(j-h) * (S.filter (unitMask v)).card ≤ S.card := by
  have hc : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr
    (fun hd => hp₂ ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd))
  have h₂ : IsUnit (2 : ZMod (p^j)) := by
    simpa only [Nat.cast_ofNat] using
      (ZMod.isUnit_iff_coprime 2 (p^j)).mpr (hc.symm.pow_right j)
  exact mask_count_zmod hp.out.pos hj h₂ hv ha _ (fun _ hx => coset_shift _ _ _ hx v)

end FiniteBorsuk.Hurwitz.Chart
