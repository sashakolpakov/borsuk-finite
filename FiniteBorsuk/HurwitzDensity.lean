module

public import FiniteBorsuk.HurwitzCount
public import Mathlib.RingTheory.ZMod.LocalRing
public import Mathlib.Algebra.Group.Commute.Units

/-!
# Normalized odd-prime density on row cosets

Three translates along u suffice to arrange the unit condition. One more
translation along v reaches the null cone. Counting the choices gives a
direct proof of the full mask lower bound over any finite local ring of
odd residue characteristic.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Chart
open scoped Quaternion Classical
open Quaternion (normSq)

variable {R ι : Type*} [CommRing R] [Fintype ι]

lemma unit_of_normSq {g : ℍ[R]} (h : IsUnit (normSq g)) : IsUnit g := by
  have hc : Commute g (star g) := by
    rw [commute_iff_eq, Quaternion.self_mul_star, Quaternion.star_mul_self]
  apply (hc.isUnit_mul_iff.mp _).1
  rw [Quaternion.self_mul_star]
  exact h.map (algebraMap R ℍ[R])

lemma three_translates [IsLocalRing R] (h₂ : IsUnit (2 : R)) (g : ℍ[R]) :
    IsUnit g ∨ IsUnit (g+1) ∨ IsUnit (g-1) := by
  have he : normSq (g+1) + normSq (g-1) + (-(2 * normSq g)) = 2 := by
    simp [Quaternion.normSq_def']
    ring
  have hu' : IsUnit (normSq (g+1) + normSq (g-1) + (-(2 * normSq g))) := by
    rw [he]
    exact h₂
  have hu := IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu'
  rcases hu with h|h
  · exact Or.inr ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).imp
      unit_of_normSq unit_of_normSq)
  · exact Or.inl (unit_of_normSq (isUnit_of_mul_isUnit_right (by simpa using h :
      IsUnit (2 * normSq g))))

variable {u v : ι → ℍ[R]}

private lemma select_translation [IsLocalRing R] (h : Hyperbolic u v) (h₂ : IsUnit (2 : R))
    (x : ι → ℍ[R]) : ∃ i : Fin 3, IsUnit (form v (x + ![0,u,-u] i)) := by
  rcases three_translates h₂ (form v x) with h₀|h₁|hminus
  · exact ⟨0, by simpa using h₀⟩
  · exact ⟨1, by simpa [form_add_right,h.vu] using h₁⟩
  · refine ⟨2, ?_⟩
    change IsUnit (form v (x + -u))
    rw [← sub_eq_add_neg,form_sub_right,h.vu]
    exact hminus

/-- The denominator in the conditional density is at least 1/(3 |R|).
This uses the actual mask and an arbitrary scalar hyperbolic pair. -/
theorem mask_size [IsLocalRing R] [Fintype R] [Fintype ℍ[R]]
    (h : Hyperbolic u v) (h₂ : IsUnit (2 : R)) :
    Fintype.card (ι → ℍ[R]) ≤
      3 * Fintype.card R * (Finset.univ.filter (unitMask v)).card := by
  have hex (g : ℍ[R]) : ∃ b : ℍ[R], IsUnit g → IsUnit (2 * (star g * b).re) := by
    by_cases hg : IsUnit g
    · have ha : Primitive (1 : ℍ[R]) := Or.inl (by simp)
      obtain ⟨b,hb⟩ := unit_test ha hg h₂
      exact ⟨b,fun _ => by simpa using hb⟩
    · exact ⟨0,fun h => (hg h).elim⟩
  choose b hb using hex
  let f : Fin 3 × R × {y // unitMask v y} → (ι → ℍ[R]) :=
    fun ⟨i,t,y⟩ => y.val - shift v (b (form v y.val)) 1 t - ![0,u,-u] i
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨i,hi⟩ := select_translation h h₂ x
    let z := x + ![0,u,-u] i
    let g := form v z
    have hg : IsUnit g := hi
    obtain ⟨t,ht⟩ := (IsUnit.isUnit_iff_mulRight_bijective.mp (hb g hg)).2 (-q z)
    let y := z + shift v (b g) 1 t
    have he : form v y = g := shift_invariant h.vv z (b g) 1 t
    have hy : unitMask v y := by
      refine ⟨?_, he.symm ▸ hg⟩
      unfold y
      rw [shift_norm h.vv, one_mul]
      change q z + t * (2 * (star g * b g).re) = 0
      change t * (2 * (star g * b g).re) = -q z at ht
      rw [ht, add_neg_cancel]
    refine ⟨(i,t,⟨y,hy⟩),?_⟩
    change y - shift v (b (form v y)) 1 t - ![0,u,-u] i = x
    rw [he, show y - shift v (b g) 1 t = z by exact add_sub_cancel_right _ _]
    exact add_sub_cancel_right _ _
  have hh := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype,
    ← mul_assoc] at hh
  exact hh

/-- Uniform finite ambient space of Lipschitz vectors over R. -/
def ambient (ι R : Type*) [Fintype ι] [CommRing R] [Fintype R] : Finset (ι → ℍ[R]) := by
  letI : Fintype ℍ[R] := Fintype.ofEquiv _ (Quaternion.equivTuple R).symm
  exact Finset.univ

/-- Uniform probability conditioned on the mask assigns every coset at
most 3 p^h times its uniform ambient probability, written without division.
The proof applies over Z/p^j with the mask tested at full precision. -/
theorem density_bound {p j h : ℕ} [hp : Fact p.Prime] [NeZero j]
    (hp₂ : p ≠ 2) (hj : h ≤ j) {u v : ι → ℍ[ZMod (p^j)]}
    (hv : Hyperbolic u v) {A : ℍ[ZMod (p^j)]} (ha : Primitive A)
    (x₀ : ι → ℍ[ZMod (p^j)]) :
    let S := coset x₀ ((p^h : ℕ) : ZMod (p^j)) A
    let U := ambient ι (ZMod (p^j))
    (S.filter (unitMask v)).card * U.card ≤
      3 * p^h * S.card * (U.filter (unitMask v)).card := by
  let : Fintype ℍ[ZMod (p^j)] := Fintype.ofEquiv _ (Quaternion.equivTuple _).symm
  have hc : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr
    (fun hd => hp₂ ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd))
  have h₂ : IsUnit (2 : ZMod (p^j)) := by
    simpa only [Nat.cast_ofNat] using
      (ZMod.isUnit_iff_coprime 2 (p^j)).mpr (hc.symm.pow_right j)
  have hm := mask_size hv h₂
  rw [ZMod.card] at hm
  let U := ambient ι (ZMod (p^j))
  let S := coset x₀ ((p^h : ℕ) : ZMod (p^j)) A
  have hm' : U.card ≤ 3 * p^j * (U.filter (unitMask v)).card := by
    unfold U ambient
    rw [Finset.card_univ]
    exact hm
  have hs := coset_mask_count hp₂ hj hv.vv ha x₀
  have he : p^j = p^h * p^(j-h) := by rw [← pow_add, Nat.add_sub_of_le hj]
  calc
    _ ≤ (S.filter (unitMask v)).card * (3 * p^j * (U.filter (unitMask v)).card) :=
      Nat.mul_le_mul_left _ hm'
    _ = 3*p^h * (p^(j-h) * (S.filter (unitMask v)).card) *
          (U.filter (unitMask v)).card := by
      conv_lhs => arg 2; arg 1; arg 2; rw [he]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)

end FiniteBorsuk.Hurwitz.Chart
