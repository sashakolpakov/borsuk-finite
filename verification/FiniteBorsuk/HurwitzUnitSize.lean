module

public import FiniteBorsuk.HurwitzDensity
public import FiniteBorsuk.HurwitzImagMass

/-!
# A uniform lower bound for the quaternionic unit group

Over a commutative local ring every quaternion differs from a unit by
one of 0, 1 and -1. If two is a nonunit then the first two shifts suffice.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Chart.Local
open scoped Quaternion Classical
open Quaternion (normSq)

theorem unit_translate {R : Type*} [CommRing R] [IsLocalRing R] (g : ℍ[R]) :
    IsUnit g ∨ IsUnit (g+1) ∨ IsUnit (g-1) := by
  by_cases h : IsUnit (2 : R)
  · exact three_translates h g
  have e : normSq (g+1) + -normSq g + -(2*g.re) = 1 := by
    simp [Quaternion.normSq_def']
    ring
  have hu : IsUnit (normSq (g+1) + -normSq g + -(2*g.re)) := e.symm ▸ isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with hv | hv
  · rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hv with hw | hw
    · exact Or.inr (Or.inl (unit_of_normSq hw))
    · exact Or.inl (unit_of_normSq (by simpa using hw))
  · exact (h (isUnit_of_mul_isUnit_left (by simpa using hv : IsUnit (2*g.re)))).elim

theorem unit_card_local (R : Type*) [CommRing R] [IsLocalRing R]
    [Fintype R] [Fintype ℍ[R]ˣ] : (Fintype.card R)^4 ≤ 3 * Fintype.card ℍ[R]ˣ := by
  let : Fintype ℍ[R] := Fintype.ofEquiv _ (Quaternion.equivTuple R).symm
  let f (z : Fin 3 × ℍ[R]ˣ) : ℍ[R] := z.2.val - ![0,1,-1] z.1
  have hf : Function.Surjective f := by
    intro g
    rcases unit_translate g with h | h | h
    · exact ⟨(0,h.unit),sub_zero g⟩
    · exact ⟨(1,h.unit),add_sub_cancel_right g 1⟩
    · refine ⟨(2,h.unit),?_⟩
      change g - 1 - -1 = g
      rw [sub_neg_eq_add,sub_add_cancel]
  have hc := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_congr (Quaternion.equivTuple R),Fintype.card_fun,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_fin] at hc
  exact hc

attribute [local instance] residues

theorem unit_card_lower (p j : ℕ) [Fact p.Prime] (hj : 0 < j) :
    ((p^j : ℕ) : ℝ)^4 ≤ 3 * (Fintype.card ℍ[ZMod (p^j)]ˣ : ℝ) := by
  have : NeZero j := ⟨hj.ne'⟩
  have hc := unit_card_local (ZMod (p^j))
  rw [ZMod.card] at hc
  exact_mod_cast hc

end FiniteBorsuk.Hurwitz.Chart.Local
