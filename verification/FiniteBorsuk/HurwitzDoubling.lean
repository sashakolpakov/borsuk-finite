module

public import FiniteBorsuk.HurwitzLocal
public import Mathlib.Tactic.FinCases

/-!
# Fibres of doubling in five quaternion coordinates

At an odd prime, doubling is injective. At two a scalar in the kernel
is either zero or has representative exactly half the modulus. The
twenty scalar differences therefore give at most 2^20 possibilities.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Chart.Local

open scoped Quaternion Classical

private theorem half_modulus {n : ℕ} [NeZero n] {x : ZMod n}
    (h : x + x = 0) (hx : x ≠ 0) : 2 * x.val = n := by
  have hn : n ∣ 2 * x.val := by
    rw [← ZMod.natCast_eq_zero_iff, two_mul, Nat.cast_add, ZMod.natCast_zmod_val, h]
  have hp : x.val ≠ 0 := by
    intro he
    exact hx (by rw [← ZMod.natCast_zmod_val x, he, Nat.cast_zero])
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) hn (by have := x.val_lt; omega)

private theorem scalar_double_card {p j : ℕ} [hp : Fact p.Prime] :
    Fintype.card {x : ZMod (p^j) // x + x = 0} ≤ (if p = 2 then 2 else 1) := by
  split
  · rw [← Fintype.card_bool]
    apply Fintype.card_le_of_injective (fun x => decide (x.val = 0))
    intro x y he
    have he' : x.val = 0 ↔ y.val = 0 := by simpa using he
    by_cases hx : x.val = 0
    · exact Subtype.ext (hx.trans (he'.mp hx).symm)
    · have hx' := half_modulus x.prop hx
      have hy' := half_modulus y.prop (mt he'.mpr hx)
      exact Subtype.ext (ZMod.val_injective _ (by omega))
  · rename_i hp₂
    have hc : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr
      (fun hd => hp₂ ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd))
    have hu : IsUnit (2 : ZMod (p^j)) := by
      simpa only [Nat.cast_ofNat] using
        (ZMod.isUnit_iff_coprime 2 (p^j)).mpr (hc.symm.pow_right j)
    apply Fintype.card_le_one_iff.mpr
    intro x y
    apply Subtype.ext
    apply hu.mul_left_cancel
    rw [two_mul, two_mul, x.prop, y.prop]

private theorem tuple_double {R : Type*} [CommRing R] (x : ℍ[R])
    (hx : x + x = 0) (a : Fin 4) :
    Quaternion.equivTuple R x a + Quaternion.equivTuple R x a = 0 := by
  fin_cases a
  · exact congrArg (fun u : ℍ[R] => u.re) hx
  · exact congrArg (fun u : ℍ[R] => u.imI) hx
  · exact congrArg (fun u : ℍ[R] => u.imJ) hx
  · exact congrArg (fun u : ℍ[R] => u.imK) hx

/-- A bound independent of the precision, including at p = 2. -/
theorem double_card (p j : ℕ) [Fact p.Prime] (_hj : 0 < j) [Fintype ℍ[ZMod (p^j)]]
    (z : Fin 5 → ℍ[ZMod (p^j)]) :
    ((Finset.univ.filter (fun w : Fin 5 → ℍ[ZMod (p^j)] => w + w = z + z)).card : ℝ) ≤
      (if p = 2 then (2:ℝ)^20 else 1) := by
  let S := {w : Fin 5 → ℍ[ZMod (p^j)] // w + w = z + z}
  let T := {x : ZMod (p^j) // x + x = 0}
  have hz (w : S) (i : Fin 5) :
      (w.val i - z i) + (w.val i - z i) = 0 := by
    rw [sub_add_sub_comm, sub_eq_zero]
    exact congrFun w.prop i
  let f (w : S) (i : Fin 5) (a : Fin 4) : T :=
    ⟨Quaternion.equivTuple _ (w.val i - z i) a, tuple_double _ (hz w i) a⟩
  have hf : Function.Injective f := by
    intro w w' he
    refine Subtype.ext (funext fun i => (sub_left_inj (a := z i)).mp
      ((Quaternion.equivTuple _).injective (funext fun a => ?_)))
    exact congrArg Subtype.val (congrFun (congrFun he i) a)
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul] at h
  have h' := h.trans (Nat.pow_le_pow_left (scalar_double_card (p := p) (j := j)) _)
  rw [← Fintype.card_subtype]
  by_cases hp : p = 2
  · simp only [ite_eq_left hp] at h' ⊢
    exact_mod_cast h'
  · simp only [ite_eq_right hp, one_pow] at h' ⊢
    exact_mod_cast h'

end FiniteBorsuk.Hurwitz.Chart.Local
