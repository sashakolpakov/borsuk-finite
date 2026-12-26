module

public import FiniteBorsuk.HurwitzCount

/-!
# A single translation count at all moduli

For each point on the masked cone, use the invertible coordinate
g = h(v,x) to choose a direction of norm derivative 2c. The translated
points retain g, and their norms record the translation parameter. This
gives an injection at composite and even moduli alike.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart

open scoped Quaternion Classical

private theorem shift_in_image {n : ℕ} (v : Fin 5 → ℍ[ZMod n])
    (b A : ℍ[ZMod n]) (t c : ℕ) :
    shift v b A ((t : ZMod n) * c) =
      scale (scale (scale v b) (t : ℍ[ZMod n])) ((c : ℍ[ZMod n]) * A) := by
  funext i
  simp only [scale, shift, Quaternion.coe_mul, Quaternion.coe_natCast, mul_assoc]
  rw [← mul_assoc A, ← (Nat.cast_commute t A).eq, mul_assoc,
    ← (Nat.cast_commute c A).eq]

/-- The bound is uniform in n and has no prime-power or parity conditions. -/
theorem global_count {n c : ℕ} [NeZero n] (hc : 0 < c)
    {v : Fin 5 → ℍ[ZMod n]} (hv : form v v = 0)
    {A e : ℍ[ZMod n]} (he : (A * e).re = 1)
    (S : Finset (Fin 5 → ℍ[ZMod n]))
    (hs : ∀ x ∈ S, ∀ z : Fin 5 → ℍ[ZMod n], x + scale z ((c : ℍ[ZMod n]) * A) ∈ S) :
    n * (S.filter (unitMask v)).card ≤ 2*c*S.card := by
  have hb : ∀ g : ℍ[ZMod n], ∃ b, IsUnit g → star g * b = e := by
    intro g
    by_cases hg : IsUnit g
    · obtain ⟨u,hu⟩ := hg.star
      refine ⟨↑u⁻¹ * e, fun _ => ?_⟩
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
    · exact ⟨0, fun h => (hg h).elim⟩
  choose b hb using hb
  let T := S.filter (unitMask v)
  let d := 2*c
  have hd : 0 < d := by unfold d; positivity
  let m := (n-1)/d + 1
  have hm : n ≤ d*m := by
    have : n-1 < d*m := Nat.lt_mul_div_succ (n-1) hd
    omega
  have ht (t : Fin m) : d*t.val < n := by
    have hl : t.val ≤ (n-1)/d := Nat.le_of_lt_succ t.isLt
    exact Nat.lt_of_le_pred (NeZero.pos n)
      ((Nat.mul_le_mul_left d hl).trans (Nat.mul_div_le _ _))
  let f (p : Fin m × ↥T) :=
    p.2.val + shift v (b (form v p.2.val)) A ((p.1.val : ZMod n) * c)
  have hf (p) : f p ∈ S := by
    rw [show f p = _ + shift v _ A _ from rfl, shift_in_image]
    exact hs _ (Finset.mem_filter.mp p.2.prop).1 _
  have hq (p) : q (f p) = ((d*p.1.val : ℕ) : ZMod n) := by
    have hx := (Finset.mem_filter.mp p.2.prop).2
    dsimp only [f]
    rw [shift_norm hv, hx.1, zero_add, mul_assoc A, hb _ hx.2, he]
    unfold d
    push_cast
    ring
  have hf' : Function.Injective (fun p => (⟨f p, hf p⟩ : ↥S)) := by
    rintro ⟨t,x⟩ ⟨s,y⟩ h
    have heq : f (t,x) = f (s,y) := congrArg Subtype.val h
    have hts := congrArg q heq
    rw [hq, hq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ht t),
      Nat.mod_eq_of_lt (ht s)] at hts
    have he : t = s := Fin.ext (Nat.eq_of_mul_eq_mul_left hd hts)
    subst s
    have hg := congrArg (form v) heq
    simp only [f, shift_invariant hv] at hg
    dsimp only [f] at heq
    rw [hg] at heq
    exact Prod.ext rfl (Subtype.ext (add_right_cancel heq))
  have hcard := Fintype.card_le_of_injective _ hf'
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hcard
  exact (Nat.mul_le_mul_right T.card hm).trans
    ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ hcard))

end FiniteBorsuk.Hurwitz.Chart
