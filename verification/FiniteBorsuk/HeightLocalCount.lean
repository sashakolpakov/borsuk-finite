import FiniteBorsuk.HeightProof

/-! The local counting lemma of Section 7.3, after clearing the
denominators ρ_R = 1/(128 M² R⁷) and s = 1/invS i. -/
open PointCount SieveData Configuration Scales
noncomputable section
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

private theorem clear {m j i e : ℕ} (mod : m = j^32) (lo : 10 ≤ j)
    (up : j ≤ Selection.pow10 4730) (hi : i < 16)
    (h : LocalCount.Inputs ℝ m (j^i) (invS i) N₄₄ (128*m^2) e) :
    N₄₄^16 ≤ Selection.pow10 18 * (128*m^2)^2 * (j^i)^12 * (invS i)^17 * e := by
  subst m
  exact LocalCount.count_scale h lo up hi le_rfl

theorem local_count {C : List Vector9} (sub : C.Sublist Paper.A) {i : ℕ} (hi : i < 16)
    {o : Tags (J^i)} {x y : Space}
    (hx : x ∈ (empirical sub).good i o) (hy : y ∈ (empirical sub).good i o)
    (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0) :
    N₄₄^16 ≤ Selection.pow10 18 * (128*M^2)^2 * (J^i)^12 * (invS i)^17 *
      rectangle (Records.orth id) (nearby C i o x) (nearby C i o y) :=
  @clear M J i (rectangle (Records.orth id) (nearby C i o x) (nearby C i o y))
    modulus (Nat.le_trans (by decide : 10 ≤ 2^36) J_dyadic) J_upper hi
    (@local_inputs C sub i hi o x y hx hy hne ho)

end FiniteBorsuk.Height
