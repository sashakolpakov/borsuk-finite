import FiniteBorsuk.HeightArcReplace
import FiniteBorsuk.HeightCenteredMass
import PointCount.LocalCount

/-!
Section 7.3 in the units of PointCount.LocalCount.Estimates.
All divisions below are real. To keep the enormous decimal parameters
symbolic we first cancel the factors at arbitrary positive scales.
-/
noncomputable section
open PointCount Selection SieveData Scales
namespace FiniteBorsuk.HeightArc
open Height Height.Centered

def divisor (i : ℕ) : ℝ := ((J:ℝ)^i)^2 * (s i:ℝ)^17

theorem divisor_pos (i : ℕ) : 0 < divisor i :=
  mul_pos (pow_pos (pow_pos (Nat.cast_pos.mpr Paper.J_pos) _) _) (pow_pos (s_pos i) _)

private theorem ten_pos (k : ℕ) : 0 < pow10 k :=
  Nat.pow_pos (by decide : 0 < 10)

private theorem root_pos : 0 < LocalCount.rootT := ten_pos 340000

private theorem minor_units {W T m R a : ℕ} (hW : 0 < W) (hw : W^2 = T)
    (hm : 0 < m) (hR : 0 < R) (ha : 0 < a) :
    ((W^5:ℕ):ℝ) *
      (minorCost (a:ℝ)⁻¹ (1/(128*(m:ℝ)^2*(R:ℝ)^7)) T /
        ((R:ℝ)^2*((a:ℝ)⁻¹)^17)) ≤ (LocalCount.minorCost m R a:ℝ) := by
  subst T
  unfold minorCost budget LocalCount.minorCost pow10
  push_cast
  rw [Real.sqrt_sq (Nat.cast_nonneg W)]
  apply le_of_eq
  field_simp
  norm_num

private theorem grid_units {W T m R a N : ℕ} (hw : W^2 = T)
    (hR : 0 < R) (ha : 0 < a) (hn : 0 < (N:ℝ)) :
    ((N^2:ℕ):ℝ) *
      (replacementCost (a:ℝ)⁻¹ N m T / ((R:ℝ)^2*((a:ℝ)⁻¹)^17)) ≤
        ((6000*a^5*m^2*W^8:ℕ):ℝ) := by
  subst T
  unfold replacementCost
  push_cast
  have h : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from hR)
  have h' : (1:ℝ) ≤ (R:ℝ)^2 := one_le_pow₀ h
  calc
    _ = 6000*(a:ℝ)^5*(m:ℝ)^2*(W:ℝ)^8 / (R:ℝ)^2 := by field_simp
    _ ≤ _ := div_le_self (by positivity) h'

private theorem tail_units {W T R a : ℕ} (hW : 0 < W) (hw : W^2 = T)
    (hR : 0 < R) (ha : 0 < a) :
    ((W^3:ℕ):ℝ) *
      (extensionCost (a:ℝ)⁻¹ R T / ((R:ℝ)^2*((a:ℝ)⁻¹)^17)) ≤
        (LocalCount.tailCost R : ℝ) := by
  subst T
  unfold extensionCost LocalCount.tailCost
  push_cast
  rw [Real.sqrt_sq (Nat.cast_nonneg W)]
  apply le_of_eq
  field_simp

private theorem count_units {m R a N : ℕ} (hm : 0 < m) (hR : 0 < R)
    (ha : 0 < a) (hn : 0 < (N:ℝ)) (E : ℕ) :
    ((N^16:ℕ):ℝ) *
      (((E:ℝ)/((1/(128*(m:ℝ)^2*(R:ℝ)^7))^2*(N:ℝ)^16)) /
        ((R:ℝ)^2*((a:ℝ)⁻¹)^17)) ≤ (((128*m^2)^2*R^12*a^17*E:ℕ):ℝ) := by
  push_cast
  apply le_of_eq
  field_simp

theorem normalized_minor (i : ℕ) :
    ((LocalCount.rootT^5:ℕ):ℝ) * (minorCost (s i) (rho i) T₄₄ / divisor i)
      ≤ (LocalCount.minorCost M (J^i) (invS i):ℝ) := by
  unfold divisor rho
  rw [← Nat.cast_pow J i]
  exact minor_units root_pos LocalCount.square_rootT Paper.prefix_modulus_pos
    (Nat.pow_pos Paper.J_pos) (invS_pos i)

theorem normalized_grid (i : ℕ) :
    ((N₄₄^2:ℕ):ℝ) * (replacementCost (s i) N₄₄ M T₄₄ / divisor i)
      ≤ (LocalCount.gridCost M (invS i):ℝ) := by
  unfold divisor
  rw [← Nat.cast_pow J i]
  exact grid_units LocalCount.square_rootT (Nat.pow_pos Paper.J_pos) (invS_pos i)
    real_height_pos

theorem normalized_tail (i : ℕ) :
    ((LocalCount.rootT^3:ℕ):ℝ) * (extensionCost (s i) ((J:ℝ)^i) T₄₄ / divisor i)
      ≤ (LocalCount.tailCost (J^i):ℝ) := by
  unfold divisor
  rw [← Nat.cast_pow J i]
  exact tail_units root_pos LocalCount.square_rootT (Nat.pow_pos Paper.J_pos) (invS_pos i)

theorem normalized_count (i E : ℕ) :
    ((N₄₄^16:ℕ):ℝ) * (((E:ℝ) / (rho i^2*(N₄₄:ℝ)^16)) / divisor i)
      ≤ (((128*M^2)^2*(J^i)^12*(invS i)^17*E:ℕ):ℝ) := by
  unfold divisor rho
  rw [← Nat.cast_pow J i]
  exact count_units Paper.prefix_modulus_pos (Nat.pow_pos Paper.J_pos) (invS_pos i)
    real_height_pos E

end FiniteBorsuk.HeightArc
