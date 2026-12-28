import PointCount.Selection
import PointCount.Truncation

/-!
Integer reciprocal scales for the sixteen nested grids. The two indices
are the spatial resolution 1/rᵢ and averaging resolution 1/sᵢ. The proof
keeps the large decimal powers symbolic.
-/

namespace PointCount.Scales
open Selection

def invR : Nat → Nat
  | 0 => pow10 5
  | i+1 => pow10 15 * (pow10 4 * 3^i * invR i)^2

def invS (i : Nat) : Nat := pow10 4 * 3^i * invR i

theorem invR_succ (i : Nat) : invR (i+1) = pow10 15 * (invS i)^2 := by
  rfl

theorem invS_succ (i : Nat) :
    invS (i+1) = pow10 19 * 3^(i+1) * (invS i)^2 := by
  rw [invS, invR_succ]
  have h : pow10 19 = pow10 4 * pow10 15 := Nat.pow_add 10 4 15
  rw [h]
  ac_rfl

private theorem ten_pos (k : Nat) : 0 < pow10 k := Nat.pow_pos (by decide)

theorem invR_pos (i : Nat) : 0 < invR i := by
  induction i with
  | zero => exact ten_pos 5
  | succ i ih =>
    rw [invR]
    exact Nat.mul_pos (ten_pos _) (Nat.pow_pos
      (Nat.mul_pos (Nat.mul_pos (ten_pos _) (Nat.pow_pos (by decide))) ih))

theorem invS_pos (i : Nat) : 0 < invS i :=
  Nat.mul_pos (Nat.mul_pos (ten_pos _) (Nat.pow_pos (by decide))) (invR_pos i)

/-- Each old grid interval splits into this many equal intervals. -/
def refinement (i : Nat) : Nat := pow10 15 * (invS i * (pow10 4 * 3^i))

theorem grid_step (i : Nat) : invR (i+1) = invR i * refinement i := by
  rw [invR_succ, Nat.pow_two, refinement]
  unfold invS
  ac_rfl

theorem grid_nested (i : Nat) : invR i ∣ invR (i+1) :=
  ⟨refinement i, grid_step i⟩

/-- The arithmetic prefix also refines the preceding one. Even the larger
modulus R²J used for the inner product divides M = J³². -/
theorem prefix_nested (J : Nat) {i : Nat} (hi : i < 16) :
    J^i ∣ J^(i+1) ∧ J^(i+1) ∣ J^32 ∧ (J^i)^2 * J ∣ J^32 := by
  refine ⟨Nat.pow_dvd_pow _ (by omega), Nat.pow_dvd_pow _ (by omega), ?_⟩
  rw [← Nat.pow_mul, ← Nat.pow_succ]
  exact Nat.pow_dvd_pow _ (by omega)

theorem invR_ratio (i : Nat) : 2002 * invR i ≤ invR (i+1) := by
  rw [grid_step, Nat.mul_comm 2002]
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (by decide : 2002 ≤ pow10 15)
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (invS_pos i)
      (Nat.mul_pos (ten_pos _) (Nat.pow_pos (by decide)))))

theorem invS_lower (i : Nat) : pow10 9 ≤ invS i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [invS_succ, Nat.pow_two]
    exact Nat.le_trans (Nat.le_trans ih (Nat.le_mul_of_pos_right _ (invS_pos i)))
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (ten_pos _) (Nat.pow_pos (by decide))))

/-- Clearing the correction factor makes each step an exact squaring. -/
theorem invS_exact (i : Nat) :
    pow10 19 * 3^(i+2) * invS i = (pow10 28 * 9)^(2^i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.pow_succ 2 i, Nat.pow_mul, ← ih, invS_succ]
    simp only [Nat.pow_succ]
    ac_rfl

private theorem top_power (m k e : Nat) (hm : m ≤ 25*k)
    (he : 28*(25*k)+24*k ≤ e) : (pow10 28 * 9)^m ≤ pow10 e := by
  apply Nat.le_trans (Nat.pow_le_pow_right (Nat.mul_pos (ten_pos 28) (by decide : 0 < 9)) hm)
  rw [Nat.mul_pow, Nat.pow_mul 9]
  have h := Nat.pow_le_pow_left (by decide : 9^25 ≤ pow10 24) k
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  unfold pow10
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) he

theorem invS_upper {i : Nat} (hi : i < 16) : invS i ≤ pow10 950000 := by
  calc
    invS i ≤ pow10 19 * 3^(i+2) * invS i :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (ten_pos _) (Nat.pow_pos (by decide)))
    _ = (pow10 28 * 9)^(2^i) := invS_exact _
    _ ≤ pow10 950000 := by
      have h : 2^i ≤ 2^15 := Nat.pow_le_pow_right (by decide) (by omega)
      exact top_power _ 1311 _ (Nat.le_trans h (by decide)) (by decide)

private theorem power_bound {J a i e : Nat} (hJ : J ≤ pow10 a) (he : a*i ≤ e) :
    J^i ≤ pow10 e := by
  apply Nat.le_trans (Nat.pow_le_pow_left hJ i)
  unfold pow10
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) he

/-- The four estimates in the powers display, including the top scale 15. -/
theorem scale_bounds {J : Nat} (hJ : J ≤ pow10 4730) {i : Nat} (hi : i < 16) :
    J^32 ≤ pow10 160000 ∧ J^i ≤ pow10 72000 ∧
    invS i ≤ pow10 950000 ∧ pow10 9 ≤ invS i :=
  ⟨power_bound hJ (by decide), power_bound hJ (by omega), invS_upper hi, invS_lower i⟩

/-! ## Feeding the prescribed scales to the truncation estimate -/

open Lean.Grind Std
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R]

def r (i : Nat) : R := (invR i : R)⁻¹
def s (i : Nat) : R := (invS i : R)⁻¹
def d (i : Nat) : R := ((3^i : Nat) : R)⁻¹

theorem r_initial : (r 0 : R) = 1 / 100000 := by
  unfold r
  rw [show invR 0 = 100000 by rfl]
  grind

theorem d_initial : (d 0 : R) = 1 := by
  unfold d
  grind

theorem s_step (i : Nat) : (s i : R) = (1 / 10000) * d i * r i := by
  unfold s d r invS
  rw [show pow10 4 = 10000 by rfl, Semiring.natCast_mul, Semiring.natCast_mul,
    Field.inv_mul, Field.inv_mul]
  grind

theorem r_step (i : Nat) : (r (i+1) : R) = (1 / 1000000000000000) * (s i)^2 := by
  unfold r s
  rw [invR_succ, show pow10 15 = 1000000000000000 by rfl, Nat.pow_two,
    Semiring.natCast_mul, Semiring.natCast_mul, Field.inv_mul, Field.inv_mul]
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem ratio (i : Nat) : 2002 * (r (i+1) : R) ≤ r i := by
  have h : (↑(2002 * invR i) : R) ≤ ↑(invR (i+1)) :=
    OrderedRing.natCast_le_natCast_of_le _ _ (invR_ratio i)
  rw [Semiring.natCast_mul] at h
  have hp : 0 < (invR i : R) := OrderedRing.pos_natCast_of_pos _ (invR_pos i)
  have hq : 0 < (invR (i+1) : R) := OrderedRing.pos_natCast_of_pos _ (invR_pos (i+1))
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (OrderedRing.mul_pos hp hq)).mp
  unfold r
  have cp : (invR i : R)⁻¹ * (invR i : R) = 1 := Field.inv_mul_cancel (by grind)
  have cq : (invR (i+1) : R)⁻¹ * (invR (i+1) : R) = 1 := Field.inv_mul_cancel (by grind)
  rw [← Semiring.mul_assoc ((invR i : R)⁻¹), cp, Semiring.one_mul,
    Semiring.mul_assoc 2002, CommSemiring.mul_comm (invR i : R),
    ← Semiring.mul_assoc ((invR (i+1) : R)⁻¹), cq, Semiring.one_mul]
  grind

theorem third (i : Nat) : 3 * (d (i+1) : R) = d i := by
  unfold d
  rw [Nat.pow_succ, Semiring.natCast_mul, Field.inv_mul]
  grind

theorem error_sum (e : Nat → R)
    (err : ∀ i < 16, e i ≤ Truncation.c (i+1) *
      ((3500 / 3) * r i + (19 / 10000) * d i)) :
    Truncation.errors e 16 ≤ 65 / 100000000 := by
  apply Truncation.error_sum r d e r_initial d_initial _ _ (fun i _ => ratio i)
    (fun i _ => third i) err
  · exact fun _ _ => Field.IsOrdered.inv_nonneg_iff.mpr OrderedRing.natCast_nonneg
  · exact fun _ _ => Field.IsOrdered.inv_nonneg_iff.mpr OrderedRing.natCast_nonneg

end PointCount.Scales
