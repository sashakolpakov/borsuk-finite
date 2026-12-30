import PointCount.PrefixKernel
import FiniteBorsuk.RealMinor
import FiniteBorsuk.RealDissection
import FiniteBorsuk.RealRoots
import FiniteBorsuk.HeightArcBase

/-!
The principal denominator group in Section 7.3. Rational centers
are the representatives in [0,1) used by the scalar dissection.
Each occurs once, including zero. The formula applies directly to
the original integer dot product, even with different lifts of the
two inputs.
-/
noncomputable section
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc PointCount Configuration
open scoped Classical

variable {m : ℕ}

private def fraction (m : ℕ) [NeZero m] (a : ZMod m) : Center :=
  ⟨(a.val : ℚ) / m, div_nonneg (by positivity) (by positivity),
    (div_lt_one (show 0 < (m : ℚ) by exact_mod_cast NeZero.pos m)).mpr (by exact_mod_cast ZMod.val_lt a)⟩

private theorem fraction_angle [NeZero m] (a : ZMod m) :
    angle (fraction m a) = ZMod.stdAddChar a := by
  have eq := ZMod.stdAddChar_coe (N := m) (a.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at eq
  rw [eq, angle, fraction]
  push_cast
  congr 1
  ring

def embed (m : ℕ) [NeZero m] : ZMod m ↪ Center where
  toFun := fraction m
  inj' := by
    intro a b eq
    apply ZMod.injective_stdAddChar
    rw [← fraction_angle, ← fraction_angle, eq]

theorem embed_angle [NeZero m] (a : ZMod m) :
    angle (embed m a) = ZMod.stdAddChar a := fraction_angle a

/-- All reduced centers whose denominators divide m. -/
def centers (m : ℕ) : Finset Center :=
  if h : 0 < m then
    letI : NeZero m := ⟨h.ne'⟩
    Finset.univ.map (embed m)
  else ∅

theorem centers_eq (m : ℕ) [NeZero m] : centers m = Finset.univ.map (embed m) := by
  rw [centers, dite_eq_left (NeZero.pos m)]

theorem centers_card (hm : 0 < m) : (centers m).card = m := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [centers_eq, Finset.card_map, Finset.card_univ, ZMod.card]

theorem mem_centers (hm : 0 < m) (r : Center) :
    r ∈ centers m ↔ r.val.den ∣ m := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [centers_eq, Finset.mem_map]
  constructor
  · rintro ⟨a,_,rfl⟩
    rw [← angle_order, orderOf_dvd_iff_pow_eq_one, embed_angle,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  · rintro ⟨t,ht⟩
    refine ⟨((r.val.num * (t : ℤ) : ℤ) : ZMod m), Finset.mem_univ _, angle_injective ?_⟩
    rw [embed_angle, ZMod.stdAddChar_coe, angle, Rat.cast_def]
    congr 1
    have hd : (r.val.den : ℂ) ≠ 0 := by exact_mod_cast r.val.den_ne_zero
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have h : (m : ℂ) = r.val.den * (t : ℂ) := by exact_mod_cast ht
    push_cast
    field_simp
    rw [h]
    ring

theorem center_wave (r : Center) (n : ℤ) :
    Sampling.wave n (r.val : ℝ) = angle r ^ n := by
  rw [angle_pow, Sampling.wave, fourier_coe_apply]
  push_cast
  congr 1
  ring

theorem embed_wave [NeZero m] (a : ZMod m) (n : ℤ) :
    Sampling.wave n ((embed m a).val : ℝ) = ZMod.stdAddChar (a * (n : ZMod m)) := by
  rw [center_wave, embed_angle, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_comm]

theorem complete_sum (hm : 0 < m) (n : ℤ) :
    (∑ r ∈ centers m, Sampling.wave n (r.val : ℝ)) =
      (Prefix.indicator m ((m : ℤ) ∣ n) : ℂ) := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [centers_eq, Finset.sum_map]
  simp only [embed_wave, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
    ZMod.card, ZMod.intCast_zmod_eq_zero_iff_dvd, Prefix.indicator]
  split <;> simp

open SieveData

/-- Sum of the principal frequencies over all reduced q | R²J, at
any two integer vectors in the indicated chart classes. -/
theorem principal_sum {i : ℕ} {x y : Vector9} (hi : i < 16)
    (o z t : Prefix.Param)
    (hx : Prefix.Cong M x (Paper.prefixChart (Prefix.plus o (J^i) z)))
    (hy : Prefix.Cong M y (Paper.prefixChart (Prefix.plus o (J^i) t))) :
    (∑ r ∈ centers ((J^i)^2 * J), Sampling.wave (dot x y) (r.val : ℝ)) =
      (((J^i)^2 * Paper.prefixKernel z t : ℕ) : ℂ) := by
  have pos := Paper.J_pos
  exact (complete_sum (show 0 < (J^i)^2 * J by positivity) _).trans
    (congrArg Nat.cast (Paper.kernel_weight hi o z t hx hy))

end FiniteBorsuk.HeightArc
