import PointCount.PrefixBasis
import PointCount.Paper

/-!
The published arithmetic data give an explicit invertible chart.
The sole new large computation checks one scalar modular inverse.
-/

set_option autoImplicit false
namespace PointCount.Paper
open Configuration Prefix SieveData

def detInverse : Int := -1 + u 3 * (4 * u 0 - 2)
def halfM := M / 2

theorem prefix_double : 2 * halfM = M :=
  by decide +kernel

theorem prefix_double_int : 2 * (halfM : Int) = M := by
  decide +kernel

theorem prefix_frame : Frame halfM u v := by
  have four : 4 * (halfM : Int) = 2 * M := by
    rw [show (4 : Int) = 2 * 2 by decide, Int.mul_assoc, prefix_double_int]
  exact ⟨four.symm ▸ norm_u, four.symm ▸ SieveData.chart.null, prefix_double_int.symm ▸ pairing⟩

theorem prefix_basis : Basis M u v w detInverse := by
  refine ⟨SieveData.chart.unit, ?_⟩
  decide +kernel

theorem prefix_half_basis : Basis halfM u v w detInverse :=
  prefix_basis.down (by decide +kernel)

def prefixChart := Prefix.chart u v w detInverse

/-- The exact sieve, separating the size and primitivity restrictions
from the seven-dimensional modular parametrization. -/
theorem mem_iff_chart (x : Vector9) :
    x ∈ A ↔ Sieve.Primitive x ∧
      (Selection.pow10 4000000 : Int)^2 ≤ 4 * dot x x ∧
      dot x x ≤ (Selection.pow10 4000000 : Int)^2 ∧
      ∃ b : Param, Cong M x (prefixChart b) := by
  have eq := prefix_frame.allowed_iff (x := x) prefix_half_basis
  unfold Allowed at eq
  rw [show 4 * (halfM : Int) = 2 * M by
    rw [show (4 : Int) = 2 * 2 by decide, Int.mul_assoc, prefix_double_int], prefix_double_int] at eq
  rw [A,Sieve.mem_universe]
  exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => eq)))

theorem prefix_collision (b c : Param) :
    Cong M (prefixChart b) (prefixChart c) ↔ Cong halfM b c := by
  have h := prefix_frame.chart_same (b := b) (c := c) prefix_half_basis
  rw [prefix_double_int] at h
  exact h

end PointCount.Paper

namespace PointCount.Prefix

/-- Independent choices of one digit per coordinate. -/
def digits {n t : Nat} (d : Fin n → Fin t) : Vec n := fun i => ((d i).val : Int)

/-- The class b₀ modulo R, inside a grid modulo Rt, has precisely
one representative b₀+R d per n-tuple of digits d modulo t.
For n=7 and R=M/2 the binary digits index the 2⁷ chart lifts.
For n=9 and R=M this gives the lifts to a larger grid. -/
theorem grid {n R t : Nat} (hr : 0 < R) (ht : 0 < t) (b₀ b : Vec n) :
    Cong R b b₀ ↔ ∃ d : Fin n → Fin t,
      Cong (↑R * ↑t) b (plus b₀ R (digits d)) ∧
      ∀ e : Fin n → Fin t, Cong (↑R * ↑t) b (plus b₀ R (digits e)) → e = d := by
  constructor
  · intro h
    obtain ⟨z,rfl⟩ := h.repr
    let d : Fin n → Fin t := fun i =>
      ⟨(z i % t).toNat, by
        have lo := Int.emod_nonneg (z i) (show (t : Int) ≠ 0 by omega)
        have hi := Int.emod_lt_of_pos (z i) (show 0 < (t : Int) by omega)
        omega⟩
    have hd (i : Fin n) : digits d i = z i % t := by
      exact Int.toNat_of_nonneg (Int.emod_nonneg (z i) (by omega))
    have eq : Cong (↑R * ↑t) (plus b₀ R z) (plus b₀ R (digits d)) := by
      intro i
      simp only [plus,hd]
      have div : (t : Int) ∣ z i - z i % t :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
          (Int.emod_emod _ _).symm)
      rw [show b₀ i + ↑R * z i - (b₀ i + ↑R * (z i % ↑t)) =
        ↑R * (z i - z i % ↑t) by grind]
      exact Int.mul_dvd_mul_left _ div
    refine ⟨d,eq,?_⟩
    intro e he
    funext i
    have dv := he.symm.trans eq i
    unfold plus digits at dv
    rw [show b₀ i + ↑R * (e i).val - (b₀ i + ↑R * (d i).val) =
      (R : Int) * ((e i).val - ((d i).val : Int)) by grind] at dv
    have rem := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
      (Int.dvd_of_mul_dvd_mul_left (show (R : Int) ≠ 0 by omega) dv))
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at rem
    exact Fin.ext (by omega)
  · rintro ⟨d,eq,_⟩
    refine (eq.down (Int.dvd_mul_right _ _)).trans ?_
    intro i
    exact ⟨digits d i, by unfold plus; omega⟩

end PointCount.Prefix

namespace PointCount.Paper
open Prefix SieveData

/-- For any one parameter b, a has the same chart output precisely
when its class modulo M has one of the 2⁷ indicated lifts. -/
theorem prefix_lifts (a b : Param) :
    Cong M (prefixChart a) (prefixChart b) ↔
    ∃ d : Fin 7 → Fin 2, Cong M a (plus b halfM (digits d)) ∧
      ∀ e : Fin 7 → Fin 2, Cong M a (plus b halfM (digits e)) → e = d := by
  have h := grid (R := halfM) (t := 2) (by decide +kernel) (by decide) b a
  have eq : (halfM : Int) * (↑(2 : Nat) : Int) = M := by decide +kernel
  rw [eq] at h
  exact (prefix_collision a b).trans h

end PointCount.Paper
