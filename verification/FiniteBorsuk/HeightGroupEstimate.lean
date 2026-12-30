import FiniteBorsuk.HeightOutsideTotal
import FiniteBorsuk.HeightRemainder
import FiniteBorsuk.HeightArcNearby
import FiniteBorsuk.HeightArcNormalize

/-!
All errors in the local Fourier integral, using the denominator groups
and the actual rectangle of nearby integer vectors.
-/
noncomputable section
open PointCount SieveData Configuration Scales
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height
open Centered HeightArc RealTransfer.Arc
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

private theorem three_groups {N : ℕ} {a d p l b g t h u : ℝ} {P O H : ℂ}
    (hd : 0 < d) (hp : P.re = d*p) (ho : ‖O‖ ≤ d*l) (hh : ‖H‖ ≤ d*(80*128*(h+u)))
    (he : ‖(N:ℂ)/(a:ℂ) - (P + O + H)‖ ≤ b + g + t) :
    p ≤ ((N:ℝ)/a)/d + l + 80*128*(h+u) + (b/d + g/d + t/d) := by
  rw [← Complex.ofReal_natCast,← Complex.ofReal_div] at he
  have sub := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,hp] at sub
  have so := (abs_le.mp ((Complex.abs_re_le_norm _).trans ho)).1
  have sh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hh)).1
  apply le_of_mul_le_mul_left _ hd
  simp only [mul_add,mul_div_cancel₀ _ hd.ne']
  linarith only [sub,so,sh]

private theorem scale_real (a : ℂ) (R : ℕ) (z v : ℝ) (hv : 0 < v)
    (e : a = (R:ℂ)^2 * (z:ℂ)) : a.re = (R:ℝ)^2 * v * (z/v) := by
  rw [e,← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,
    mul_assoc,mul_div_cancel₀ _ hv.ne']

variable {i : ℕ} {x y : Space}

theorem principal_real (A B : Finset Vector9) (hi : i < 16) (o : Tags (J^i)) :
    (∑ u ∈ HeightArc.centers ((J^i)^2*J), contribution A B M i o u).re =
      divisor i * level A B i o 1 := by
  rw [level_one,divisor,← Nat.cast_pow J i]
  apply scale_real _ _ _ _ (pow_pos (s_pos i) 17)
  rw [Nat.cast_pow,principal_group A B hi o]

private theorem residual_subset (T b m : ℕ) :
    leftover T b m ⊆ upTo T := Finset.sdiff_subset

theorem remainder_total {C : List Vector9} (hi : i < 16) (o : Tags (J^i))
    (hx : x ∈ core (r i)) (hy : y ∈ core (r i)) :
    ‖∑ u ∈ leftover T₄₄ ((J^i)^2*J) M,
      contribution (nearby C i o x).toFinset (nearby C i o y).toFinset
        (Nat.lcm M u.val.den) i o u‖ ≤
      divisor i * (80 * 128 * (largeCost M + jumpCost)) := by
  have sub := residual_subset T₄₄ ((J^i)^2*J) M
  exact (residual_sum (C := C) hi o hx hy sub).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (remaining_tail (T := T₄₄) (R := J^i) (Nat.pow_pos Paper.J_pos)) (by norm_num))
      (divisor_pos _).le)

theorem group_estimate {C : List Vector9} (sub : C.Sublist Paper.A) (hi : i < 16)
    (o : Tags (J^i)) (hx : x ∈ core (r i)) (hy : y ∈ core (r i)) (ho : ⟪x,y⟫ = 0)
    {p : ℝ} (hp : 0 ≤ p)
    (peak : ∀ e ∈ goodParts M, level (nearby C i o x).toFinset
      (nearby C i o y).toFinset i o e ≤ p) :
    let A := nearby C i o x
    let B := nearby C i o y
    level A.toFinset B.toFinset i o 1 ≤
      ((rectangle (Records.orth id) A B:ℝ) / (rho i^2*(N₄₄:ℝ)^16)) / divisor i + oddCost p +
      80 * 128 * (largeCost M + jumpCost) +
      (minorCost (s i) (rho i) T₄₄ / divisor i +
        replacementCost (s i) N₄₄ M T₄₄ / divisor i +
        extensionCost (s i) ((J:ℝ)^i) T₄₄ / divisor i) := by
  intro A B
  let F := fun L u => contribution A.toFinset B.toFinset L i o u
  have split := group_sum F Paper.prefix_modulus_pos (principal_dvd hi) m_window
  have h := nearby_dissection sub hi o hx hy ho
  change ‖(rectangle (Records.orth id) A B : ℂ) / ((rho i^2*(N₄₄:ℝ)^16:ℝ):ℂ) -
    ∑ u ∈ upTo T₄₄, F (Nat.lcm M u.val.den) u‖ ≤ _ at h
  rw [split] at h
  exact three_groups (divisor_pos i) (principal_real _ _ hi o) (outside_total (E := goodParts M) (fun _ he => he) (fun _ h => outside_large h) hi hx hy o hp peak)
    (remainder_total (C := C) hi o hx hy) h

end FiniteBorsuk.Height
