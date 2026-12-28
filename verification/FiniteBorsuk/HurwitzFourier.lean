module

public import FiniteBorsuk.HurwitzFrequency
public import FiniteBorsuk.MatrixFourier

/-!
# Different density costs for the rows and columns

The domain is a finite abelian group with a bilinear character kernel.
Rows need a bound only after projection to the actual image of the
character map. Imposing the same full density bound twice would lose
the summability margin at rank five.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz
open scoped Classical
open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The probability of each row, after identifying identical characters,
is at most R times the uniform probability on the image. The function w
is a density with respect to normalized counting measure. -/
def RowBound (χ : G →+ AddChar G ℂ) (w : G → ℝ) (R : ℝ) : Prop :=
  ∀ ψ : AddChar G ℂ, ((univ.image χ).card : ℝ) * (∑ y with χ y = ψ, w y) ≤
    R * Fintype.card G

lemma RowBound.test {χ : G →+ AddChar G ℂ} {w : G → ℝ} {R : ℝ} (h : RowBound χ w R)
    (f : AddChar G ℂ → ℝ) (hf : ∀ ψ, 0 ≤ f ψ) :
    ((univ.image χ).card : ℝ) * (∑ y, w y * f (χ y)) ≤
      R * Fintype.card G * ∑ ψ, f ψ := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := χ)
        (fun _ _ => mem_univ _), mul_sum, mul_sum]
  refine sum_le_sum fun ψ _ => ?_
  have he : (∑ y with χ y = ψ, w y * f (χ y)) = (∑ y with χ y = ψ, w y) * f ψ := by
    rw [sum_mul]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h ψ) (hf ψ)

/-- Asymmetric weighted Parseval estimate. The row and column losses
enter once each in the squared norm. -/
theorem asymmetric_operator_bound (χ : G →+ AddChar G ℂ) (w : G → ℝ)
    {R C : ℝ} (hr : 0 ≤ R) (hrow : RowBound χ w R)
    (hw : ∀ x, 0 ≤ w x) (hcol : ∀ x, w x ≤ C) (u : G → ℂ) :
    ((univ.image χ).card : ℝ) * (∑ y, w y * ‖∑ x, (w x : ℂ) * u x * χ y x‖ ^ 2) ≤
      R * C * (Fintype.card G : ℝ)^2 * ∑ x, w x * ‖u x‖^2 := by
  let v (x : G) := (w x : ℂ) * u x
  have h := hrow.test (fun ψ => ‖∑ x, v x * ψ x‖^2) (fun _ => sq_nonneg _)
  rw [MatrixModel.char_parseval] at h
  have hi : (∑ x, ‖v x‖^2) ≤ C * ∑ x, w x * ‖u x‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    simp only [v,norm_mul,Complex.norm_of_nonneg (hw x),mul_pow]
    rw [← mul_assoc C,sq (w x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcol x) (hw x))
      (sq_nonneg _)
  apply h.trans
  calc
    _ ≤ R * Fintype.card G * ((Fintype.card G : ℝ) * (C * ∑ x, w x * ‖u x‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)
    _ = _ := by ring

/-- Substitution of the three distinct estimates needed in §7.3
(character image cardinality, projected row density and full column
density) produces precisely the square of the summable majorant.
The character map and the three estimates remain explicit inputs. -/
theorem Family.finite_bound {ι : Type*} (F : Family ι) (i : ι) (n : ℕ)
    (χ : G →+ AddChar G ℂ) (w : G → ℝ)
    {K P Q : ℝ} (hk : 0 ≤ K) (hp : 0 ≤ P)
    (hcard : (‖F.a i‖^(2*n))^2 ≤ K * (univ.image χ).card)
    (hrow : RowBound χ w (P * 3^(F.q i).primeFactors.card * (F.c i:ℝ)^2))
    (hw : ∀ x, 0 ≤ w x) (hcol : ∀ x, w x ≤ Q * 3^(F.q i).primeFactors.card * F.q i)
    (u : G → ℂ) :
    (∑ y, w y * ‖∑ x, (w x : ℂ) * u x * χ y x‖ ^ 2) ≤
      (K*P*Q) * (F.major n i)^2 * (Fintype.card G : ℝ)^2 * ∑ x, w x * ‖u x‖^2 := by
  have h := asymmetric_operator_bound χ w (by positivity) hrow hw hcol u
  have hpos := norm_pos_iff.mpr (F.nonzero i)
  apply le_of_mul_le_mul_left _ (show 0 < (‖F.a i‖^(2*n))^2 by positivity)
  apply (mul_le_mul_of_nonneg_right hcard
    (sum_nonneg (fun x _ => mul_nonneg (hw x) (sq_nonneg _)))).trans
  rw [mul_assoc K]
  apply (mul_le_mul_of_nonneg_left h hk).trans_eq
  rw [Family.major,div_pow,mul_pow, mul_pow (3 ^ _ : ℝ), Real.sq_sqrt (by positivity)]
  field_simp

end FiniteBorsuk.Hurwitz
