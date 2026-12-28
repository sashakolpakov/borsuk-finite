module

public import FiniteBorsuk.MatrixResidue

/-!
# The matrix Fourier bound with arbitrary additive lifts

Use the free coordinate Z in the chart rather than its image 2Z.
For any two fixed noise vectors the mixed term is four times the
middle pairing. The other terms contribute separate phases of norm
one. This gives a single operator estimate at every precision and for
the unperturbed law, including the prime two.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Pivot

variable {k h q b D : ℕ} {A : Equations k h}

private def four (A : Equations k h) : Equations k h := fun i => (4 : ℤ) • A i

private theorem four_pivot (hp : Pivots (realFamily A) D) :
    Pivots (realFamily (four A)) (4 * D) := by
  intro i
  obtain ⟨r,s,hrs⟩ := hp i
  refine ⟨r,s, fun j => ?_⟩
  have hj := hrs j
  simp only [four, realFamily, Matrix.of_apply, Matrix.smul_apply] at hj ⊢
  rw [smul_eq_mul, Int.cast_mul, hj]
  split <;> push_cast <;> ring

variable [NeZero q]

private theorem phase_four (A : Equations k h) (θ : Frequency h) (M : ModSq k q) :
    arithmeticPhase A θ ((4 : ZMod q) • M) = arithmeticPhase (four A) θ M := by
  unfold arithmeticPhase
  congr 1
  refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  simp only [four, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  push_cast
  ring

abbrev Middle (k b q : ℕ) := Matrix (Fin k) (Fin b) (ZMod q)

/-- The terms L(x) and R(y) permit arbitrary skew coordinates, diagonal
corrections and fixed lifts of the first and last blocks. -/
def shifted (H : ModSq b q) (P Q : Middle k b q) (L R : Columns b k q → ModSq k q)
    (x y : Columns b k q) :=
  L x + R y + ((2 : ZMod q) • (Matrix.of x)ᵀ + P) * Hᵀ *
    ((2 : ZMod q) • Matrix.of y + Qᵀ)

private def leftTerm (H : ModSq b q) (P Q : Middle k b q) (L : Columns b k q → ModSq k q)
    (x : Columns b k q) :=
  L x + ((2 : ZMod q) • (Matrix.of x)ᵀ + P) * Hᵀ * Qᵀ

private def rightTerm (H : ModSq b q) (P : Middle k b q) (R : Columns b k q → ModSq k q)
    (y : Columns b k q) :=
  R y + P * Hᵀ * ((2 : ZMod q) • Matrix.of y)

omit [NeZero q] in
private theorem shifted_split (H : ModSq b q) (P Q : Middle k b q)
    (L R : Columns b k q → ModSq k q) (x y : Columns b k q) :
    shifted H P Q L R x y =
      leftTerm H P Q L x + rightTerm H P R y +
        (4 : ZMod q) • ((Matrix.of x)ᵀ * Hᵀ * Matrix.of y) := by
  simp only [shifted, leftTerm, rightTerm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_smul, show (2 : ZMod q) * 2 = 4 by norm_num]
  abel

/-- Operator norm squared after absorbing the one-variable phases. -/
theorem shifted_operator (hp : Pivots (realFamily A) D) (hD : 0 < D)
    (θ : Frequency h) (hq : q = commonDen θ) (H : ModSq b q) (hH : IsUnit H)
    (P Q : Middle k b q) (L R : Columns b k q → ModSq k q) (u : Columns b k q → ℂ) :
    (q : ℝ) ^ b * (∑ x, ‖∑ y, u y * arithmeticPhase A θ (shifted H P Q L R x y)‖ ^ 2) ≤
      (4 * D : ℝ) ^ b * ((Fintype.card (Columns b k q) : ℝ) ^ 2 * ∑ y, ‖u y‖ ^ 2) := by
  let v (y : Columns b k q) := u y * arithmeticPhase A θ (rightTerm H P R y)
  have he (x : Columns b k q) :
      (∑ y, u y * arithmeticPhase A θ (shifted H P Q L R x y)) =
      arithmeticPhase A θ (leftTerm H P Q L x) *
        ∑ y, v y * matrixPhase (residueMatrix (four A) θ q) H x y := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [shifted_split, phase_add, phase_add, phase_four, phase_columns]
    unfold v
    ring
  have hv (y : Columns b k q) : ‖v y‖ = ‖u y‖ := by unfold v; rw [norm_mul, phase_norm, mul_one]
  have hu := residue_bound (four_pivot hp) (by positivity) θ hq H hH v (fun _ => 1)
    (C := 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [he, norm_mul, phase_norm, one_mul]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_one, one_mul, one_pow, hv] using hu

/-- Uniformly bounded inputs give the normalized bilinear estimate. -/
theorem shifted_bilinear (hp : Pivots (realFamily A) D) (hD : 0 < D)
    (θ : Frequency h) (hq : q = commonDen θ) (H : ModSq b q) (hH : IsUnit H)
    (P Q : Middle k b q) (L R : Columns b k q → ModSq k q)
    (u v : Columns b k q → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    (q : ℝ) ^ b * ‖(∑ x, ∑ y, u x * v y *
      arithmeticPhase A θ (shifted H P Q L R x y)) /
        (Fintype.card (Columns b k q) : ℂ) ^ 2‖ ^ 2 ≤ (4 * D : ℝ) ^ b := by
  let f (x : Columns b k q) := ∑ y, v y * arithmeticPhase A θ (shifted H P Q L R x y)
  have he : (∑ x, ∑ y, u x * v y * arithmeticPhase A θ (shifted H P Q L R x y)) =
      ∑ x, u x * f x := by simp only [f, Finset.mul_sum, mul_assoc]
  let M := Fintype.card (Columns b k q)
  have hc : (0 : ℝ) < M := by unfold M; positivity
  have hcs : ‖∑ x, u x * f x‖ ^ 2 ≤ (M : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
    simp only [norm_mul]
    refine le_trans (sum_mul_sq_le_sq_mul_sq univ _ _) ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [M] using (sum_le_card_nsmul univ (fun x => ‖u x‖ ^ 2) 1
      (fun x _ => pow_le_one₀ (norm_nonneg _) (hu x)))
  have hb : (∑ y, ‖v y‖ ^ 2) ≤ (M : ℝ) := by
    simpa [M] using (sum_le_card_nsmul univ (fun y => ‖v y‖ ^ 2) 1
      (fun y _ => pow_le_one₀ (norm_nonneg _) (hv y)))
  rw [he, norm_div, norm_pow, Complex.norm_natCast, div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hcs (by positivity))
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left
    (shifted_operator hp hD θ hq H hH P Q L R v) hc.le) ?_
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
      (by positivity)) hc.le)
  unfold M
  exact le_of_eq (by ring)

end FiniteBorsuk.MatrixModel.Pivot
