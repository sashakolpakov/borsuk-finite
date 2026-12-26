module

public import FiniteBorsuk.MatrixNormalDensity
public import FiniteBorsuk.MatrixHeatNormal
public import FiniteBorsuk.MatrixGrowth

/-!
# Weighting uniform samples by the Gaussian density

The normalization is independent of the tested subset. In particular,
both weighted masses in an independence ratio use the same constant.
The identity also holds for null sets K with the usual zero normalization.
-/

@[expose] public noncomputable section

open MeasureTheory Real Matrix

namespace FiniteBorsuk.MatrixModel.Gauss

theorem iid_ac (ι : Type*) [Fintype ι] : iid ι ≪ volume := by
  rw [iid, gaussian_pi_density]
  exact withDensity_absolutelyContinuous _ _

variable {k ℓ : ℕ}

def boxGaussian (x : Fin k × Fin ℓ → ℝ) : ℝ :=
  gaussian (Matrix.of fun i a => x (i,a))

def uniform (K : Set (Fin k × Fin ℓ → ℝ)) : Measure (Fin k × Fin ℓ → ℝ) :=
  (volume K)⁻¹ • volume.restrict K

theorem boxGaussian_eq (x : Fin k × Fin ℓ → ℝ) :
    boxGaussian x = Real.exp (-(∑ i, x i ^ 2) / 2) := by
  simp only [boxGaussian, gaussian, pairing_linear, Matrix.transpose_one, Matrix.one_mul,
    Matrix.of_apply, Fintype.sum_prod_type, sq]

theorem iid_real_weighted (F : Set (Fin k × Fin ℓ → ℝ)) (hF : MeasurableSet F) :
    (iid (Fin k × Fin ℓ)).real F =
      (1 / √(2 * π)) ^ Fintype.card (Fin k × Fin ℓ) * ∫ x in F, boxGaussian x := by
  rw [← integral_indicator_one hF, iid, gaussian_pi_integral, ← integral_indicator hF]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ F
  · simp [hx, boxGaussian_eq]
  · simp [hx]

/-- The proportionality factor depends only on K and the matrix dimensions. -/
theorem uniform_weighted (K : Set (Fin k × Fin ℓ → ℝ)) (hK : MeasurableSet K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F, MeasurableSet F →
      (∫ x in F, boxGaussian x ∂uniform K) = C * (iid (Fin k × Fin ℓ)).real (F ∩ K) := by
  let D := (1 / √(2 * π)) ^ Fintype.card (Fin k × Fin ℓ)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨((volume K)⁻¹).toReal / D, by positivity, fun F hF => ?_⟩
  rw [uniform, Measure.restrict_smul, Measure.restrict_restrict hF, integral_smul_measure,
    smul_eq_mul, iid_real_weighted _ (hF.inter hK), ← mul_assoc, div_mul_cancel₀ _ hd.ne']

/-- An integer Bernoulli estimate gives a concrete threshold for the row
bound. In the matrix construction one can take every t at least 32q. -/
theorem eventual_row_size {q : ℕ} (hq : 1 ≤ q) :
    ∀ᶠ t : ℕ in Filter.atTop,
      256 * rows q t ≤ cols q t ∧ 0 < rows q t ∧ 0 < cols q t := by
  have h (t : ℕ) : (q+t) * q^t ≤ q * (q+1)^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        (q + (t+1)) * q^(t+1) = ((q+t+1)*q)*q^t := by ring
        _ ≤ ((q+t)*(q+1))*q^t := Nat.mul_le_mul_right _ (by nlinarith)
        _ = ((q+t)*q^t)*(q+1) := by ring
        _ ≤ (q*(q+1)^t)*(q+1) := Nat.mul_le_mul_right _ ih
        _ = q * (q+1)^(t+1) := by ring
  filter_upwards [Filter.eventually_ge_atTop (32*q)] with t ht
  have hq' : 0 < q := hq
  have hb : 32 * q^t ≤ (q+1)^t := by
    apply Nat.le_of_mul_le_mul_left _ hq'
    rw [← mul_assoc, mul_comm q 32]
    exact (Nat.mul_le_mul_right _ (by omega : 32*q ≤ q+t)).trans (h t)
  unfold rows cols
  refine ⟨?_, by positivity, by positivity⟩
  rw [mul_pow, two_mul, pow_add]
  calc
    256 * (q^t * (q+1)^t) = 8 * ((32 * q^t) * (q+1)^t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)

end FiniteBorsuk.MatrixModel.Gauss
