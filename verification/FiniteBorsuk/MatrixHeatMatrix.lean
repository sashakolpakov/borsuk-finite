module

public import FiniteBorsuk.MatrixHeatNormal
public import FiniteBorsuk.MatrixHeatConditional

/-!
# Conditional Gaussian bound for the matrix pairing

Testing the row bound on each column of T gives the variance bound
for the linear functional with coefficient TᵀX. We can then restrict
both random matrices to the chosen family.
-/

@[expose] public noncomputable section

open MeasureTheory Real Matrix

namespace FiniteBorsuk.MatrixModel.Gauss

variable {k ℓ h : ℕ}

/-- The required upper bound on the quadratic form of XXᵀ. -/
def RowBound (x : Mat k ℓ) : Prop :=
  ∀ u : Fin k → ℝ, (∑ a, (∑ i, u i * x i a) ^ 2) ≤ 2 * ℓ * ∑ i, u i ^ 2

theorem RowBound.variance {x : Mat k ℓ} (hx : RowBound x) (T : Mat k k) :
    (∑ j, ∑ a, (Tᵀ * x) j a ^ 2) ≤ 2 * ℓ * ∑ i, ∑ j, T i j ^ 2 := by
  rw [Finset.sum_comm (f := fun i j => T i j ^ 2), Finset.mul_sum]
  simp only [mul_apply, transpose_apply]
  exact Finset.sum_le_sum fun j _ => hx (fun i => T i j)

/-- Linear exponential moments on the restricted pair measure.
The map T already includes the scale of the projected product Z. -/
theorem standard_restricted (A : Set (Mat k ℓ)) (hA : MeasurableSet A)
    (hrow : ∀ x ∈ A, RowBound x)
    (Z : Mat k ℓ × Mat k ℓ → Fin h → ℝ) (hZ : Measurable Z)
    (T : (Fin h → ℝ) → Mat k k) (r : ℝ)
    (hT : ∀ v, (∑ i, ∑ j, T v i j ^ 2) ≤ r * ∑ i, v i ^ 2)
    (hp : ∀ x y v, (∑ i, v i * Z (x,y) i) = pairing (T v) x y) :
    ∀ v : Fin h → ℝ,
      Integrable (fun p => exp (∑ i, v i * Z p i))
        (((standard k ℓ).restrict A).prod ((standard k ℓ).restrict A)) ∧
      (∫ p, exp (∑ i, v i * Z p i)
        ∂((standard k ℓ).restrict A).prod ((standard k ℓ).restrict A))
        ≤ exp ((r * ℓ) * ∑ i, v i ^ 2) := by
  refine mgf_restricted (standard k ℓ) A hA Z hZ (r * ℓ) ?_
  intro x hx v
  simp_rw [hp]
  obtain ⟨hi,he⟩ := standard_pair_mgf (T v) x
  refine ⟨hi,he.trans_le (Real.exp_le_exp.mpr ?_)⟩
  have hb := ((hrow x hx).variance (T v)).trans
    (mul_le_mul_of_nonneg_left (hT v) (by positivity))
  exact (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end FiniteBorsuk.MatrixModel.Gauss
